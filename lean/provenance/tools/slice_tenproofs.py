#!/usr/bin/env python3
"""Approximate, text-level dependency slicing of ten-proofs/NonSoficGroup.lean.

Dependencies are found by matching identifier tokens against declared names (an
over-approximation by design); the result is then compiled by Lean.

The slice of this package is produced by
  TEN_PROOFS_SRC=path/to/NonSoficGroup.lean SLICE_MODULE=1 python3 slice_tenproofs.py extract OUT.lean \
    exists_uniform_radius_hasAlmostCentralizerImprovement almostCentralizerGap_of_expansion \
    almostCentralizerClusterGroup exists_source_full_finpartition_sequence_of_kazhdan \
    nonempty_soficApproximation_of_sofic pullbackSoficApproximation \
    expandingCentralizerFiniteModelOfImprovement
followed by split_slice.py.

Usage:
  slice_tenproofs.py report ROOT [ROOT ...]     # closure sizes
  slice_tenproofs.py extract OUT.lean ROOT ...  # write the sliced source
"""
import re
import sys
from collections import defaultdict

import os
# The upstream file at the pinned commit; set TEN_PROOFS_SRC to its path.
SRC = os.environ.get("TEN_PROOFS_SRC", "NonSoficGroup.lean")

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
    r"(theorem|lemma|def|structure|class|instance|abbrev|inductive|opaque|axiom)\b\s*(.*)$"
)
CMD_RE = re.compile(
    r"^(namespace|end|section|open|variable|universe|set_option|attribute|"
    r"local|scoped|notation|infix|infixl|infixr|prefix|postfix|macro|syntax|"
    r"noncomputable section|export|omit|include|#)"
)
PREFIX_IN_RE = re.compile(r"^(omit|open|set_option|include|variable|attribute|unseal)\b.*\bin\s*$")
IMPORTS = """import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Finset.CastCard
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic
"""
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")


def parse(lines):
    """Return (items, decls). items: list of (kind, start, end) covering the file."""
    n = len(lines)
    starts = []  # (line_index, kind, info)
    i = 0
    in_block_comment = 0
    pending_attr = None
    while i < n:
        line = lines[i]
        stripped = line.rstrip("\n")
        # track block comments at column 0 only (doc comments belong to next decl)
        if in_block_comment:
            in_block_comment += stripped.count("/-") - stripped.count("-/")
            if in_block_comment < 0:
                in_block_comment = 0
            i += 1
            continue
        if stripped.startswith("/-"):
            depth = stripped.count("/-") - stripped.count("-/")
            starts.append((i, "comment", None))
            if depth > 0:
                in_block_comment = depth
            i += 1
            continue
        if stripped.startswith("@[") and not DECL_RE.match(stripped):
            starts.append((i, "attrline", None))
            i += 1
            continue
        if PREFIX_IN_RE.match(stripped):
            # `omit ... in`, `set_option ... in`: a prefix of the next declaration
            starts.append((i, "attrline", None))
            i += 1
            continue
        m = DECL_RE.match(stripped)
        if m:
            starts.append((i, "decl", (m.group(1), m.group(2))))
            i += 1
            continue
        if CMD_RE.match(stripped):
            starts.append((i, "cmd", stripped))
            i += 1
            continue
        i += 1
    # merge: a doc comment or attribute line directly before a decl belongs to it
    items = []
    k = 0
    while k < len(starts):
        idx, kind, info = starts[k]
        end = starts[k + 1][0] if k + 1 < len(starts) else n
        if kind in ("comment", "attrline"):
            # look ahead: does a decl follow (possibly after more attr/comment lines)?
            j = k
            while j < len(starts) and starts[j][1] in ("comment", "attrline"):
                j += 1
            if j < len(starts) and starts[j][1] == "decl":
                dend = starts[j + 1][0] if j + 1 < len(starts) else n
                items.append(("decl", idx, dend, starts[j][2]))
                k = j + 1
                continue
            items.append(("other", idx, end, None))
            k += 1
            continue
        if kind == "decl":
            items.append(("decl", idx, end, info))
        else:
            items.append(("cmd", idx, end, info))
        k += 1
    return items


def analyse():
    lines = open(SRC, encoding="utf-8").read().split("\n")
    items = parse(lines)
    ns_stack = []
    decls = []  # dict(name, full, kind, start, end, ns)
    anon = 0
    for kind, s, e, info in items:
        if kind == "cmd":
            m = re.match(r"^namespace\s+(\S+)", info)
            if m:
                ns_stack.append(("ns", m.group(1)))
                continue
            m = re.match(r"^(noncomputable\s+)?section\b\s*(\S*)", info)
            if m:
                ns_stack.append(("sec", m.group(2)))
                continue
            m = re.match(r"^end\b\s*(\S*)", info)
            if m and ns_stack:
                ns_stack.pop()
            continue
        if kind != "decl":
            continue
        dk, rest = info
        ns = ".".join(x for t, x in ns_stack if t == "ns")
        m = re.match(r"([A-Za-z_][\w'.!?]*)", rest)
        if dk == "instance":
            if m and not rest.lstrip().startswith(":") and not rest.lstrip().startswith("("):
                nm = m.group(1)
            else:
                anon += 1
                nm = f"_anon_instance_{anon}"
        else:
            nm = m.group(1) if m else f"_unnamed_{s}"
        full = (ns + "." if ns else "") + nm
        body = "\n".join(lines[s:e])
        decls.append(dict(name=nm, full=full, kind=dk, start=s, end=e, ns=ns, body=body))
    return lines, items, decls


def build_index(decls):
    by_suffix = defaultdict(set)  # token -> set of decl indices
    by_last = defaultdict(set)
    for i, d in enumerate(decls):
        parts = d["full"].split(".")
        for k in range(len(parts)):
            by_suffix[".".join(parts[k:])].add(i)
        by_last[parts[-1]].add(i)
    return by_suffix, by_last


def deps_of(d, by_suffix, by_last, self_idx):
    out = set()
    body = d["body"]
    # drop comments
    body = re.sub(r"/-.*?-/", " ", body, flags=re.S)
    body = re.sub(r"--[^\n]*", " ", body)
    for tok in set(IDENT_RE.findall(body)):
        if tok in by_suffix:
            out |= by_suffix[tok]
        parts = tok.split(".")
        # generalized field notation: x.foo.bar -> try suffixes and last component
        for k in range(1, len(parts)):
            suf = ".".join(parts[k:])
            if suf in by_suffix:
                out |= by_suffix[suf]
        if len(parts) > 1 and parts[-1] in by_last:
            # only take dotted-name declarations (Type.field style) for this
            out |= {i for i in by_last[parts[-1]] if "." in decls_global[i]["name"]}
    out.discard(self_idx)
    return out


decls_global = []


def closure(roots, decls, by_suffix, by_last, include_instances=True):
    todo = []
    for r in roots:
        cands = by_suffix.get(r, set())
        if not cands:
            print("ROOT NOT FOUND:", r, file=sys.stderr)
        todo += list(cands)
    if include_instances:
        todo += [i for i, d in enumerate(decls) if d["kind"] == "instance"]
    seen = set()
    cache = {}
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        if i not in cache:
            cache[i] = deps_of(decls[i], by_suffix, by_last, i)
        todo += [j for j in cache[i] if j not in seen]
    return seen


def main():
    global decls_global
    mode = sys.argv[1]
    lines, items, decls = analyse()
    decls_global = decls
    by_suffix, by_last = build_index(decls)
    if mode == "report":
        roots = sys.argv[2:]
        for inst in (False, True):
            cl = closure(roots, decls, by_suffix, by_last, include_instances=inst)
            nlines = sum(decls[i]["end"] - decls[i]["start"] for i in cl)
            print(f"instances={'all' if inst else 'only needed'}: {len(cl)} of {len(decls)} declarations, {nlines} lines")
            if not inst:
                by_ns = defaultdict(int)
                for i in cl:
                    by_ns[decls[i]["ns"].split(".")[1] if "." in decls[i]["ns"] else decls[i]["ns"]] += decls[i]["end"] - decls[i]["start"]
                top = sorted(by_ns.items(), key=lambda kv: -kv[1])[:14]
                print("   by namespace:", ", ".join(f"{k or '(top)'} {v}" for k, v in top))
                print("   last line used:", max(decls[i]["end"] for i in cl))
    elif mode == "extract":
        out = sys.argv[2]
        roots = sys.argv[3:]
        cl = closure(roots, decls, by_suffix, by_last, include_instances=False)
        # Implicitly used declarations: simp lemmas and instances are found by
        # `simp` and by instance search, not by name.  Add each one whose own
        # dependencies already lie in the slice, until nothing changes.
        dep_cache = {}
        def deps(i):
            if i not in dep_cache:
                dep_cache[i] = deps_of(decls[i], by_suffix, by_last, i)
            return dep_cache[i]
        def implicit(d):
            head = d["body"][:400]
            return d["kind"] == "instance" or "@[simp" in head or "simp]" in head.split("\n")[0]
        added = True
        n_added = 0
        while added:
            added = False
            for i, d in enumerate(decls):
                if i in cl or not implicit(d):
                    continue
                if deps(i) <= cl:
                    cl.add(i)
                    n_added += 1
                    added = True
        print(f"added {n_added} implicitly used declarations (simp lemmas, instances)")
        keep = [False] * len(lines)
        decl_ranges = {(d["start"], d["end"]): i for i, d in enumerate(decls)}
        for kind, s, e, info in items:
            if kind == "decl":
                if decl_ranges.get((s, e)) in cl:
                    for k in range(s, e):
                        keep[k] = True
            else:
                for k in range(s, e):
                    keep[k] = True
        first = items[0][1] if items else 0
        for k in range(first):
            keep[k] = True
        text = "\n".join(l for l, kp in zip(lines, keep) if kp)
        text = re.sub(r"\n{3,}", "\n\n", text)
        assert text.startswith("import Mathlib\n")
        text = IMPORTS + text[len("import Mathlib\n"):]
        import os
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from slice_patches import PATCHES
        for desc, o, n in PATCHES:
            assert text.count(o) == 1, ("patch does not apply exactly once", desc, text.count(o))
            text = text.replace(o, n)
        print(f"applied {len(PATCHES)} hand patches")
        if os.environ.get("SLICE_MODULE") == "1":
            # module system: `module` header, public imports, exposed public section
            head_end = text.index("noncomputable section")
            head = text[:head_end]
            body = text[head_end:]
            head = "\n".join(("public " + l) if l.startswith("import ") else l for l in head.split("\n"))
            text = "module\n\n" + head + "@[expose] public section\n\n" + body
            print("converted to module form")
        open(out, "w", encoding="utf-8").write(text + "\n")
        print(f"wrote {out}: {text.count(chr(10)) + 1} lines, {len(cl)} declarations")


if __name__ == "__main__":
    main()
