#!/usr/bin/env python3
"""Convert the files of the port's import closure to Lean's module format, in place.

For every module of the closure (except the axiom-guard metaprogram):
  * `module` becomes the first command;
  * every `import X` becomes `public import X`; the import of the axiom guard is dropped;
  * `@[expose] public section` is inserted after the last import;
  * the commands `#audit_axioms x` and `#audit_closed_axioms x` (which need the guard) are removed.
A record with the SHA-256 of every file before and after is written to the given
path.  The result of this script and of the further edits is recorded exactly
by ../group-approximation.patch.
"""
import hashlib, json, os, re, sys
# usage: port_to_module.py ROOT MODULES.txt RECORD.json
#   ROOT          directory that contains GroupApproximation/
#   MODULES.txt   the modules to convert, one per line
#   RECORD.json   where to write the before/after SHA-256 record
root = sys.argv[1].rstrip('/') + '/'
MODS = sys.argv[2]
RECORD = sys.argv[3]
mods = open(MODS).read().split()
GUARD = "GroupApproximation.Meta.AxiomGuard"

def erase(text):
    chars = list(text); i = 0; depth = 0; s = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): chars[i:i+2] = '  '; depth += 1; i += 2
            elif text.startswith('-/', i): chars[i:i+2] = '  '; depth -= 1; i += 2
            else:
                if text[i] not in '\r\n': chars[i] = ' '
                i += 1
        elif s:
            if text[i] == '\\':
                chars[i] = ' '; i += 1
                if i < len(text):
                    if text[i] not in '\r\n': chars[i] = ' '
                    i += 1
            else:
                if text[i] == '"': s = False
                if text[i] not in '\r\n': chars[i] = ' '
                i += 1
        elif text.startswith('--', i):
            while i < len(text) and text[i] not in '\r\n': chars[i] = ' '; i += 1
        elif text.startswith('/-', i): chars[i:i+2] = '  '; depth = 1; i += 2
        elif text[i] == '"': chars[i] = ' '; s = True; i += 1
        else: i += 1
    return ''.join(chars)

record = []
for m in mods:
    if m == GUARD:
        continue
    p = root + m.replace('.', '/') + '.lean'
    src = open(p, encoding='utf-8').read()
    before = hashlib.sha256(src.encode()).hexdigest()
    code = erase(src)
    if re.match(r'\s*module\b', code):
        record.append({"module": m, "sha256_before": before, "sha256_after": before, "already_module": True})
        continue
    # remove the audit commands (positions computed on the comment-free text)
    removed = 0
    spans = [(mt.start(), mt.end()) for mt in re.finditer(r'#audit(?:_closed)?_axioms\s+[^\s]+', code)]
    for a, b in reversed(spans):
        src = src[:a] + src[b:]
        removed += 1
    lines = src.split('\n')
    code_lines = erase(src).split('\n')
    out = []; last = -1; dropped_guard = False
    for i, (line, cl) in enumerate(zip(lines, code_lines)):
        mt = re.match(r'^import\s+(\S+)\s*$', cl)
        if mt:
            if mt.group(1) == GUARD:
                dropped_guard = True
                out.append(None)
            else:
                out.append('public ' + line)
            last = i
        else:
            out.append(line)
    assert last >= 0, m
    new = ['module', ''] + [l for l in out[:last+1] if l is not None] + ['', '@[expose] public section'] + out[last+1:]
    text = '\n'.join(new)
    open(p, 'w', encoding='utf-8').write(text)
    record.append({"module": m, "sha256_before": before,
                   "sha256_after": hashlib.sha256(text.encode()).hexdigest(),
                   "audit_commands_removed": removed, "guard_import_dropped": dropped_guard})
json.dump({"transformation": "module; public import; @[expose] public section after the imports; "
           "axiom-guard import and #audit_axioms / #audit_closed_axioms commands removed",
           "files": record}, open(RECORD, "w"), indent=1)
print("converted", sum(1 for r in record if not r.get("already_module")), "files;",
      sum(r.get("audit_commands_removed", 0) for r in record), "audit commands removed;",
      sum(1 for r in record if r.get("guard_import_dropped")), "guard imports dropped")
