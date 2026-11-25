# Verification before submission (25 November 2026)

All checks below were run on one machine (Darwin 27.2.0 arm64, Lean 4.35.0) on the Lean sources of this
package; `local-verification-2026-11-25.json` has the results and the SHA-256 of the
sources they refer to. They are local checks. They are not Palomar's protected run, and
no human has reviewed the proofs.

| Check | Result | Log |
|---|---|---|
| Fresh build of `Solution`, `Audit`, `ModelTests`, `Challenge` (build directory removed first) | passed: 4022 jobs, 172 modules of this package built, 0 failed | `build.log` |
| Axiom audits (`#print axioms`, 37 declarations) | only `propext`, `Classical.choice`, `Quot.sound` | `build.log` |
| `python3 check_package.py .` | no errors; 172 Lean files, largest 5589 lines; one deliberate `sorry`, in `Challenge.lean` | `check_package.json` |
| `lake comparator --config comparator.json --inadvisably-no-sandbox` | "Your solution is okay!": the statement matches, NanoDa and Lean's kernel accept the export | `comparator.log` |

Comparator was run without its sandbox, which needs Linux `bwrap`; the tool itself says
that such a run is not trustworthy as a protected check. It shows that the statement of
`Solution.lean` is the statement of `Challenge.lean`, that the proof uses only the three
permitted axioms, and that two kernels accept it, on this machine.

Comparator was first started with only elan's proxy directory on the path and stopped at
once with "`nanoda` kernel `nanoda_bin` was not found". It was then run with the
toolchain's own `bin` directory on the path, which contains `nanoda_bin`; that run is the
one recorded here.

Not run: the Linux sandbox, Palomar's hosted preflight, the optional checkers of
`--paranoid`. The hosted preflight must be run on the exact commit that is submitted;
see `../PALOMAR.md`.

## Reproduce

```sh
lake exe cache get
lake build Solution Audit ModelTests Challenge
python3 check_package.py .
lake comparator --config comparator.json    # Linux; on macOS add --inadvisably-no-sandbox
```
