# Statement comparison and Palomar preparation

The intended registry statement is the theorem of `Challenge.lean`:
`HyperlinearNotSofic.exists_countable_hyperlinear_not_sofic`, some countable group is
hyperlinear and not sofic. `Solution.lean` provides the proof. Its repeated definitions
deliberately have the same qualified names and bodies in a separate module; the two
modules do not import each other, and nothing that `Solution.lean` imports imports
`Challenge.lean`. Comparator compares the selected theorem's type and the constants its
statement depends on.

The Challenge states the theorem with a deliberate `by sorry`. It must stay a theorem:
Comparator requires matching constant kinds, and the Solution endpoint is a theorem. No
placeholder and no additional axiom is permitted in the Solution closure. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.

`ModelTests.lean` and `Audit.lean` are not part of the compared proof. `ModelTests.lean`
compares the definitions of the statement with the criteria of Pestov's guide and contains
controls; `Audit.lean` prints the axioms of the main declarations.

## Recorded local status (25 November 2026)

A fresh build of `Solution`, `Audit`, `ModelTests` and `Challenge` passes (4022 jobs; the 172
modules of this package were compiled after removing its build directory). Every printed
axiom audit, 37 declarations including the compared theorem, shows only `propext`,
`Classical.choice` and `Quot.sound`. `check_package.py` reports no error. Local Comparator,
run without its sandbox, reports "Your solution is okay!": the statement of `Solution.lean`
is the statement of `Challenge.lean`, and NanoDa and Lean's kernel accept the exported
proof. Logs, results and source hashes are in `verification/`. No hosted preflight has been
run, nothing has been submitted or registered, and no human has reviewed the proofs.

Local checks use the official macOS arm64 toolchain and do not execute the Linux sandbox,
the hosted resource controls, the licence and provenance checks of the service, or registry
intake. A hosted full preflight is required for the exact commit that is submitted.

## Local checks

Run these commands from the `lean/` directory.

```sh
python3 check_package.py .
lake exe cache get
lake build Solution Audit ModelTests Challenge
lake comparator --config comparator.json
```

Do not run `lake update`: the committed `lake-manifest.json` fixes the dependencies. The
package scanner checks source formatting and obvious placeholders; it does not parse Lean
or inspect proof terms. The axiom audit and Comparator are necessary complementary checks.
A source-only review is not an executed build; a build is not Comparator; a local
Comparator run is not the complete registry workflow. The last command needs Linux
`bwrap`. On macOS the command that was run is

```sh
lake comparator --config comparator.json --inadvisably-no-sandbox
```

which is a diagnostic and not a protected mechanical check. With an elan installation,
the toolchain's own `bin` directory had to be put on the path for Comparator to find
`nanoda_bin`.

## Full Linux mechanical preflight

Use Palomar's reusable workflow at the exact pinned pipeline revision below, with the
actual public GitHub repository and the immutable commit to be submitted.

```yaml
jobs:
  verify:
    uses: PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@c02bbeaed888df45c4e28c4e99dba540ad21552a
    with:
      repository: ${{ github.repository }}
      commit: ${{ github.sha }}
      pipeline_commit: c02bbeaed888df45c4e28c4e99dba540ad21552a
      request_id: preflight001
      mode: full
      execution_profile: palomar-standard-v1
      options: '{"project_path":"lean","comparator_config_path":"lean/comparator.json","formalization_metadata_path":"lean/formalization.yaml","authorization_relationship":"I am a responsible author or maintainer"}'
```

The relationship declaration is a permanent claim about the human submitter; use it only
when truthful and authorized. Both pipeline SHA fields must match. Paths are relative to
the repository root. The executable workflow is `.github/workflows/palomar-preflight.yml`
at the repository root; it is started by hand. It must run on the exact commit intended
for submission and return a passing full mechanical report. A change of the sources
requires a new run.

The pinned verifier accepts Lean releases from v4.35.0-rc2 on. This project uses v4.35.0
and its bundled `lake comparator`, exporter, kernel and NanoDa. The pipeline selects its
own protected configuration, sandbox and checker revisions; the configuration of this
repository cannot weaken them. A full preflight is predictive mechanical evidence, not
editorial review and not registration.

## Before public submission

- Every committed Lean source uses the module system and has at most 10,000 lines
  (`check_package.py` reports the largest). `Challenge.lean` is under the limits of 1,000
  lines and 100 KiB.
- No compiled artifact is committed; `.lake` is ignored.
- The checkout is far below 500 MiB and has no submodules and no LFS pointers.
- The dependencies are the canonical pinned Mathlib and what its manifest pins.
- The licence is Apache-2.0 at the repository root; `lean/LICENSE` is a copy for tools.
- `formalization.yaml` describes scope, sources, human authorship, AI contributions and
  the review actually completed. Read it once more before the commit: it is part of the
  permanent record.

Read the current [policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and the [submission-service contract](https://submit.palomar-registry.org/llms.txt)
before intake. Submission by an agent requires prior agreement on the actual repository,
the exact source commit, the Comparator path and the relationship claim. Agents must not
perform the browser sign-in for the user. Registration is a separate publication decision
tied to the exact review, and creates durable public records. These instructions perform
neither submission nor registration.

## Repository layout

The Lean project is under `lean/`. The expository note `hyperlinear-not-sofic.pdf` and the
Apache-2.0 `LICENSE` are at the repository root, as is `.github/` with the preflight
workflow. On the Palomar form, select project path `lean`, Comparator path
`lean/comparator.json` and metadata path `lean/formalization.yaml`, and submit the exact
public commit that completed the full hosted preflight.
