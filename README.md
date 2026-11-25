# A countable group that is hyperlinear and not sofic: Lean certificate

This repository holds a Lean 4 development and an expository note.

**Theorem.** There is a countable group that is hyperlinear and not sofic.

This answers in the negative Open question 3.4 of V. G. Pestov's *Hyperlinear and sofic
groups: a brief guide* (2008): "Is every hyperlinear group sofic?" Every sofic group is
hyperlinear (Elek and Szabó, 2005); the theorem says that the converse fails.

## Contents

- [lean/](lean/): the Lean project. The statement is
  [lean/Challenge.lean](lean/Challenge.lean) (197 lines, Mathlib only);
  [lean/README.md](lean/README.md) gives the definitions, the group, the context in the
  literature, an outline of the proof, and its limits.
- [hyperlinear-not-sofic.pdf](hyperlinear-not-sofic.pdf): an expository note on the proof,
  written by an AI system from the Lean development. It is not a refereed paper, and the
  Lean development is the proof of record.

As of 25 November 2026 the author is actively working on preparation of a human-verified,
human-facing exposition of the proof.

## What is checked, and by whom

The Lean kernel checks the proof of the statement in `lean/Challenge.lean` from the axioms
`propext`, `Classical.choice` and `Quot.sound`. The checks that were run before this commit
are listed in [lean/PALOMAR.md](lean/PALOMAR.md) and [lean/verification/](lean/verification/).
They were run on one local machine. No human has reviewed the Lean proofs, and the note has
not been refereed.

## Provenance

The non-soficity proof is built on two existing Lean developments, compiled here again:
OpenAI's formalization of its non-sofic group (Kun's theorem on sofic approximations of
Kazhdan groups, cluster groups of almost-centralizers), and the group-approximation
project's formalization of the theorem of Ershov and Jaikin-Zapirain. Their results are not
credited to this project. Exact commits, hashes and all changes are in
[lean/provenance/](lean/provenance/).

Peter Burton is the responsible human author and maintainer. He set the problem and approved
the wording of the statement in `lean/Challenge.lean`. The Lean development and the note were
written by AI systems under his direction; the contributions are disclosed in
[lean/formalization.yaml](lean/formalization.yaml).

The Lean code and build materials are licensed under [Apache-2.0](LICENSE); retain the
accompanying upstream notices ([lean/NOTICE](lean/NOTICE)).
