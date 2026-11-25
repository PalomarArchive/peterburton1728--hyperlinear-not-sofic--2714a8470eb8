# A countable group that is hyperlinear and not sofic

**Theorem** (`HyperlinearNotSofic.exists_countable_hyperlinear_not_sofic` in `Challenge.lean`).
There is a countable group that is hyperlinear and not sofic.

This answers Open question 3.4 of V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*
(Bull. Symbolic Logic 14 (2008) 449–480, arXiv:0804.3968, page 7 of the arXiv PDF): "Is every
hyperlinear group sofic?" The answer is no.

*Definitions.* A group G is sofic if for every finite F ⊆ G and every ε > 0 there is a map σ
from G to the permutations of a nonempty finite set such that d(σ(gh), σ(g)σ(h)) ≤ ε for all
g, h ∈ F and d(σ(g), σ(h)) ≥ 1 − ε for all distinct g, h ∈ F, where d is the normalized Hamming
distance. G is hyperlinear if the same holds with unitary matrices in place of permutations
and the squared normalized Hilbert–Schmidt distance in place of d, with separation 2 − ε.
These are the definitions of `Challenge.lean`, which has 197 lines and imports only Mathlib.
Their relation to Pestov's criteria is proved in Lean; see "The definitions" below.

*The group.* Let R = ℤ[1/2], and let A = R ⊕ J be the ring in which J is free over R on
U₀, U₁, U₂, V, C₀, C₁, C₂, with UᵢV = Cᵢ and all other products of these seven elements zero.
GL₃(R) acts on A by ring automorphisms through the coordinates (Uᵢ) and (Cᵢ). Let St be the
stabilizer of the first basis vector in GL₃(R); it acts on GL₃(A) entry by entry. The scalar
matrix z = (1 + C₀)·I is central in GL₃(A) ⋊ St and has infinite order, and the group of the
theorem is

    G = (GL₃(A) ⋊ St) / ⟨z⟩.

In G the central subgroup of the matrices (1 + tC₀)·I, t ∈ R, becomes a copy of ℤ[1/2]/ℤ.

## Context

- Sofic groups go back to Gromov (1999) and were named by Weiss (2000); hyperlinear groups
  were introduced by Rădulescu in connection with Connes' embedding problem. Elek and Szabó
  (2005) proved that every sofic group is hyperlinear (Theorem 3.3 in Pestov's guide). The
  guide continues: "By contrast, the converse implication is unknown", and states the converse
  as Open question 3.4.
- Until 2026 no group was known to be non-sofic. The first one was announced by OpenAI on
  1 August 2026 (*Ten advances in mathematics and theoretical computer science*, Chapter 3,
  with a Lean formalization). Further non-sofic groups followed: Fournier-Facio
  (arXiv:2608.02025), Kun and Thom (arXiv:2608.06222), Sandhu and Thom (arXiv:2610.24836),
  Ersoy (arXiv:2610.42140).
- A group that is not hyperlinear was announced in September 2026 (J. Liu, manuscript of
  20 September 2026; Alekseev, Liu and Thom, arXiv:2609.37761). By the theorem of Elek and
  Szabó such a group is not sofic either.
- Neither development answers Question 3.4, which needs one group that is hyperlinear and
  not sofic. Candidates have been known for a long time. Thom (2010) proved that de
  Cornulier's group K = K₀(ℤ[1/p])/ℤ, a finitely presented Kazhdan group that is not
  residually finite, is hyperlinear, and noted that every quotient of a hyperlinear group by a
  central subgroup is hyperlinear (his Proposition 3.2 and Remark 3.4). In August 2026
  Alekseev and Thom wrote of these examples that "they are not known to be sofic"
  (arXiv:2608.05362, Section 5).
- The group G above is a central quotient of the same kind: GL₃(A) ⋊ St is residually finite
  and z is central. It is not the group K, and the theorem says nothing about K.

The hyperlinear half of the theorem is therefore an instance of a known theorem, proved here
directly for G. The non-sofic half is the new part. A search of arXiv listings and of the web
up to 25 November 2026, made by AI agents by keywords in titles and abstracts and not
exhaustive, found no group proved to be hyperlinear and not sofic and no proof that every
hyperlinear group is sofic. Beyond that search, novelty is unknown.

The references above were checked against the arXiv pages and PDFs on 25 November 2026;
full bibliographic data are in `formalization.yaml`.

## Outline of the proof

The witness is `HNS.Wit`. The library `HNS/` (44 files, about 8,700 lines) contains the proof;
it uses two existing Lean developments, which are compiled here again (see "Reused
developments").

### Hyperlinear (`HNS/HyperWit.lean`)

1. *Reduction.* For n = 2^(ℓ+1) + 1 the number 2 is invertible modulo n, so there is a ring
   homomorphism ℤ[1/2] → ℤ/n. It induces a homomorphism from GL₃(A) ⋊ St to the same group
   over ℤ/n, a finite group in which the line of the matrices (1 + tC₀)·I is a central cyclic
   subgroup of order n (`Reduction`, `PreMap`).
2. *Representations.* For k < r let χₖ be the character t ↦ exp(2πi·kt/n) of the line. The
   direct sum over k of the representations induced from the χₖ is given by monomial unitary
   matrices indexed by the cosets of the line and by k (`Monomial`, `CosetRep`).
3. *Multiplicativity.* A lift of an element of G is determined up to a power zᵐ, and zᵐ acts
   in the k-th summand by the scalar exp(2πi·km/n). For fixed r and a fixed finite set this is
   as close to 1 as desired once n is large.
4. *Separation.* Two lifts of distinct elements of G differ by an element x outside ⟨z⟩. For
   large ℓ, either the image of x lies outside the line, and then the two matrices are at
   squared distance exactly 2; or x = (1 + cC₀)·I with c = a/2ᴮ not an integer. In the second
   case take r = 2ᴮ: the phases exp(2πi·kc) run over a full period of a non-trivial 2ᴮ-th
   root of unity up to a factor close to 1, and the squared distance is at least 2 − 4π|a|/n
   (`CharSum`).

This is the construction of the second proof of Proposition 3.2 in Thom's paper, carried out
for the group G.

### Not sofic (`HNS/Criterion.lean`, applied in `HNS/WitNotSofic.lean`)

Let Γ be the image in G of the elementary group EL₃(A). It is infinite and finitely
generated, and it has Kazhdan's property (T) by the theorem of Ershov and Jaikin-Zapirain,
because A is a finitely generated ring (`HNS/PropT.lean`). The elements

    a = (1 + C₁)·I,   b = (1 + C₂)·I,   j = (1 + C₀/2)·I

are central in Γ, and j² = 1 ≠ j. Conjugation by suitable elements of St preserves Γ and acts
on them as follows: S₁ᵐ sends a to ab⁻ᵐ and fixes b; S₂ᵐ sends b to ba⁻ᵐ and fixes a
(m = 1, 2, 3); D sends a² to a and b to b²; X sends a to ja.

`HNS.not_sofic_of_actors` states that a countable group containing an infinite, finitely
generated Kazhdan subgroup Γ with such central elements and eight such elements is not
sofic. Nothing else about the ambient group is used. Its proof, for a sofic approximation of
the ambient group:

1. *Expander cores.* The approximation restricts to Γ. By Kun's theorem, in the partition
   form of the OpenAI development, each model splits, up to a vanishing proportion of points,
   into pieces that expand at a uniform rate. Pruning gives cores that expand through their
   internal edges (`Prune`, `Complete`, `Cores`, `KunCores`).
2. *Cluster groups.* On a core, off a small exceptional set, short words act as in Γ
   (`LocalModel`). The improvement theorem of the OpenAI development applies: a permutation
   of the core that almost commutes with the generators is close to one that commutes much
   better (`Improve`). Classes of almost-commuting permutations form a finite group, the
   cluster group of the core (`ClusterSystem`, `CoreCluster`). The central elements a, b, j
   have marks in it, and the mark of j is not trivial (`ClusterMarks`).
3. *Matching and transport.* Each of the eight elements acts on a model as a permutation that
   twists the action of Γ by an automorphism β. It sends most of a typical core into a single
   core (`Dominant`), which gives an almost measure-preserving partial injection of the
   typical cores (`Matching`), and transport of permutations along it gives isomorphisms of
   cluster groups that carry the mark of g to the mark of β(g) (`TransportEst`,
   `TransportIso`, `Stage`, `StageIso`, `StageTransport`, `StageActors`).
4. *The finite-order lemma.* For a weighted family of finite groups with marks a, b, j and
   such isomorphisms, the mark of j is trivial except on a small part of the weight
   (`FiniteOrderGroups`). The proof follows the exponent of 2 in the orders of the marks: D
   lowers it for a and raises it for b, the shears compare a with ab⁻ᵐ, and X compares a with
   ja. Measure preservation forces a and ja to have odd order on almost all of the weight,
   and then j = 1, because j² = 1 and j commutes with a (`OrderLemma`, `Mass`, `FiniteOrder`).
5. *Contradiction.* The mark of j is non-trivial on every typical core, and the typical cores
   carry almost all of the weight (`StageFinal`, `Negl`, `Words`, `CritStage`, `CritSeq`).

The mechanism of steps 1 to 3 is that of OpenAI's non-sofic group as analysed by Kun and
Thom (arXiv:2608.06222), built on Kun's theorem (arXiv:1606.04471) and on the cluster groups
of almost-automorphisms of Kun and Thom (arXiv:1901.03963). There the obstruction comes from
conjugating a Kazhdan subgroup properly into itself. Here the eight elements normalize Γ, and
the obstruction comes from their action on three central elements, through step 4.

`HNS/SoficBridge.lean` passes from the finite-set form of soficity used in the statement to
the class `SoficGroups.Sofic` of the OpenAI development (models on `Fin n`, identity sent to
the identity, separation from the identity). `Solution.lean` only packs and unpacks the model
carrier.

The module docstrings give the precise statements.

## The definitions

The statement has soficity under a negation, so a stronger definition of soficity would give
a weaker theorem. `ModelTests.lean` settles this in Lean, in the vocabulary of `Challenge.lean`:

- `isSoficGroup_iff_isPestovSofic`: the soficity of the statement is equivalent to the
  criterion of Pestov's Theorem 3.5 (multiplicativity only when gh ∈ F, separation 1/4), for
  every group. The non-trivial direction is the amplification argument of Elek and Szabó.
- `isPestovHyperlinear_of_isHyperlinearGroup`: the hyperlinearity of the statement gives the
  three conditions of Pestov's Theorem 3.6.
- `exists_countable_pestovHyperlinear_not_pestovSofic`: the theorem with the two criteria.
- `isHyperlinearGroup_of_isSoficGroup`: sofic groups are hyperlinear, in this vocabulary.
- Controls: finite groups and ℤ are sofic and hyperlinear; a group that is not sofic is
  infinite; the separation clauses force injectivity on the test set; the identity clauses of
  Pestov's criteria follow from multiplicativity at 1.

Pestov's Theorems 3.5 and 3.6 say that his criteria are equivalent to embedding in a metric
ultraproduct of symmetric groups, respectively unitary groups. That equivalence is not
formalized.

## Reused developments

- **openai/ten-proofs**, commit `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`, file
  `NonSoficGroup.lean`: Kun's theorem in partition form, the gap for almost-centralizers of an
  expander, the cluster group and the improvement theorem. `NonSoficSlice/` is a slice of 434
  of its declarations (10,509 lines before the cut into two files), with five patches for
  Lean 4.35.
- **SauersML/group-approximation**, commit `b4cbab68177c23556f0db49f8a45a431729f6e23`: the
  theorem of Ershov and Jaikin-Zapirain, in the form that a quotient of ELₙ(A) has property
  (T) for a finitely generated ring A and n ≥ 3 (113 files), and the sofic amplification and
  hyperlinear files used by the model tests (7 files). `GroupApproximation/` holds these 120
  files, converted to Lean's module system, with small edits for Lean 4.35.

Both are under Apache-2.0. `provenance/` lists every change and gives the hashes of the
upstream files. Neither result is credited to this project.

## Scope and limits

- One group. The theorem asserts that it is countable, hyperlinear and not sofic, and nothing
  else: not finite generation or finite presentation of G, and nothing about other groups.
- The equivalence of the local criteria with the ultraproduct definitions is not formalized.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`. The theorem of `Challenge.lean` ends in
  a deliberate `by sorry`; there is no other `sorry`.
- An informal proof of the same statement for a related group of 7 × 7 matrices was written
  by AI agents on 24 November 2026 and was never checked as a whole. It is not public and is
  not part of this package. The Lean proof was written for the group G, follows the same
  strategy for non-soficity, and is the proof of record.

## Authorship and review

Peter Burton is the responsible human author and maintainer. He set the problem, approved the
wording of the compared statement, and directed the work. The definitions, statements and
proofs of `HNS/`, the adaptation of the two reused developments, this account and the
accompanying note were written by AI systems, and no human has reviewed the proofs; see
`formalization.yaml`. As of 25 November 2026 the author is actively working on preparation of
a human-verified, human-facing exposition of the proof. Upstream sources: `provenance/` and
`NOTICE`. Licence: Apache-2.0.

## Reproduce

```sh
cd lean
lake exe cache get
lake build Solution Audit ModelTests Challenge
python3 check_package.py .
lake comparator --config comparator.json
```

Lean 4.35.0 (`lean-toolchain`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Do not run
`lake update`. The last command needs Linux `bwrap`. `PALOMAR.md` says what has been checked.
