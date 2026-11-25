module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A countable group that is hyperlinear and not sofic

V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, Bull. Symbolic
Logic 14 (2008) 449–480 (arXiv:0804.3968), Section 3, page 7 of the arXiv PDF.
After Theorem 3.3 (Elek and Szabó: every sofic group is hyperlinear) the text
continues, verbatim:

> By contrast, the converse implication is unknown.
>
> **Open question 3.4.** Is every hyperlinear group sofic?

The theorem below answers **no**:

* `exists_countable_hyperlinear_not_sofic`: some countable group is hyperlinear
  and not sofic.

## Vocabulary

Everything except the definitions of the shared block is Mathlib's; `Countable`
is Mathlib's countability, and all groups are quantified over `Type`, where the
witness lives.

* `IsSoficGroup G` is soficity in the finite-set normalized-Hamming form: for
  every finite `F ⊆ G` and `ε > 0` there is a map from `G` to the permutations
  of a nonempty finite set that is `ε`-multiplicative on `F` and separates
  distinct elements of `F` by normalized Hamming distance at least `1 - ε`.
* `IsHyperlinearGroup G` is the same local formulation with **unitary
  matrices** in place of permutations and the normalized Hilbert–Schmidt
  metric in place of the Hamming metric: `hsDistSq` is the squared normalized
  Hilbert–Schmidt distance, and the separation threshold is `2 - ε` because two
  permutation matrices at Hamming distance `1` sit at squared Hilbert–Schmidt
  distance `2`.

The block is the one used for these two notions by the Palomar challenges of
SauersML/group-approximation (`Palomar/Pestov91Challenge.lean`); only the
docstrings differ.

Pestov's Definitions 3.1 and 3.2 (page 6) make a group sofic, respectively
hyperlinear, when it embeds in a metric ultraproduct of symmetric groups,
respectively of unitary groups.  His Theorems 3.5 (page 8) and 3.6 (page 9)
characterize the two classes by local conditions.  The statement has one notion
under a negation and one without, so the comparison with those criteria is
needed in both directions, and `ModelTests.lean` proves in Lean what is needed:

* **Not sofic.**  `isSoficGroup_iff_isPestovSofic`: the block's soficity is
  equivalent to the criterion of Theorem 3.5, for every group in `Type`.  So
  `¬ IsSoficGroup G` denies exactly that criterion, although the block asks
  more on its face (multiplicativity for all pairs of `F`, separation `1 - ε`
  instead of `1/4`).  The direction that matters is the amplification argument
  of Elek and Szabó; it is proved, not assumed.
* **Hyperlinear.**  `isPestovHyperlinear_of_isHyperlinearGroup`: the block's
  hyperlinearity gives the three conditions of Theorem 3.6.
* `isHyperlinearGroup_of_isSoficGroup`: in the block's vocabulary every sofic
  group is hyperlinear (Theorem 3.3), so the theorem says that this implication
  cannot be reversed.
* `exists_countable_pestovHyperlinear_not_pestovSofic` restates the theorem
  with the two criteria of Pestov in place of the block's notions.

## The witness

The solution's witness is `(GL₃(A) ⋊ St) / ⟨z⟩`.  Here `A = ℤ[1/2] ⊕ J` is the
ring in which `J` is free over `ℤ[1/2]` on `U₀, U₁, U₂, V, C₀, C₁, C₂` with
`Uᵢ V = Cᵢ` and all other products of these seven elements zero; `St` is the
stabilizer of the first basis vector in `GL₃(ℤ[1/2])`, acting on `A` through the
coordinates `U` and `C`; and `z = (1 + C₀)·I` is central of infinite order.  The
theorem is an existence statement and registers nothing else about this group.

## Scope, mismatches and limitations

* The local criteria are compared with the block in Lean.  The equivalence of
  those criteria with the ultraproduct Definitions 3.1 and 3.2, which is the
  content of Pestov's Theorems 3.5 and 3.6, is not formalized.
* Pestov's guide speaks of discrete countable groups; the theorem asserts
  `Countable G`.  It asserts neither finite generation nor finite presentation
  of the witness, and nothing about property `(T)` of the witness itself.
* Sofic models are maps to permutations of a nonempty finite set and
  hyperlinear models are maps to unitary matrices over a nonempty finite index
  set; no model is required to be a homomorphism or to send `1` to the
  identity.  The identity clauses of Pestov's criteria follow from
  multiplicativity at `1` (`test_identity_clause_is_implied`,
  `test_hyperlinear_identity_clause_is_implied`), and below tolerance `1`,
  respectively `2`, the separation clauses force injectivity on the test set
  (`test_isSoficGroup_model_injOn`, `test_isHyperlinearGroup_model_injOn`).
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`;
  the solution uses no others.
* Neither Mathlib nor, to the authors' knowledge, any formalization other than
  the two the solution builds on defines soficity or hyperlinearity; the block
  defines them from Pestov's guide.
* Non-sofic groups have been known only since August 2026 (OpenAI, *Ten
  advances in mathematics and theoretical computer science*, Chapter 3) and
  non-hyperlinear groups since September 2026 (Alekseev, Liu and Thom,
  arXiv:2609.37761).  Neither answers Question 3.4, which needs one group on
  the hyperlinear side and on the non-sofic side.  The sources, what is taken
  from each, and the search behind the statement that no earlier answer was
  found are in `README.md` and `formalization.yaml`.
* The repository is released under Apache-2.0; the production process, the AI
  involvement and the absence of human expert review are recorded in
  `README.md` and `formalization.yaml`.

The prose of this module was written by Claude (Anthropic).
-/

@[expose] public section

namespace HyperlinearNotSofic

noncomputable section

-- BEGIN SHARED BLOCK (kept byte-identical in `Challenge.lean` and `Solution.lean`)

/-- A finite index type for permutation and matrix models: a type together with
a proof of its finiteness, in the form of an enumeration (`Fintype`), and a
decision procedure for equality of its points. -/
structure FiniteCarrier where
  carrier : Type
  fintype : Fintype carrier
  decidableEq : DecidableEq carrier

/-- A finite carrier is used as the type of its points. -/
instance finiteCarrierCoeSort : CoeSort FiniteCarrier Type :=
  ⟨FiniteCarrier.carrier⟩

/-- The enumeration of the points of a finite carrier. -/
@[reducible, instance] def finiteCarrierFintype (Y : FiniteCarrier) :
    Fintype Y :=
  Y.fintype

/-- Equality of the points of a finite carrier is decidable. -/
@[reducible, instance] def finiteCarrierDecidableEq (Y : FiniteCarrier) :
    DecidableEq Y :=
  Y.decidableEq

/-- The proportion of points where two finite permutations differ: the
normalized Hamming distance of Pestov, arXiv:0804.3968, Example 2.3 (page 5). -/
def hammingDist (Y : FiniteCarrier) (p q : Equiv.Perm Y) : ℝ :=
  ((Finset.univ.filter fun y : Y ↦ p y ≠ q y).card : ℝ) / Fintype.card Y

/-- Soficity in the finite-set normalized-Hamming formulation: for every finite
`F ⊆ G` and every `ε > 0` there is a map `σ` from `G` to the permutations of a
nonempty finite set that is multiplicative on `F` up to distance `ε` and
separates any two distinct elements of `F` by distance at least `1 - ε`.  It is
equivalent to the local criterion of Pestov, Theorem 3.5 (page 8), which asks
multiplicativity only when `gh ∈ F`, closeness of `θ(e)` to the identity, and
separation `1/4` in place of `1 - ε` (`isSoficGroup_iff_isPestovSofic` in
`ModelTests.lean`). -/
def IsSoficGroup (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (Y : FiniteCarrier) (σ : G → Equiv.Perm Y),
      0 < Fintype.card Y ∧
      (∀ g ∈ F, ∀ h ∈ F, hammingDist Y (σ (g * h)) (σ g * σ h) ≤ ε) ∧
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h → 1 - ε ≤ hammingDist Y (σ g) (σ h))

/-- The squared normalized Hilbert–Schmidt distance between two matrices
indexed by a finite carrier: the square of the distance of Pestov, Example 2.7
(page 6), normalized so that the identity has norm one. -/
def hsDistSq (Y : FiniteCarrier) (A B : Matrix Y Y ℂ) : ℝ :=
  (∑ i : Y, ∑ j : Y, Complex.normSq (A i j - B i j)) / Fintype.card Y

/-- Hyperlinearity in the finite-set normalized-Hilbert–Schmidt formulation:
for every finite `F ⊆ G` and every `ε > 0` there is a map `σ` from `G` to the
unitary matrices over a nonempty finite index set that is multiplicative on `F`
up to squared distance `ε` and separates any two distinct elements of `F` by
squared distance at least `2 - ε`.  Pestov's Theorem 3.6 (page 9) is the same
local criterion with separation `1/4`; by Remark 3.7 (page 9) the separation
can be taken as close to `√2` as desired, which is `2 - ε` for the squared
distance.  The block's form implies the three conditions of Theorem 3.6
(`isPestovHyperlinear_of_isHyperlinearGroup` in `ModelTests.lean`). -/
def IsHyperlinearGroup (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (Y : FiniteCarrier) (σ : G → Matrix Y Y ℂ),
      0 < Fintype.card Y ∧
      (∀ g : G, σ g ∈ Matrix.unitaryGroup Y ℂ) ∧
      (∀ g ∈ F, ∀ h ∈ F, hsDistSq Y (σ (g * h)) (σ g * σ h) ≤ ε) ∧
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h → 2 - ε ≤ hsDistSq Y (σ g) (σ h))

-- END SHARED BLOCK

/-- **Pestov's Open question 3.4 has a negative answer**: some countable group
is hyperlinear and not sofic. -/
theorem exists_countable_hyperlinear_not_sofic :
    ∃ (G : Type) (_ : Group G), Countable G ∧ IsHyperlinearGroup G ∧
      ¬ IsSoficGroup G := by
  sorry

end

end HyperlinearNotSofic
