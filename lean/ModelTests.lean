/-
Adapted from Palomar/Pestov91ModelTests.lean and Palomar/Pestov91Solution.lean of
SauersML/group-approximation, commit b4cbab68177c23556f0db49f8a45a431729f6e23:
Copyright (c) 2026 The group-approximation authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changed for this package: restated for the shared block of `Challenge.lean`, module
system, the tests of property (T) and of simplicity removed, the last theorem added.
-/
module

public import Solution
public import GroupApproximation.Sofic.SoficAmplification
public import GroupApproximation.Sofic.Hyperlinear
public import Mathlib.Basic.Countable.Basic

/-!
# Model tests for the statement

The definitions of the shared block of `Challenge.lean` are exercised on
controls, and the block's soficity and hyperlinearity are compared with the
local criteria of Pestov's Theorems 3.5 and 3.6.  This module is not part of the
compared proof: `Solution.lean` does not import it.  It imports `Solution.lean`
for the block, which Comparator checks to be the block of `Challenge.lean`.

The statement has `IsHyperlinearGroup` positively and `IsSoficGroup` under a
negation.  A stronger notion of soficity would make the negation weaker, so for
soficity the comparison must be an equivalence; for hyperlinearity an
implication from the block's notion to the criterion is enough.

* `isSoficGroup_iff_isPestovSofic`: the block's soficity is the criterion of
  Pestov's Theorem 3.5, for every group in `Type`.
* `isPestovHyperlinear_of_isHyperlinearGroup`: the block's hyperlinearity gives
  all three conditions of Pestov's Theorem 3.6.
* `isHyperlinearGroup_of_isSoficGroup`: in the block's vocabulary, sofic groups
  are hyperlinear (Pestov's Theorem 3.3, due to Elek and Szabó).
* `exists_countable_pestovHyperlinear_not_pestovSofic`: the theorem of
  `Challenge.lean` with the two criteria in place of the block's notions.
* Controls: finite groups and `ℤ` are sofic and hyperlinear, so `ℤ` meets every
  conjunct of the statement except the last; a group that is not sofic is
  infinite; the separation clauses force injectivity on the test set; the
  identity clauses of Pestov's criteria follow from multiplicativity at `1`.

The soficity comparison uses the tensor-power amplification of
`GroupApproximation/Sofic/SoficAmplification.lean` and the hyperlinearity of
sofic groups of `GroupApproximation/Sofic/Hyperlinear.lean`, both from
SauersML/group-approximation.  The tests are adapted from
`Palomar/Pestov91ModelTests.lean` and `Palomar/Pestov91Solution.lean` of that
repository (Apache-2.0; see `provenance/`), where they are stated for the same
block.

Source, checked against the arXiv PDF: V. G. Pestov, *Hyperlinear and sofic
groups: a brief guide*, arXiv:0804.3968: Example 2.3 (normalized Hamming
distance, p. 5), Example 2.7 (normalized Hilbert–Schmidt metric, p. 6),
Definitions 3.1–3.2 (p. 6), Theorem 3.3 and Open question 3.4 (p. 7),
Theorem 3.5 (p. 8), Theorem 3.6 and Remark 3.7 (p. 9).
-/

@[expose] public section

namespace HyperlinearNotSofic
namespace ModelTests

open GroupApproximation
open scoped Pointwise Matrix

variable {G : Type} [Group G]

/-! ## The block and the vocabulary of the amplification development -/

/-- The development's soficity gives the block's: the model carrier is
repackaged, and the two normalized Hamming distances have the same body. -/
theorem isSoficGroup_of_isSofic (h : IsSofic G) : IsSoficGroup G := by
  intro F ε hε
  obtain ⟨m⟩ := h F ε hε
  exact ⟨⟨m.carrier.carrier, m.carrier.fintype, m.carrier.decidableEq⟩,
    m.map, m.nonempty, m.multiplicative, m.separated⟩

/-- The block's soficity gives the development's. -/
theorem isSofic_of_isSoficGroup (h : IsSoficGroup G) : IsSofic G := by
  intro F ε hε
  obtain ⟨Y, σ, hY, hmul, hsep⟩ := h F ε hε
  exact ⟨{ carrier := ⟨Y.carrier, Y.fintype, Y.decidableEq⟩
           nonempty := hY
           map := σ
           multiplicative := hmul
           separated := hsep }⟩

/-- The development's hyperlinearity gives the block's: the carrier is
repackaged, and the two squared Hilbert–Schmidt distances have the same body. -/
theorem isHyperlinearGroup_of_isHyperlinear (h : IsHyperlinear G) :
    IsHyperlinearGroup G := by
  intro F ε hε
  obtain ⟨m⟩ := h F ε hε
  exact ⟨⟨m.carrier.carrier, m.carrier.fintype, m.carrier.decidableEq⟩,
    m.map, m.nonempty, m.isUnitary, m.multiplicative, m.separated⟩

/-- **Sofic groups are hyperlinear**, in the block's vocabulary (Pestov,
Theorem 3.3, due to Elek and Szabó). -/
theorem isHyperlinearGroup_of_isSoficGroup (h : IsSoficGroup G) :
    IsHyperlinearGroup G :=
  isHyperlinearGroup_of_isHyperlinear (isHyperlinear_of_isSofic (isSofic_of_isSoficGroup h))

/-! ## Positive controls -/

/-- Finite groups are sofic. -/
theorem test_isSoficGroup_of_finite (G : Type) [Group G] [Finite G] : IsSoficGroup G :=
  isSoficGroup_of_isSofic (isSofic_of_finite G)

/-- The infinite cyclic group is sofic. -/
theorem test_isSoficGroup_int : IsSoficGroup (Multiplicative ℤ) :=
  isSoficGroup_of_isSofic isSofic_multiplicative_int

/-- Finite groups are hyperlinear. -/
theorem test_isHyperlinearGroup_of_finite (G : Type) [Group G] [Finite G] :
    IsHyperlinearGroup G :=
  isHyperlinearGroup_of_isHyperlinear (isHyperlinear_of_finite G)

/-- The infinite cyclic group is hyperlinear. -/
theorem test_isHyperlinearGroup_int : IsHyperlinearGroup (Multiplicative ℤ) :=
  isHyperlinearGroup_of_isSoficGroup test_isSoficGroup_int

/-- Calibration of the statement: `ℤ` is countable, hyperlinear and sofic, so it
meets every conjunct except the last, and `IsSoficGroup` is not a predicate that
nothing satisfies. -/
theorem test_int_countable_hyperlinear_sofic :
    Countable (Multiplicative ℤ) ∧ IsHyperlinearGroup (Multiplicative ℤ) ∧
      IsSoficGroup (Multiplicative ℤ) :=
  ⟨(Multiplicative.toAdd (α := ℤ)).injective.countable, test_isHyperlinearGroup_int,
    test_isSoficGroup_int⟩

/-- A group that is not sofic is infinite. -/
theorem test_infinite_of_not_isSoficGroup (G : Type) [Group G] (h : ¬ IsSoficGroup G) :
    Infinite G := by
  by_contra hfin
  haveI : Finite G := not_infinite_iff_finite.mp hfin
  exact h (test_isSoficGroup_of_finite G)

/-! ## Degeneracy checks inside `IsSoficGroup` and `IsHyperlinearGroup` -/

/-- The sofic separation clause has content: below tolerance `1` it forces the
model to distinguish the two elements. -/
theorem test_soficSeparation_is_not_vacuous (Y : FiniteCarrier) (p q : Equiv.Perm Y)
    {ε : ℝ} (hε : ε < 1) (h : 1 - ε ≤ hammingDist Y p q) : p ≠ q := by
  intro hpq
  rw [hpq] at h
  have hzero : hammingDist Y q q = 0 := by simp [hammingDist]
  rw [hzero] at h
  linarith

/-- The hyperlinear separation clause has content: below tolerance `2` it
forces the model to distinguish the two elements. -/
theorem test_hyperlinearSeparation_is_not_vacuous (Y : FiniteCarrier) (A B : Matrix Y Y ℂ)
    {ε : ℝ} (hε : ε < 2) (h : 2 - ε ≤ hsDistSq Y A B) : A ≠ B := by
  intro hAB
  rw [hAB] at h
  have hzero : hsDistSq Y B B = 0 := by simp [hsDistSq]
  rw [hzero] at h
  linarith

/-- Below tolerance `1`, a sofic model is injective on the test set: a map that
identifies two distinct elements of `F` is never a witness. -/
theorem test_isSoficGroup_model_injOn (h : IsSoficGroup G)
    (F : Finset G) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (Y : FiniteCarrier) (σ : G → Equiv.Perm Y), Set.InjOn σ (F : Set G) := by
  obtain ⟨Y, σ, -, -, hsep⟩ := h F ε hε0
  refine ⟨Y, σ, ?_⟩
  intro g hg g' hg' heq
  by_contra hne
  exact test_soficSeparation_is_not_vacuous Y (σ g) (σ g') hε1
    (hsep g (Finset.mem_coe.mp hg) g' (Finset.mem_coe.mp hg') hne) heq

/-- Below tolerance `2`, a hyperlinear model is injective on the test set. -/
theorem test_isHyperlinearGroup_model_injOn (h : IsHyperlinearGroup G)
    (F : Finset G) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 2) :
    ∃ (Y : FiniteCarrier) (σ : G → Matrix Y Y ℂ), Set.InjOn σ (F : Set G) := by
  obtain ⟨Y, σ, -, -, -, hsep⟩ := h F ε hε0
  refine ⟨Y, σ, ?_⟩
  intro g hg g' hg' heq
  by_contra hne
  exact test_hyperlinearSeparation_is_not_vacuous Y (σ g) (σ g') hε1
    (hsep g (Finset.mem_coe.mp hg) g' (Finset.mem_coe.mp hg') hne) heq

/-- Pestov's condition 3.5(2), `d(σ(1), Id) ≤ ε`, follows from the block's
multiplicativity clause at `g = h = 1`, so the block loses nothing by omitting
it. -/
theorem test_identity_clause_is_implied (Y : FiniteCarrier) (p : Equiv.Perm Y)
    (ε : ℝ) (h : hammingDist Y p (p * p) ≤ ε) : hammingDist Y 1 p ≤ ε := by
  have key : hammingDist Y (p * 1) (p * p) = hammingDist Y 1 p :=
    hammingDistance_left_invariant ⟨Y.carrier, Y.fintype, Y.decidableEq⟩ p 1 p
  rw [mul_one] at key
  rw [← key]
  exact h

/-! ## The block's soficity is Pestov's Theorem 3.5 -/

/-- Pestov, Theorem 3.5, conditions (1) and (3): multiplicativity is required
only where the tested product stays in the test set, and the separation is the
fixed constant `1/4`.  Condition (2) is `test_identity_clause_is_implied`. -/
structure PestovSoficModel (G : Type) [Group G] (F : Finset G) (ε : ℝ) where
  carrier : FiniteCarrier
  nonempty : 0 < Fintype.card carrier
  map : G → Equiv.Perm carrier
  multiplicative : ∀ g ∈ F, ∀ h ∈ F, g * h ∈ F →
    hammingDist carrier (map (g * h)) (map g * map h) ≤ ε
  separated : ∀ g ∈ F, ∀ h ∈ F, g ≠ h →
    1 / 4 ≤ hammingDist carrier (map g) (map h)

/-- Soficity in the form of Pestov's Theorem 3.5. -/
def IsPestovSofic (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → Nonempty (PestovSoficModel G F ε)

/-- The block's soficity gives Pestov's form. -/
theorem isPestovSofic_of_isSoficGroup (h : IsSoficGroup G) : IsPestovSofic G := by
  intro F ε hε
  obtain ⟨Y, σ, hY, hmul, hsep⟩ := h F (min ε (1 / 2)) (lt_min hε (by norm_num))
  refine ⟨{ carrier := Y, nonempty := hY, map := σ,
            multiplicative := ?_, separated := ?_ }⟩
  · intro g hg h' hh' _
    exact (hmul g hg h' hh').trans (min_le_left _ _)
  · intro g hg h' hh' hne
    have hs := hsep g hg h' hh' hne
    have hm : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith

/-- Pestov's form gives the block's soficity.  Enlarging the test set by
`F * F` removes the product restriction, and the tensor-power amplification
(`isSofic_of_isSoficWeak`) raises the separation from `1/4` to `1 - ε`. -/
theorem isSoficGroup_of_isPestovSofic (h : IsPestovSofic G) : IsSoficGroup G := by
  classical
  apply isSoficGroup_of_isSofic
  refine isSofic_of_isSoficWeak (δ := 1 / 4) (by norm_num) ?_
  intro F ε hε
  obtain ⟨P⟩ := h (F ∪ F * F) ε hε
  refine ⟨{ carrier := ⟨P.carrier.carrier, P.carrier.fintype, P.carrier.decidableEq⟩
            nonempty := P.nonempty
            map := P.map
            multiplicative := ?_
            separated := ?_ }⟩
  · intro g hg h' hh'
    exact P.multiplicative g (Finset.mem_union_left _ hg) h' (Finset.mem_union_left _ hh')
      (Finset.mem_union_right F (Finset.mul_mem_mul hg hh'))
  · intro g hg h' hh' hne
    exact P.separated g (Finset.mem_union_left _ hg) h' (Finset.mem_union_left _ hh') hne

/-- **The block's soficity is Pestov's**, for every group in `Type`, countable
or not. -/
theorem isSoficGroup_iff_isPestovSofic : IsSoficGroup G ↔ IsPestovSofic G :=
  ⟨isPestovSofic_of_isSoficGroup, isSoficGroup_of_isPestovSofic⟩

/-! ## The block's hyperlinearity gives Pestov's Theorem 3.6 -/

/-- Left multiplication by a unitary matrix preserves the squared normalized
Hilbert–Schmidt distance: `‖U(A - B)‖₂ = ‖A - B‖₂`, column by column, because
`star U * U = 1`. -/
theorem hsDistSq_unitary_mul_left (Y : FiniteCarrier) {U : Matrix Y Y ℂ}
    (hU : U ∈ Matrix.unitaryGroup Y ℂ) (A B : Matrix Y Y ℂ) :
    hsDistSq Y (U * A) (U * B) = hsDistSq Y A B := by
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  -- a column of `U * M` is `U *ᵥ (column of M)`, and `U` preserves the sum of squares
  have hcol : ∀ v : Y → ℂ,
      ∑ i, Complex.normSq ((U *ᵥ v) i) = ∑ i, Complex.normSq (v i) := by
    intro v
    have h1 : ∀ w : Y → ℂ, ∑ i, Complex.normSq (w i) = (star w ⬝ᵥ w).re := by
      intro w
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.star_apply, Complex.star_def]
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [h1, h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hUU, Matrix.vecMul_one]
  unfold hsDistSq
  congr 1
  calc ∑ i, ∑ j, Complex.normSq ((U * A) i j - (U * B) i j)
      = ∑ j, ∑ i, Complex.normSq ((U *ᵥ fun k ↦ A k j - B k j) i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_sub,
          Finset.sum_sub_distrib]
    _ = ∑ j, ∑ i, Complex.normSq (A i j - B i j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact hcol (fun k ↦ A k j - B k j)
    _ = ∑ i, ∑ j, Complex.normSq (A i j - B i j) := Finset.sum_comm

/-- `hsDistSq` is symmetric. -/
theorem hsDistSq_comm (Y : FiniteCarrier) (A B : Matrix Y Y ℂ) :
    hsDistSq Y A B = hsDistSq Y B A := by
  unfold hsDistSq
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_sub, Complex.normSq_neg]

/-- Pestov's condition 3.6(2), `‖σ(1) - 1‖₂ < ε`, follows from the block's
multiplicativity clause at `g = h = 1` when `σ(1)` is unitary: by left
invariance, `d(σ(1), σ(1)²) = d(1, σ(1))`. -/
theorem test_hyperlinear_identity_clause_is_implied (Y : FiniteCarrier)
    {U : Matrix Y Y ℂ} (hU : U ∈ Matrix.unitaryGroup Y ℂ) {ε : ℝ}
    (h : hsDistSq Y U (U * U) ≤ ε) : hsDistSq Y U 1 ≤ ε := by
  have key : hsDistSq Y (U * 1) (U * U) = hsDistSq Y 1 U := hsDistSq_unitary_mul_left Y hU 1 U
  rw [mul_one] at key
  rw [hsDistSq_comm, ← key]
  exact h

/-- Pestov, Theorem 3.6, all three conditions, with the normalized
Hilbert–Schmidt norm of Example 2.7: `‖u - v‖₂ = √(hsDistSq Y u v)`.
Condition (2) is `identity`. -/
structure PestovHyperlinearModel (G : Type) [Group G] (F : Finset G) (ε : ℝ) where
  carrier : FiniteCarrier
  nonempty : 0 < Fintype.card carrier
  map : G → Matrix carrier carrier ℂ
  isUnitary : ∀ g : G, map g ∈ Matrix.unitaryGroup carrier ℂ
  identity : Real.sqrt (hsDistSq carrier (map 1) 1) < ε
  multiplicative : ∀ g ∈ F, ∀ h ∈ F, g * h ∈ F →
    Real.sqrt (hsDistSq carrier (map (g * h)) (map g * map h)) < ε
  separated : ∀ g ∈ F, ∀ h ∈ F, g ≠ h →
    1 / 4 ≤ Real.sqrt (hsDistSq carrier (map g) (map h))

/-- Hyperlinearity in the form of Pestov's Theorem 3.6. -/
def IsPestovHyperlinear (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → Nonempty (PestovHyperlinearModel G F ε)

/-- The block's hyperlinearity gives Pestov's Theorem 3.6.  This checks the
squaring convention of `hsDistSq`: a squared tolerance `ε²/2` gives
`‖·‖₂ < ε`, and the squared separation `2 - ε` gives `‖·‖₂ ≥ 1/4`; condition
(2) comes from multiplicativity at `1 ∈ insert 1 F` and left invariance. -/
theorem isPestovHyperlinear_of_isHyperlinearGroup (h : IsHyperlinearGroup G) :
    IsPestovHyperlinear G := by
  classical
  intro F ε hε
  have hε2 : 0 < ε ^ 2 / 2 := div_pos (pow_pos hε 2) two_pos
  obtain ⟨Y, σ, hY, hU, hmul, hsep⟩ :=
    h (insert 1 F) (min (ε ^ 2 / 2) 1) (lt_min hε2 one_pos)
  have h2 : min (ε ^ 2 / 2) 1 ≤ ε ^ 2 / 2 := min_le_left _ _
  refine ⟨{ carrier := Y, nonempty := hY, map := σ, isUnitary := hU,
            identity := ?_, multiplicative := ?_, separated := ?_ }⟩
  · rw [Real.sqrt_lt' hε]
    have h1 := hmul 1 (Finset.mem_insert_self 1 F) 1 (Finset.mem_insert_self 1 F)
    rw [mul_one] at h1
    have := test_hyperlinear_identity_clause_is_implied Y (hU 1) h1
    linarith
  · intro g hg h' hh' _
    rw [Real.sqrt_lt' hε]
    have h1 := hmul g (Finset.mem_insert_of_mem hg) h' (Finset.mem_insert_of_mem hh')
    linarith
  · intro g hg h' hh' hne
    rw [Real.le_sqrt' (by norm_num)]
    have hs := hsep g (Finset.mem_insert_of_mem hg) h' (Finset.mem_insert_of_mem hh') hne
    have hm : min (ε ^ 2 / 2) 1 ≤ 1 := min_le_right _ _
    have hq : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
    rw [hq]
    linarith

/-! ## The theorem with Pestov's criteria -/

/-- **The theorem of `Challenge.lean` with Pestov's two criteria**: some
countable group satisfies the criterion of Theorem 3.6 for hyperlinearity and
fails the criterion of Theorem 3.5 for soficity. -/
theorem exists_countable_pestovHyperlinear_not_pestovSofic :
    ∃ (G : Type) (_ : Group G), Countable G ∧ IsPestovHyperlinear G ∧
      ¬ IsPestovSofic G := by
  obtain ⟨G, inst, hcount, hhyp, hsof⟩ := exists_countable_hyperlinear_not_sofic
  exact ⟨G, inst, hcount, isPestovHyperlinear_of_isHyperlinearGroup hhyp,
    fun h ↦ hsof (isSoficGroup_of_isPestovSofic h)⟩

end ModelTests
end HyperlinearNotSofic

#print axioms HyperlinearNotSofic.ModelTests.isHyperlinearGroup_of_isSoficGroup
#print axioms HyperlinearNotSofic.ModelTests.test_isSoficGroup_of_finite
#print axioms HyperlinearNotSofic.ModelTests.test_isSoficGroup_int
#print axioms HyperlinearNotSofic.ModelTests.test_isHyperlinearGroup_of_finite
#print axioms HyperlinearNotSofic.ModelTests.test_isHyperlinearGroup_int
#print axioms HyperlinearNotSofic.ModelTests.test_int_countable_hyperlinear_sofic
#print axioms HyperlinearNotSofic.ModelTests.test_infinite_of_not_isSoficGroup
#print axioms HyperlinearNotSofic.ModelTests.test_soficSeparation_is_not_vacuous
#print axioms HyperlinearNotSofic.ModelTests.test_hyperlinearSeparation_is_not_vacuous
#print axioms HyperlinearNotSofic.ModelTests.test_isSoficGroup_model_injOn
#print axioms HyperlinearNotSofic.ModelTests.test_isHyperlinearGroup_model_injOn
#print axioms HyperlinearNotSofic.ModelTests.test_identity_clause_is_implied
#print axioms HyperlinearNotSofic.ModelTests.test_hyperlinear_identity_clause_is_implied
#print axioms HyperlinearNotSofic.ModelTests.isSoficGroup_iff_isPestovSofic
#print axioms HyperlinearNotSofic.ModelTests.isPestovHyperlinear_of_isHyperlinearGroup
#print axioms HyperlinearNotSofic.ModelTests.exists_countable_pestovHyperlinear_not_pestovSofic
