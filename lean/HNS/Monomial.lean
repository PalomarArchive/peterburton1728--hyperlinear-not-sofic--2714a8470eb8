module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.Linarith

/-!
# Monomial matrices

`Mon π w` is the matrix of the permutation `π` with weights `w`: its entry at
`(π i, i)` is `w i`, and all other entries vanish.

* `Mon_mul`, `Mon_one`: monomial matrices multiply like weighted permutations;
* `Mon_mem_unitaryGroup`: weights of modulus one give a unitary matrix;
* `sum_normSq_Mon_sub`: the squared Hilbert–Schmidt distance of two monomial
  matrices, column by column.
-/

@[expose] public section

namespace HNS

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The monomial matrix of a permutation with weights. -/
def Mon (π : Equiv.Perm I) (w : I → ℂ) : Matrix I I ℂ :=
  fun i' i ↦ if i' = π i then w i else 0

omit [Fintype I] in
theorem Mon_apply (π : Equiv.Perm I) (w : I → ℂ) (i' i : I) :
    Mon π w i' i = if i' = π i then w i else 0 := rfl

theorem Mon_mul (π π' : Equiv.Perm I) (w w' : I → ℂ) :
    Mon π w * Mon π' w' = Mon (π * π') (fun i ↦ w (π' i) * w' i) := by
  ext i' i
  rw [Matrix.mul_apply, Finset.sum_eq_single (π' i)]
  · show (if i' = π (π' i) then w (π' i) else 0) * (if π' i = π' i then w' i else 0) =
      if i' = (π * π') i then w (π' i) * w' i else 0
    rw [ite_eq_left (rfl : π' i = π' i)]
    by_cases h : i' = π (π' i)
    · rw [ite_eq_left h, ite_eq_left (show i' = (π * π') i from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ i' = (π * π') i from h), zero_mul]
  · intro j _ hj
    rw [Mon_apply, Mon_apply, ite_eq_right hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem Mon_one : Mon (1 : Equiv.Perm I) (fun _ ↦ 1) = 1 := by
  ext i' i
  rw [Mon_apply, Matrix.one_apply, Equiv.Perm.one_apply]

/-- A monomial matrix with weights of modulus one is unitary. -/
theorem Mon_mem_unitaryGroup (π : Equiv.Perm I) (w : I → ℂ)
    (hw : ∀ i, Complex.normSq (w i) = 1) : Mon π w ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i' i
  rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
  · rw [Matrix.star_apply, Mon_apply, Mon_apply, Matrix.one_apply, ite_eq_left (rfl : π i = π i)]
    by_cases h : i' = i
    · subst h
      rw [ite_eq_left (rfl : π i' = π i'), ite_eq_left (rfl : i' = i')]
      have h1 : star (w i') * w i' = (Complex.normSq (w i') : ℂ) := by
        rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
      rw [h1, hw, Complex.ofReal_one]
    · have h2 : π i ≠ π i' := fun h' ↦ h (π.injective h').symm
      rw [ite_eq_right h2, ite_eq_right h, star_zero, zero_mul]
  · intro j _ hj
    rw [Mon_apply, ite_eq_right hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The squared Hilbert–Schmidt distance of two monomial matrices. -/
theorem sum_normSq_Mon_sub (π π' : Equiv.Perm I) (w w' : I → ℂ) :
    ∑ i', ∑ i, Complex.normSq (Mon π w i' i - Mon π' w' i' i) =
      ∑ i, (if π i = π' i then Complex.normSq (w i - w' i)
        else Complex.normSq (w i) + Complex.normSq (w' i)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : π i = π' i
  · rw [ite_eq_left h, Finset.sum_eq_single (π i)]
    · rw [Mon_apply, Mon_apply, ite_eq_left (rfl : π i = π i), ite_eq_left h]
    · intro j _ hj
      have hj' : j ≠ π' i := fun hEq ↦ hj (hEq.trans h.symm)
      rw [Mon_apply, Mon_apply, ite_eq_right hj, ite_eq_right hj', sub_zero, map_zero]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [ite_eq_right h, Finset.sum_eq_add (π i) (π' i) h]
    · rw [Mon_apply, Mon_apply, Mon_apply, Mon_apply, ite_eq_left (rfl : π i = π i),
        ite_eq_right h, ite_eq_left (rfl : π' i = π' i), ite_eq_right (Ne.symm h), sub_zero,
        zero_sub, Complex.normSq_neg]
    · intro j _ hj
      rw [Mon_apply, Mon_apply, ite_eq_right hj.1, ite_eq_right hj.2, sub_zero, map_zero]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
    · intro hn
      exact absurd (Finset.mem_univ _) hn

end HNS
