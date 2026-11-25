module

public import HNS.HeisAlg
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Tactic.FinCases

/-!
# The central scalars of `EL₃(HAlg K)`

The scalar matrices `(1 + c)·I` lie in the elementary group and commute with
every invertible matrix.  They form a central copy of `(K³, +)`.

`elementaryUnit` and `elementaryGroup` are the definitions of
`GroupApproximation/Leavitt/ElementaryGroup.lean` in SauersML/group-approximation
(Apache-2.0), copied so that this file is self-contained until that module is ported.
-/

@[expose] public section

namespace HNS

section Elementary

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

theorem single_mul_self_eq_zero (i j : ι) (h : i ≠ j) (a : R) :
    Matrix.single i j a * Matrix.single i j a = 0 :=
  Matrix.single_mul_single_of_ne (c := a) i j i h.symm a

/-- The elementary matrix `x_{ij}(a)`, with its inverse written explicitly. -/
def elementaryUnit (i j : ι) (h : i ≠ j) (a : R) : (Matrix ι ι R)ˣ where
  val := 1 + Matrix.single i j a
  inv := 1 - Matrix.single i j a
  val_inv := by
    have hx := single_mul_self_eq_zero i j h a
    noncomm_ring [hx]
  inv_val := by
    have hx := single_mul_self_eq_zero i j h a
    noncomm_ring [hx]

/-- `EL_ι(R)`. -/
def elementaryGroup (ι R : Type*) [Fintype ι] [DecidableEq ι] [Ring R] :
    Subgroup (Matrix ι ι R)ˣ :=
  Subgroup.closure
    {z | ∃ (i j : ι) (h : i ≠ j) (a : R), elementaryUnit i j h a = z}

theorem elementaryUnit_mem (i j : ι) (h : i ≠ j) (a : R) :
    elementaryUnit i j h a ∈ elementaryGroup ι R :=
  Subgroup.subset_closure ⟨i, j, h, a, rfl⟩

/-- A unit whose matrix is `1 + (x y) E_ii`, where `y x = 0`, is elementary: it is
the commutator of `x_{ij}(x)` and `x_{ji}(y)`. -/
theorem mem_elementaryGroup_of_eq_one_add_single (i j : ι) (h : i ≠ j) (x y : R)
    (hyx : y * x = 0) (w : (Matrix ι ι R)ˣ)
    (hw : (w : Matrix ι ι R) = 1 + Matrix.single i i (x * y)) :
    w ∈ elementaryGroup ι R := by
  have key : w = elementaryUnit i j h x * elementaryUnit j i h.symm y *
      (elementaryUnit i j h x)⁻¹ * (elementaryUnit j i h.symm y)⁻¹ := by
    apply Units.ext
    rw [hw]
    change 1 + Matrix.single i i (x * y) =
      (1 + Matrix.single i j x) * (1 + Matrix.single j i y) *
        (1 - Matrix.single i j x) * (1 - Matrix.single j i y)
    exact (commutator_single_single i j h x y hyx).symm
  rw [key]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (elementaryUnit_mem i j h x) (elementaryUnit_mem j i h.symm y))
    (Subgroup.inv_mem _ (elementaryUnit_mem i j h x)))
    (Subgroup.inv_mem _ (elementaryUnit_mem j i h.symm y))

end Elementary

namespace HAlg

variable {K : Type*} [CommRing K]

/-- The scalar matrix with diagonal entries `1 + c`, as a unit. -/
def czScalar (c : Fin 3 → K) : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ where
  val := Matrix.diagonal fun _ ↦ cz c
  inv := Matrix.diagonal fun _ ↦ cz (-c)
  val_inv := by simp [Matrix.diagonal_mul_diagonal, cz_mul_cz, cz_zero]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, cz_mul_cz, cz_zero]

theorem czScalar_mul (c d : Fin 3 → K) : czScalar c * czScalar d = czScalar (c + d) := by
  apply Units.ext
  change (Matrix.diagonal fun _ ↦ cz c) * (Matrix.diagonal fun _ ↦ cz d) =
    Matrix.diagonal fun _ ↦ cz (c + d)
  simp [Matrix.diagonal_mul_diagonal, cz_mul_cz]

/-- The scalars `(1 + c)·I` are central among all invertible matrices. -/
theorem czScalar_comm (c : Fin 3 → K) (g : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ) :
    czScalar c * g = g * czScalar c := by
  apply Units.ext
  change (Matrix.diagonal fun _ ↦ cz c) * (g : Matrix (Fin 3) (Fin 3) (HAlg K)) =
    (g : Matrix (Fin 3) (Fin 3) (HAlg K)) * Matrix.diagonal fun _ ↦ cz c
  ext a b : 1
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, cz_comm]

/-- The diagonal matrix with `1 + c` in position `i` and `1` elsewhere, as a unit. -/
def czAt (i : Fin 3) (c : Fin 3 → K) : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ where
  val := 1 + Matrix.single i i (ofC c)
  inv := 1 - Matrix.single i i (ofC c)
  val_inv := by
    have hx : Matrix.single i i (ofC c) * Matrix.single i i (ofC c) = 0 := by
      rw [Matrix.single_mul_single_same]
      have : ofC c * ofC c = 0 := by ext <;> simp
      rw [this, Matrix.single_zero]
    noncomm_ring [hx]
  inv_val := by
    have hx : Matrix.single i i (ofC c) * Matrix.single i i (ofC c) = 0 := by
      rw [Matrix.single_mul_single_same]
      have : ofC c * ofC c = 0 := by ext <;> simp
      rw [this, Matrix.single_zero]
    noncomm_ring [hx]

theorem czAt_mem (i j : Fin 3) (h : i ≠ j) (c : Fin 3 → K) :
    czAt i c ∈ elementaryGroup (Fin 3) (HAlg K) := by
  refine mem_elementaryGroup_of_eq_one_add_single i j h (ofU c) (ofV 1)
    (ofV_mul_ofU 1 c) (czAt i c) ?_
  rw [ofU_mul_ofV, one_smul]
  rfl

theorem czScalar_eq_prod (c : Fin 3 → K) :
    czScalar c = czAt 0 c * czAt 1 c * czAt 2 c := by
  apply Units.ext
  let E : Fin 3 → Matrix (Fin 3) (Fin 3) (HAlg K) := fun i ↦ Matrix.single i i (ofC c)
  change (Matrix.diagonal fun _ ↦ cz c) = (1 + E 0) * (1 + E 1) * (1 + E 2)
  have h01 : E 0 * E 1 = 0 :=
    Matrix.single_mul_single_of_ne (c := ofC c) (0 : Fin 3) (0 : Fin 3) (1 : Fin 3)
      (by decide) (ofC c)
  have h02 : E 0 * E 2 = 0 :=
    Matrix.single_mul_single_of_ne (c := ofC c) (0 : Fin 3) (0 : Fin 3) (2 : Fin 3)
      (by decide) (ofC c)
  have h12 : E 1 * E 2 = 0 :=
    Matrix.single_mul_single_of_ne (c := ofC c) (1 : Fin 3) (1 : Fin 3) (2 : Fin 3)
      (by decide) (ofC c)
  have h012 : E 0 * (E 1 * E 2) = 0 := by rw [h12, mul_zero]
  have hprod : (1 + E 0) * (1 + E 1) * (1 + E 2) = 1 + E 0 + E 1 + E 2 := by
    noncomm_ring [h01, h02, h12, h012]
  rw [hprod]
  ext a b : 1
  fin_cases a <;> fin_cases b <;>
    simp [E, ← one_add_ofC]

/-- The scalars `(1 + c)·I` are elementary. -/
theorem czScalar_mem (c : Fin 3 → K) : czScalar c ∈ elementaryGroup (Fin 3) (HAlg K) := by
  rw [czScalar_eq_prod]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (czAt_mem 0 1 (by decide) c)
    (czAt_mem 1 2 (by decide) c)) (czAt_mem 2 0 (by decide) c)

end HAlg

end HNS
