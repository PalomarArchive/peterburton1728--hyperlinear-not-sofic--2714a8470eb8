module

public import HNS.Central
public import HNS.FinGen
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The group `GL₃(HAlg K) ⋊ actors`

The actors are the invertible 3×3 matrices over `K` fixing `e₀`.  They act on
`HAlg K` by ring automorphisms, hence on `GL₃(HAlg K)` entrywise.  In the
semidirect product `Pre K` the scalar `(1 + e₀)·I` is central, the elementary
group is preserved by the actors, and an actor `B` conjugates the central
scalar `(1 + c)·I` to `(1 + B c)·I`.
-/

@[expose] public section

namespace HNS

open HAlg

variable {K : Type*} [CommRing K]

/-- The ring automorphism of `HAlg K` given by an invertible 3×3 matrix. -/
def actEquiv (B : (Matrix (Fin 3) (Fin 3) K)ˣ) : HAlg K ≃+* HAlg K where
  toFun := act (B : Matrix (Fin 3) (Fin 3) K)
  invFun := act ((B⁻¹ : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K)
  left_inv x := by rw [← act_mul, Units.inv_mul, act_one]
  right_inv x := by rw [← act_mul, Units.mul_inv, act_one]
  map_mul' := (act (B : Matrix (Fin 3) (Fin 3) K)).map_mul
  map_add' := (act (B : Matrix (Fin 3) (Fin 3) K)).map_add

theorem actEquiv_apply (B : (Matrix (Fin 3) (Fin 3) K)ˣ) (x : HAlg K) :
    actEquiv B x = act (B : Matrix (Fin 3) (Fin 3) K) x := rfl

/-- `B ↦ actEquiv B` as a group homomorphism into the ring automorphisms. -/
def actHom : (Matrix (Fin 3) (Fin 3) K)ˣ →* RingAut (HAlg K) where
  toFun := actEquiv
  map_one' := by
    apply RingEquiv.ext
    intro x
    exact act_one x
  map_mul' B C := by
    apply RingEquiv.ext
    intro x
    exact act_mul _ _ x

/-- A ring automorphism of `A` acts entrywise on the invertible 3×3 matrices over `A`. -/
def unitsMatrixAut (A : Type*) [Ring A] :
    RingAut A →* MulAut (Matrix (Fin 3) (Fin 3) A)ˣ where
  toFun g := Units.mapEquiv (RingEquiv.mapMatrix g).toMulEquiv
  map_one' := by
    apply MulEquiv.ext
    intro u
    apply Units.ext
    ext i j
    rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro u
    apply Units.ext
    ext i j
    rfl

/-- The actors: the stabilizer of `e₀` in `GL₃(K)`. -/
def actorGroup (K : Type*) [CommRing K] : Subgroup (Matrix (Fin 3) (Fin 3) K)ˣ where
  carrier := {B | (B : Matrix (Fin 3) (Fin 3) K).mulVec (e 0) = e 0}
  mul_mem' := by
    intro B C hB hC
    simp only [Set.mem_ofPred_eq] at hB hC ⊢
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hC, hB]
  one_mem' := by simp
  inv_mem' := by
    intro B hB
    simp only [Set.mem_ofPred_eq] at hB ⊢
    conv_lhs => rw [← hB]
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem actorGroup_mulVec_e0 (B : actorGroup K) :
    ((B : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K).mulVec (e 0) = e 0 :=
  B.2

/-- The action of the actors on `GL₃(HAlg K)`. -/
def actorAction (K : Type*) [CommRing K] :
    ↥(actorGroup K) →* MulAut (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ :=
  (unitsMatrixAut (HAlg K)).comp (actHom.comp (actorGroup K).subtype)

/-- `GL₃(HAlg K) ⋊ actors`. -/
abbrev Pre (K : Type*) [CommRing K] : Type _ :=
  (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ ⋊[actorAction K] ↥(actorGroup K)

theorem actorAction_apply_val (B : actorGroup K)
    (g : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ) :
    ((actorAction K B g : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ) :
        Matrix (Fin 3) (Fin 3) (HAlg K)) =
      (g : Matrix (Fin 3) (Fin 3) (HAlg K)).map
        (act ((B : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K)) := rfl

/-- An actor moves the central scalars through its matrix. -/
theorem actorAction_czScalar (B : actorGroup K) (c : Fin 3 → K) :
    actorAction K B (czScalar c) =
      czScalar (((B : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K).mulVec c) := by
  apply Units.ext
  rw [actorAction_apply_val]
  change (Matrix.diagonal fun _ ↦ cz c).map (act _) = Matrix.diagonal fun _ ↦ cz _
  rw [Matrix.diagonal_map (map_zero _)]
  simp only [act_cz]

/-- An actor sends elementary matrices to elementary matrices. -/
theorem actorAction_elementaryUnit (B : actorGroup K) (i j : Fin 3) (h : i ≠ j)
    (a : HAlg K) :
    actorAction K B (elementaryUnit i j h a) =
      elementaryUnit i j h
        (act ((B : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K) a) := by
  apply Units.ext
  rw [actorAction_apply_val]
  change (1 + Matrix.single i j a).map (act _) = 1 + Matrix.single i j (act _ a)
  ext k l : 1
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    map_add]
  split_ifs <;> simp

/-- The actors preserve the elementary group. -/
theorem actorAction_mem_elementaryGroup (B : actorGroup K)
    {g : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ}
    (hg : g ∈ elementaryGroup (Fin 3) (HAlg K)) :
    actorAction K B g ∈ elementaryGroup (Fin 3) (HAlg K) := by
  refine Subgroup.closure_induction
    (p := fun g _ ↦ actorAction K B g ∈ elementaryGroup (Fin 3) (HAlg K)) ?_ ?_ ?_ ?_ hg
  · rintro x ⟨i, j, h, a, rfl⟩
    rw [actorAction_elementaryUnit]
    exact elementaryUnit_mem i j h _
  · rw [map_one]
    exact Subgroup.one_mem _
  · intro x y _ _ hx hy
    rw [map_mul]
    exact Subgroup.mul_mem _ hx hy
  · intro x _ hx
    rw [map_inv]
    exact Subgroup.inv_mem _ hx

/-- The central scalar `(1 + c)·I`, as an element of `Pre K`. -/
def zc (c : Fin 3 → K) : Pre K := SemidirectProduct.inl (czScalar c)

theorem zc_mul (c d : Fin 3 → K) : zc c * zc d = zc (c + d) := by
  rw [zc, zc, ← map_mul, czScalar_mul, zc]

/-- Conjugation by an actor moves `zc c` to `zc (B c)`. -/
theorem inr_mul_zc_mul_inv (B : actorGroup K) (c : Fin 3 → K) :
    (SemidirectProduct.inr B : Pre K) * zc c * (SemidirectProduct.inr B)⁻¹ =
      zc (((B : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K).mulVec c) := by
  rw [zc, zc, ← actorAction_czScalar, SemidirectProduct.inl_aut, map_inv]

/-- `zc e₀` is central in `Pre K`. -/
theorem zc_e0_comm (p : Pre K) : zc (e 0) * p = p * zc (e 0) := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, zc,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply,
      actorAction_czScalar, actorGroup_mulVec_e0]
    exact czScalar_comm _ _
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, zc,
      SemidirectProduct.right_inl, one_mul, mul_one]

end HNS
