module

public import HNS.Witness
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# The actors `X`, `S₁`, `S₂`, `D` and the marks `a`, `b`, `j`, `z`

Over `ℤ[1/2]`, with `z = (1 + e₀)·I`, `a = (1 + e₁)·I`, `b = (1 + e₂)·I` and
`j = (1 + e₀/2)·I` in `Pre Dyadic`:

* `X a X⁻¹ = j a`;
* `S₁ a S₁⁻¹ = a b⁻¹` and `S₁ b S₁⁻¹ = b`;
* `S₂ b S₂⁻¹ = b a⁻¹` and `S₂ a S₂⁻¹ = a`;
* `D a² D⁻¹ = a` and `D b D⁻¹ = b²`;
* `j² = z`, and `z` is central.
-/

@[expose] public section

namespace HNS

open HAlg

namespace Dyadic

theorem half_mul_two : half * (2 : Dyadic) = 1 := by
  rw [mul_comm]
  exact two_mul_half

theorem half_add_half : half + half = (1 : Dyadic) := by
  rw [← two_mul, two_mul_half]

end Dyadic

section General

variable {K : Type*} [CommRing K]

theorem czScalar_zero : czScalar (0 : Fin 3 → K) = 1 := by
  apply Units.ext
  change (Matrix.diagonal fun _ ↦ cz (0 : Fin 3 → K)) = 1
  simp [cz_zero]

theorem zc_zero : zc (0 : Fin 3 → K) = 1 := by
  rw [zc, czScalar_zero, map_one]

theorem zc_inv (c : Fin 3 → K) : (zc c)⁻¹ = zc (-c) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [zc_mul, neg_add_cancel, zc_zero]

/-- The central scalars commute with all of `GL₃(HAlg K)` inside `Pre K`. -/
theorem zc_comm_inl (c : Fin 3 → K) (g : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ) :
    zc c * (SemidirectProduct.inl g : Pre K) = SemidirectProduct.inl g * zc c := by
  rw [zc, ← map_mul, ← map_mul, czScalar_comm]

end General

/-! ### The four actors -/

/-- `X = I + (1/2) E₀₁`. -/
noncomputable def Xmat : (Matrix (Fin 3) (Fin 3) Dyadic)ˣ :=
  elementaryUnit 0 1 (by decide) Dyadic.half

/-- `S₁ = I − E₂₁`. -/
noncomputable def S1mat : (Matrix (Fin 3) (Fin 3) Dyadic)ˣ :=
  elementaryUnit 2 1 (by decide) (-1)

/-- `S₂ = I − E₁₂`. -/
noncomputable def S2mat : (Matrix (Fin 3) (Fin 3) Dyadic)ˣ :=
  elementaryUnit 1 2 (by decide) (-1)

/-- `D = diag(1, 1/2, 2)`. -/
noncomputable def Dmat : (Matrix (Fin 3) (Fin 3) Dyadic)ˣ where
  val := Matrix.diagonal ![1, Dyadic.half, 2]
  inv := Matrix.diagonal ![1, 2, Dyadic.half]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [Dyadic.half_mul_two, Dyadic.two_mul_half]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [Dyadic.half_mul_two, Dyadic.two_mul_half]

theorem Xmat_mulVec (v : Fin 3 → Dyadic) :
    (Xmat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec v = ![v 0 + Dyadic.half * v 1, v 1, v 2] := by
  ext k
  fin_cases k <;>
    simp [Xmat, elementaryUnit, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

theorem S1mat_mulVec (v : Fin 3 → Dyadic) :
    (S1mat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec v = ![v 0, v 1, v 2 - v 1] := by
  ext k
  fin_cases k <;>
    simp [S1mat, elementaryUnit, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, sub_eq_add_neg]
  ring

theorem S2mat_mulVec (v : Fin 3 → Dyadic) :
    (S2mat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec v = ![v 0, v 1 - v 2, v 2] := by
  ext k
  fin_cases k <;>
    simp [S2mat, elementaryUnit, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, sub_eq_add_neg]
  ring

theorem Dmat_mulVec (v : Fin 3 → Dyadic) :
    (Dmat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec v = ![v 0, Dyadic.half * v 1, 2 * v 2] := by
  ext k
  fin_cases k <;> simp [Dmat, Matrix.mulVec_diagonal]

theorem e_zero : (e 0 : Fin 3 → Dyadic) = ![1, 0, 0] := by
  ext k; fin_cases k <;> simp [e]

theorem e_one : (e 1 : Fin 3 → Dyadic) = ![0, 1, 0] := by
  ext k; fin_cases k <;> simp [e]

theorem e_two : (e 2 : Fin 3 → Dyadic) = ![0, 0, 1] := by
  ext k; fin_cases k <;> simp [e]

/-- `X`, as an actor. -/
noncomputable def Xact : actorGroup Dyadic :=
  ⟨Xmat, by
    change (Xmat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 0) = e 0
    rw [Xmat_mulVec, e_zero]; simp⟩

/-- `S₁`, as an actor. -/
noncomputable def S1act : actorGroup Dyadic :=
  ⟨S1mat, by
    change (S1mat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 0) = e 0
    rw [S1mat_mulVec, e_zero]; simp⟩

/-- `S₂`, as an actor. -/
noncomputable def S2act : actorGroup Dyadic :=
  ⟨S2mat, by
    change (S2mat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 0) = e 0
    rw [S2mat_mulVec, e_zero]; simp⟩

/-- `D`, as an actor. -/
noncomputable def Dact : actorGroup Dyadic :=
  ⟨Dmat, by
    change (Dmat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 0) = e 0
    rw [Dmat_mulVec, e_zero]; simp⟩

/-! ### The marks and the actor elements in `Pre Dyadic` -/

/-- The central element that will be killed. -/
noncomputable def zElt : Pre Dyadic := zc (e 0)

/-- The mark `a`. -/
noncomputable def aElt : Pre Dyadic := zc (e 1)

/-- The mark `b`. -/
noncomputable def bElt : Pre Dyadic := zc (e 2)

/-- The mark `j`, a square root of `z`. -/
noncomputable def jElt : Pre Dyadic := zc (Dyadic.half • e 0)

/-- The actor `X` in `Pre Dyadic`. -/
noncomputable def XElt : Pre Dyadic := SemidirectProduct.inr Xact

/-- The actor `S₁` in `Pre Dyadic`. -/
noncomputable def S1Elt : Pre Dyadic := SemidirectProduct.inr S1act

/-- The actor `S₂` in `Pre Dyadic`. -/
noncomputable def S2Elt : Pre Dyadic := SemidirectProduct.inr S2act

/-- The actor `D` in `Pre Dyadic`. -/
noncomputable def DElt : Pre Dyadic := SemidirectProduct.inr Dact

theorem half_smul_e0_add :
    Dyadic.half • (e 0 : Fin 3 → Dyadic) + Dyadic.half • e 0 = e 0 := by
  ext k
  simp [← add_mul, Dyadic.half_add_half]

theorem jElt_mul_jElt : jElt * jElt = zElt := by
  rw [jElt, zElt, zc_mul, half_smul_e0_add]

/-- `X a X⁻¹ = j a`. -/
theorem X_conj_a : XElt * aElt * XElt⁻¹ = jElt * aElt := by
  rw [XElt, aElt, jElt, inr_mul_zc_mul_inv, zc_mul]
  congr 1
  change (Xmat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 1) = _
  rw [Xmat_mulVec, e_one, e_zero]
  ext k; fin_cases k <;> simp

/-- `S₁ a S₁⁻¹ = a b⁻¹`. -/
theorem S1_conj_a : S1Elt * aElt * S1Elt⁻¹ = aElt * bElt⁻¹ := by
  rw [S1Elt, aElt, bElt, inr_mul_zc_mul_inv, zc_inv, zc_mul]
  congr 1
  change (S1mat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 1) = _
  rw [S1mat_mulVec, e_one, e_two]
  ext k; fin_cases k <;> simp

/-- `S₁ b S₁⁻¹ = b`. -/
theorem S1_conj_b : S1Elt * bElt * S1Elt⁻¹ = bElt := by
  rw [S1Elt, bElt, inr_mul_zc_mul_inv]
  congr 1
  change (S1mat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 2) = _
  rw [S1mat_mulVec, e_two]
  ext k; fin_cases k <;> simp

/-- `S₂ b S₂⁻¹ = b a⁻¹`. -/
theorem S2_conj_b : S2Elt * bElt * S2Elt⁻¹ = bElt * aElt⁻¹ := by
  rw [S2Elt, aElt, bElt, inr_mul_zc_mul_inv, zc_inv, zc_mul]
  congr 1
  change (S2mat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 2) = _
  rw [S2mat_mulVec, e_one, e_two]
  ext k; fin_cases k <;> simp

/-- `S₂ a S₂⁻¹ = a`. -/
theorem S2_conj_a : S2Elt * aElt * S2Elt⁻¹ = aElt := by
  rw [S2Elt, aElt, inr_mul_zc_mul_inv]
  congr 1
  change (S2mat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 1) = _
  rw [S2mat_mulVec, e_one]
  ext k; fin_cases k <;> simp

/-- `D a² D⁻¹ = a`. -/
theorem D_conj_a_sq : DElt * (aElt * aElt) * DElt⁻¹ = aElt := by
  rw [DElt, aElt, zc_mul, inr_mul_zc_mul_inv]
  congr 1
  change (Dmat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 1 + e 1) = _
  rw [Dmat_mulVec, e_one]
  ext k; fin_cases k <;> simp [← two_mul, Dyadic.half_mul_two]

/-- `D b D⁻¹ = b²`. -/
theorem D_conj_b : DElt * bElt * DElt⁻¹ = bElt * bElt := by
  rw [DElt, bElt, zc_mul, inr_mul_zc_mul_inv]
  congr 1
  change (Dmat : Matrix (Fin 3) (Fin 3) Dyadic).mulVec (e 2) = _
  rw [Dmat_mulVec, e_two]
  ext k; fin_cases k <;> simp
  norm_num

/-- `z` is central in `Pre Dyadic`. -/
theorem zElt_comm (p : Pre Dyadic) : zElt * p = p * zElt :=
  zc_e0_comm p

end HNS
