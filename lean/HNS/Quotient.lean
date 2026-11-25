module

public import HNS.Marks
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.NormNum

/-!
# The witness group `Wit = Pre ℤ[1/2] ⧸ ⟨z⟩`

`z` is central, so `⟨z⟩` is normal.  In the quotient the marks satisfy the
relations of the abstract criterion, `j² = 1` and `j ≠ 1`.  The subgroup `Gamma`
is the image of `EL₃(HAlg ℤ[1/2])`; it contains the marks, they commute with all
of it, and the actors normalize it.
-/

@[expose] public section

namespace HNS

open HAlg

section General

variable {K : Type*} [CommRing K]

theorem zc_injective : Function.Injective (zc : (Fin 3 → K) → Pre K) := by
  intro c d h
  have h1 : czScalar c = czScalar d := SemidirectProduct.inl_injective h
  have h2 := congrArg
    (fun u : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ ↦
      ((u : Matrix (Fin 3) (Fin 3) (HAlg K)) 0 0).c) h1
  simpa [czScalar] using h2

/-- `c ↦ zc c` as a homomorphism from the additive group `K³`. -/
def zcHom : Multiplicative (Fin 3 → K) →* Pre K where
  toFun c := zc (Multiplicative.toAdd c)
  map_one' := zc_zero
  map_mul' _ _ := (zc_mul _ _).symm

theorem zc_zpow (c : Fin 3 → K) (k : ℤ) : zc c ^ k = zc (k • c) := by
  have h := map_zpow (zcHom (K := K)) (Multiplicative.ofAdd c) k
  rw [← ofAdd_zsmul] at h
  exact h.symm

end General

instance zpowers_zElt_normal : (Subgroup.zpowers zElt).Normal := by
  constructor
  intro n hn g
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hc : Commute zElt g := zElt_comm g
  have h : g * zElt ^ k * g⁻¹ = zElt ^ k := by
    rw [← (hc.zpow_left k).eq, mul_inv_cancel_right]
  rw [h]
  exact Subgroup.zpow_mem_zpowers _ k

/-- The witness group. -/
abbrev Wit : Type := Pre Dyadic ⧸ Subgroup.zpowers zElt

/-- The quotient map. -/
noncomputable def toWit : Pre Dyadic →* Wit := QuotientGroup.mk' (Subgroup.zpowers zElt)

theorem toWit_surjective : Function.Surjective toWit :=
  QuotientGroup.mk'_surjective _

theorem toWit_eq_one_iff (p : Pre Dyadic) : toWit p = 1 ↔ p ∈ Subgroup.zpowers zElt :=
  QuotientGroup.eq_one_iff p

theorem toWit_zElt : toWit zElt = 1 :=
  (toWit_eq_one_iff zElt).mpr (Subgroup.mem_zpowers _)

theorem toWit_conj (g x : Pre Dyadic) :
    toWit g * toWit x * (toWit g)⁻¹ = toWit (g * x * g⁻¹) := by
  rw [map_mul, map_mul, map_inv]

/-- The mark `a` in the witness. -/
noncomputable def aW : Wit := toWit aElt
/-- The mark `b` in the witness. -/
noncomputable def bW : Wit := toWit bElt
/-- The mark `j` in the witness. -/
noncomputable def jW : Wit := toWit jElt
/-- The actor `X` in the witness. -/
noncomputable def XW : Wit := toWit XElt
/-- The actor `S₁` in the witness. -/
noncomputable def S1W : Wit := toWit S1Elt
/-- The actor `S₂` in the witness. -/
noncomputable def S2W : Wit := toWit S2Elt
/-- The actor `D` in the witness. -/
noncomputable def DW : Wit := toWit DElt

theorem jW_mul_jW : jW * jW = 1 := by
  rw [jW, ← map_mul, jElt_mul_jElt, toWit_zElt]

theorem XW_conj_aW : XW * aW * XW⁻¹ = jW * aW := by
  rw [XW, aW, jW, toWit_conj, X_conj_a, map_mul]

theorem S1W_conj_aW : S1W * aW * S1W⁻¹ = aW * bW⁻¹ := by
  rw [S1W, aW, bW, toWit_conj, S1_conj_a, map_mul, map_inv]

theorem S1W_conj_bW : S1W * bW * S1W⁻¹ = bW := by
  rw [S1W, bW, toWit_conj, S1_conj_b]

theorem S2W_conj_bW : S2W * bW * S2W⁻¹ = bW * aW⁻¹ := by
  rw [S2W, aW, bW, toWit_conj, S2_conj_b, map_mul, map_inv]

theorem S2W_conj_aW : S2W * aW * S2W⁻¹ = aW := by
  rw [S2W, aW, toWit_conj, S2_conj_a]

theorem DW_conj_aW_sq : DW * (aW * aW) * DW⁻¹ = aW := by
  rw [DW, aW, ← map_mul, toWit_conj, D_conj_a_sq]

theorem DW_conj_bW : DW * bW * DW⁻¹ = bW * bW := by
  rw [DW, bW, toWit_conj, D_conj_b, map_mul]

/-- No integer equals `1/2` in `ℤ[1/2]`. -/
theorem Dyadic.intCast_ne_half (k : ℤ) : (k : Dyadic) ≠ Dyadic.half := by
  intro h0
  have h2 : (2 : Dyadic) * (k : Dyadic) = 1 := by
    rw [h0]
    exact Dyadic.two_mul_half
  let f : Dyadic →+* ℚ :=
    IsLocalization.Away.lift (S := Dyadic) (2 : ℤ) (g := Int.castRingHom ℚ)
      (by simp [isUnit_iff_ne_zero])
  have h3 := congrArg f h2
  simp only [map_mul, map_ofNat, map_intCast, map_one] at h3
  have h4 : (2 * k : ℤ) = 1 := by exact_mod_cast h3
  omega

/-- `j` is not a power of `z`. -/
theorem jElt_notMem : jElt ∉ Subgroup.zpowers zElt := by
  intro h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [zElt, zc_zpow, jElt] at hk
  have h0 := congrFun (zc_injective hk) 0
  simp [e] at h0
  exact Dyadic.intCast_ne_half k h0

/-- `j ≠ 1` in the witness. -/
theorem jW_ne_one : jW ≠ 1 := by
  intro h
  exact jElt_notMem ((toWit_eq_one_iff jElt).mp h)

/-! ### The subgroup `Gamma` -/

/-- The map from `EL₃(HAlg ℤ[1/2])` to the witness. -/
noncomputable def gammaHom : ↥(elementaryGroup (Fin 3) (HAlg Dyadic)) →* Wit :=
  toWit.comp (SemidirectProduct.inl.comp (elementaryGroup (Fin 3) (HAlg Dyadic)).subtype)

/-- The image of the elementary group in the witness. -/
noncomputable def Gamma : Subgroup Wit := gammaHom.range

theorem toWit_zc_mem_Gamma (c : Fin 3 → Dyadic) : toWit (zc c) ∈ Gamma :=
  ⟨⟨czScalar c, czScalar_mem c⟩, rfl⟩

theorem aW_mem_Gamma : aW ∈ Gamma := toWit_zc_mem_Gamma _
theorem bW_mem_Gamma : bW ∈ Gamma := toWit_zc_mem_Gamma _
theorem jW_mem_Gamma : jW ∈ Gamma := toWit_zc_mem_Gamma _

/-- The central scalars commute with every element of `Gamma`. -/
theorem toWit_zc_comm_Gamma (c : Fin 3 → Dyadic) {γ : Wit} (hγ : γ ∈ Gamma) :
    toWit (zc c) * γ = γ * toWit (zc c) := by
  obtain ⟨g, rfl⟩ := hγ
  change toWit (zc c) * toWit (SemidirectProduct.inl g.1) =
    toWit (SemidirectProduct.inl g.1) * toWit (zc c)
  rw [← map_mul, ← map_mul, zc_comm_inl]

/-- Conjugation by an actor preserves `Gamma`. -/
theorem actor_conj_mem_Gamma (B : actorGroup Dyadic) {γ : Wit} (hγ : γ ∈ Gamma) :
    toWit (SemidirectProduct.inr B) * γ * (toWit (SemidirectProduct.inr B))⁻¹ ∈ Gamma := by
  obtain ⟨g, rfl⟩ := hγ
  refine ⟨⟨actorAction Dyadic B g.1, actorAction_mem_elementaryGroup B g.2⟩, ?_⟩
  change toWit (SemidirectProduct.inl (actorAction Dyadic B g.1)) =
    toWit (SemidirectProduct.inr B) * toWit (SemidirectProduct.inl g.1) *
      (toWit (SemidirectProduct.inr B))⁻¹
  rw [toWit_conj, SemidirectProduct.inl_aut, map_inv]

end HNS
