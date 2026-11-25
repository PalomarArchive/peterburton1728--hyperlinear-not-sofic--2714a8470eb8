module

public import HNS.PropT
public import HNS.SoficBridge

/-!
# The witness is not sofic

The criterion `not_sofic_of_actors` applied to the witness `Wit`, its subgroup
`Gamma`, the marks `aW`, `bW`, `jW`, and the actors `S1W ^ (m+1)`, `S2W ^ (m+1)`
(`m = 0, 1, 2`), `DW`, `XW`.

* `wit_not_sofic`: `Wit` is not sofic in the sense of the class `SoficGroups.Sofic`
  of the Kun development.
* `wit_not_sofic_models`: `Wit` is not sofic in the finite-set normalized-Hamming
  formulation with the carrier unpacked, which is the body of `IsSoficGroup Wit`
  of the statement file.
-/

@[expose] public section

namespace HNS

/-- If `s a s⁻¹ = a c` and `s c s⁻¹ = c`, then `sⁿ a s⁻ⁿ = a cⁿ`. -/
theorem conj_pow_mul {G : Type*} [Group G] (s a c : G) (h1 : s * a * s⁻¹ = a * c)
    (h2 : s * c * s⁻¹ = c) (n : ℕ) : s ^ n * a * (s ^ n)⁻¹ = a * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h3 : s * c ^ n * s⁻¹ = c ^ n := by rw [← conj_pow, h2]
      calc s ^ (n + 1) * a * (s ^ (n + 1))⁻¹ = s * (s ^ n * a * (s ^ n)⁻¹) * s⁻¹ := by
            rw [pow_succ']
            group
        _ = s * (a * c ^ n) * s⁻¹ := by rw [ih]
        _ = (s * a * s⁻¹) * (s * c ^ n * s⁻¹) := by group
        _ = a * c * c ^ n := by rw [h1, h3]
        _ = a * c ^ (n + 1) := by rw [pow_succ', mul_assoc]

/-- If `s c s⁻¹ = c`, then `sⁿ c s⁻ⁿ = c`. -/
theorem conj_pow_fixed {G : Type*} [Group G] (s c : G) (h : s * c * s⁻¹ = c) (n : ℕ) :
    s ^ n * c * (s ^ n)⁻¹ = c := by
  have hsc : s * c = c * s := by
    calc s * c = s * c * s⁻¹ * s := by group
      _ = c * s := by rw [h]
  have hcomm : Commute s c := hsc
  rw [(hcomm.pow_left n).eq]
  group

/-- The actors, as elements of the actor group. -/
noncomputable def actorElt : Actor → actorGroup Dyadic
  | .s1 m => S1act ^ ((m : ℕ) + 1)
  | .s2 m => S2act ^ ((m : ℕ) + 1)
  | .d => Dact
  | .x => Xact

/-- The actors in the witness. -/
noncomputable def actorW (i : Actor) : Wit := toWit (SemidirectProduct.inr (actorElt i))

/-- Conjugation by an actor, as an automorphism of `Gamma`. -/
noncomputable def conjGamma (B : actorGroup Dyadic) : ↥Gamma ≃* ↥Gamma where
  toFun g := ⟨toWit (SemidirectProduct.inr B) * g * (toWit (SemidirectProduct.inr B))⁻¹,
    actor_conj_mem_Gamma B g.2⟩
  invFun g := ⟨(toWit (SemidirectProduct.inr B))⁻¹ * g * toWit (SemidirectProduct.inr B), by
    have h := actor_conj_mem_Gamma B⁻¹ g.2
    simp only [map_inv, inv_inv] at h
    exact h⟩
  left_inv g := by
    apply Subtype.ext
    show (toWit (SemidirectProduct.inr B))⁻¹ *
      (toWit (SemidirectProduct.inr B) * (g : Wit) * (toWit (SemidirectProduct.inr B))⁻¹) *
        toWit (SemidirectProduct.inr B) = g
    group
  right_inv g := by
    apply Subtype.ext
    show toWit (SemidirectProduct.inr B) *
      ((toWit (SemidirectProduct.inr B))⁻¹ * (g : Wit) * toWit (SemidirectProduct.inr B)) *
        (toWit (SemidirectProduct.inr B))⁻¹ = g
    group
  map_mul' g g' := by
    apply Subtype.ext
    show toWit (SemidirectProduct.inr B) * ((g : Wit) * (g' : Wit)) *
        (toWit (SemidirectProduct.inr B))⁻¹ =
      (toWit (SemidirectProduct.inr B) * (g : Wit) * (toWit (SemidirectProduct.inr B))⁻¹) *
        (toWit (SemidirectProduct.inr B) * (g' : Wit) * (toWit (SemidirectProduct.inr B))⁻¹)
    group

theorem conjGamma_coe (B : actorGroup Dyadic) (g : ↥Gamma) :
    ((conjGamma B g : ↥Gamma) : Wit) =
      toWit (SemidirectProduct.inr B) * g * (toWit (SemidirectProduct.inr B))⁻¹ := rfl

/-- The marks, as elements of `Gamma`. -/
noncomputable def aΓ : ↥Gamma := ⟨aW, aW_mem_Gamma⟩
/-- The mark `b` in `Gamma`. -/
noncomputable def bΓ : ↥Gamma := ⟨bW, bW_mem_Gamma⟩
/-- The mark `j` in `Gamma`. -/
noncomputable def jΓ : ↥Gamma := ⟨jW, jW_mem_Gamma⟩

theorem zc_mem_center (c : Fin 3 → Dyadic) (h : toWit (zc c) ∈ Gamma) :
    (⟨toWit (zc c), h⟩ : ↥Gamma) ∈ Subgroup.center ↥Gamma :=
  Subgroup.mem_center_iff.mpr (fun g ↦ Subtype.ext (toWit_zc_comm_Gamma c g.2).symm)

theorem toWit_inr_pow (B : actorGroup Dyadic) (n : ℕ) :
    toWit (SemidirectProduct.inr (B ^ n)) = toWit (SemidirectProduct.inr B) ^ n := by
  rw [map_pow, map_pow]

/-- **The witness is not sofic.** -/
theorem wit_not_sofic : ¬ SoficGroups.Sofic Wit := by
  obtain ⟨KP⟩ := gamma_kazhdanPair
  obtain ⟨S₀, hS₀⟩ := gamma_fg
  have hS1b : S1W * bW⁻¹ * S1W⁻¹ = bW⁻¹ := by rw [← conj_inv, S1W_conj_bW]
  have hS2a : S2W * aW⁻¹ * S2W⁻¹ = aW⁻¹ := by rw [← conj_inv, S2W_conj_aW]
  refine not_sofic_of_actors Gamma KP S₀ hS₀ aΓ bΓ jΓ (zc_mem_center _ _) (zc_mem_center _ _)
    (zc_mem_center _ _) (Subtype.ext jW_mul_jW) (fun h ↦ jW_ne_one (congrArg Subtype.val h))
    actorW (fun i ↦ conjGamma (actorElt i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i g
    rw [conjGamma_coe]
    show toWit (SemidirectProduct.inr (actorElt i)) * (g : Wit) *
      (toWit (SemidirectProduct.inr (actorElt i)))⁻¹ * toWit (SemidirectProduct.inr (actorElt i)) =
        toWit (SemidirectProduct.inr (actorElt i)) * (g : Wit)
    group
  · intro m
    apply Subtype.ext
    rw [conjGamma_coe]
    show toWit (SemidirectProduct.inr (S1act ^ ((m : ℕ) + 1))) * aW *
      (toWit (SemidirectProduct.inr (S1act ^ ((m : ℕ) + 1))))⁻¹ = aW * bW⁻¹ ^ ((m : ℕ) + 1)
    rw [toWit_inr_pow]
    exact conj_pow_mul S1W aW bW⁻¹ S1W_conj_aW hS1b _
  · intro m
    apply Subtype.ext
    rw [conjGamma_coe]
    show toWit (SemidirectProduct.inr (S1act ^ ((m : ℕ) + 1))) * bW *
      (toWit (SemidirectProduct.inr (S1act ^ ((m : ℕ) + 1))))⁻¹ = bW
    rw [toWit_inr_pow]
    exact conj_pow_fixed S1W bW S1W_conj_bW _
  · intro m
    apply Subtype.ext
    rw [conjGamma_coe]
    show toWit (SemidirectProduct.inr (S2act ^ ((m : ℕ) + 1))) * bW *
      (toWit (SemidirectProduct.inr (S2act ^ ((m : ℕ) + 1))))⁻¹ = bW * aW⁻¹ ^ ((m : ℕ) + 1)
    rw [toWit_inr_pow]
    exact conj_pow_mul S2W bW aW⁻¹ S2W_conj_bW hS2a _
  · intro m
    apply Subtype.ext
    rw [conjGamma_coe]
    show toWit (SemidirectProduct.inr (S2act ^ ((m : ℕ) + 1))) * aW *
      (toWit (SemidirectProduct.inr (S2act ^ ((m : ℕ) + 1))))⁻¹ = aW
    rw [toWit_inr_pow]
    exact conj_pow_fixed S2W aW S2W_conj_aW _
  · apply Subtype.ext
    exact DW_conj_aW_sq
  · apply Subtype.ext
    exact DW_conj_bW
  · apply Subtype.ext
    exact XW_conj_aW

/-- The witness is countable. -/
theorem wit_countable : Countable Wit := inferInstance

/-- The subgroup `Gamma` of the witness is infinite. -/
theorem gamma_infinite : Infinite ↥Gamma := inferInstance

/-- **The witness is not sofic**, in the finite-set normalized-Hamming
formulation with the carrier unpacked. -/
theorem wit_not_sofic_models :
    ¬ ∀ (F : Finset Wit) (ε : ℝ), 0 < ε →
      ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (σ : Wit → Equiv.Perm Y),
        0 < Fintype.card Y ∧
        (∀ g ∈ F, ∀ k ∈ F, dY (σ (g * k)) (σ g * σ k) ≤ ε) ∧
        (∀ g ∈ F, ∀ k ∈ F, g ≠ k → 1 - ε ≤ dY (σ g) (σ k)) :=
  fun h ↦ wit_not_sofic (sofic_of_models h)

end HNS
