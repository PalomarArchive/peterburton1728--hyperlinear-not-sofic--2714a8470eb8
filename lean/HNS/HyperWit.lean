module

public import HNS.CosetRep
public import HNS.PreMap
public import HNS.CharSum

/-!
# The witness is hyperlinear

`wit_hyperlinear_models`: for every finite `F ⊆ Wit` and `ε > 0` there are unitary
matrices `σ g` over a non-empty finite index type, multiplicative on `F` up to
squared normalized Hilbert–Schmidt distance `ε` and separating distinct elements
of `F` by at least `2 - ε`.  This is the body of `IsHyperlinearGroup Wit` of the
statement file with the carrier unpacked; `hsD` has the body of its distance.

For `n = 2^(ℓ+1) + 1` the group `Pre (ZMod n)` is finite and the line
`{(1 + t C₀)·I}` is a central cyclic subgroup of order `n`.  `sigmaL ℓ r` is the
direct sum, over `k < r`, of the representations of `Pre (ZMod n)` induced from
the characters `t ↦ exp (2πi k t / n)` of the line, composed with reduction
modulo `n`.  A lift of `g ∈ Wit` is determined up to a power `z^m` of
`z = line 1`, which acts in the `k`-th summand by the scalar
`exp (2πi k m / n)`: close to `1` once `n` is large.  Two lifts of different
elements differ by an element `x` outside `⟨z⟩`; for large `ℓ` either `x` stays
outside the line, and the distance is exactly `2`, or `x = line c` with
`c = A / 2^B` not an integer, and for `r = 2^B` the distance is at least
`2 - 4π |A| / n`.
-/

@[expose] public section

namespace HNS

open Finset

open scoped Real

noncomputable instance quotFintype (ℓ : ℕ) :
    Fintype (Pre (ZMod (nn ℓ)) ⧸ lineSubgroup (ZMod (nn ℓ))) := Fintype.ofFinite _

noncomputable instance quotDecEq (ℓ : ℕ) :
    DecidableEq (Pre (ZMod (nn ℓ)) ⧸ lineSubgroup (ZMod (nn ℓ))) := Classical.decEq _

/-- The characters of the line at level `ℓ`, extended to the whole group. -/
noncomputable def chiL (ℓ r : ℕ) (k : Fin r) (x : Pre (ZMod (nn ℓ))) : ℂ :=
  ZMod.stdAddChar ((k : ℕ) • tau x)

theorem chiL_mul (ℓ r : ℕ) (k : Fin r) :
    ∀ x ∈ lineSubgroup (ZMod (nn ℓ)), ∀ x' ∈ lineSubgroup (ZMod (nn ℓ)),
      chiL ℓ r k (x * x') = chiL ℓ r k x * chiL ℓ r k x' := by
  rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩
  unfold chiL
  rw [line_mul, tau_line, tau_line, tau_line, smul_add, AddChar.map_add_eq_mul]

theorem chiL_normSq (ℓ r : ℕ) (k : Fin r) (x : Pre (ZMod (nn ℓ))) :
    Complex.normSq (chiL ℓ r k x) = 1 :=
  normSq_stdAddChar _

/-- The squared normalized Hilbert–Schmidt distance of two matrices. -/
noncomputable def hsD {I : Type} [Fintype I] (A B : Matrix I I ℂ) : ℝ :=
  (∑ i, ∑ j, Complex.normSq (A i j - B i j)) / Fintype.card I

/-- The index set at level `ℓ` with `r` summands. -/
abbrev IdxL (ℓ r : ℕ) : Type :=
  (Pre (ZMod (nn ℓ)) ⧸ lineSubgroup (ZMod (nn ℓ))) × Fin r

/-- The approximate representation at level `ℓ` with `r` summands. -/
noncomputable def sigmaL (ℓ r : ℕ) (p : Pre Dyadic) :
    Matrix (IdxL ℓ r) (IdxL ℓ r) ℂ :=
  cosetRep (lineSubgroup (ZMod (nn ℓ))) (chiL ℓ r) (preMap (red ℓ) p)

theorem sigmaL_mul (ℓ r : ℕ) (p q : Pre Dyadic) :
    sigmaL ℓ r (p * q) = sigmaL ℓ r p * sigmaL ℓ r q := by
  unfold sigmaL
  rw [map_mul]
  exact cosetRep_mul _ (chiL_mul ℓ r) _ _

theorem sigmaL_unitary (ℓ r : ℕ) (p : Pre Dyadic) :
    sigmaL ℓ r p ∈ Matrix.unitaryGroup (IdxL ℓ r) ℂ :=
  cosetRep_mem_unitaryGroup _ (fun k x _ ↦ chiL_normSq ℓ r k x) _

theorem card_idxL (ℓ r : ℕ) :
    Fintype.card (IdxL ℓ r) =
      Fintype.card (Pre (ZMod (nn ℓ)) ⧸ lineSubgroup (ZMod (nn ℓ))) * r := by
  show Fintype.card ((Pre (ZMod (nn ℓ)) ⧸ lineSubgroup (ZMod (nn ℓ))) × Fin r) = _
  rw [Fintype.card_prod, Fintype.card_fin]

theorem card_quot_pos (ℓ : ℕ) :
    0 < Fintype.card (Pre (ZMod (nn ℓ)) ⧸ lineSubgroup (ZMod (nn ℓ))) :=
  Fintype.card_pos

/-- Elements whose quotient leaves the line are at distance exactly `2`. -/
theorem hs_far (ℓ r : ℕ) (hr : 0 < r) {p q : Pre Dyadic}
    (h : preMap (red ℓ) (p⁻¹ * q) ∉ lineSubgroup (ZMod (nn ℓ))) :
    hsD (sigmaL ℓ r p) (sigmaL ℓ r q) = 2 := by
  have hc : (0 : ℝ) < (Fintype.card (IdxL ℓ r) : ℝ) := by
    rw [card_idxL]
    exact_mod_cast Nat.mul_pos (card_quot_pos ℓ) hr
  have h' : (preMap (red ℓ) p)⁻¹ * preMap (red ℓ) q ∉ lineSubgroup (ZMod (nn ℓ)) := by
    rw [← map_inv, ← map_mul]
    exact h
  have key := cosetRep_dist_far (lineSubgroup (ZMod (nn ℓ))) (χ := chiL ℓ r)
    (fun k x _ ↦ chiL_normSq ℓ r k x) h'
  show (∑ i, ∑ j, Complex.normSq (sigmaL ℓ r p i j - sigmaL ℓ r q i j)) /
    (Fintype.card (IdxL ℓ r) : ℝ) = 2
  rw [div_eq_iff hc.ne']
  exact key

/-- An element and its product with a point of the line. -/
theorem hs_line (ℓ r : ℕ) (hr : 0 < r) (p : Pre Dyadic) (c : Dyadic) :
    hsD (sigmaL ℓ r p) (sigmaL ℓ r (p * line c)) =
      (∑ k : Fin r, Complex.normSq (1 - ZMod.stdAddChar ((k : ℕ) • red ℓ c))) / r := by
  have hq : (Fintype.card (Pre (ZMod (nn ℓ)) ⧸ lineSubgroup (ZMod (nn ℓ))) : ℝ) ≠ 0 := by
    exact_mod_cast (card_quot_pos ℓ).ne'
  have key := cosetRep_dist_central (lineSubgroup (ZMod (nn ℓ))) lineSubgroup_le_center
    (chiL_mul ℓ r) (fun k x _ ↦ chiL_normSq ℓ r k x) (preMap (red ℓ) p)
    (line_mem (red ℓ c))
  have hs : sigmaL ℓ r (p * line c) = cosetRep (lineSubgroup (ZMod (nn ℓ))) (chiL ℓ r)
      (preMap (red ℓ) p * line (red ℓ c)) := by
    unfold sigmaL
    rw [map_mul, preMap_line]
  have hchi : ∀ k : Fin r,
      chiL ℓ r k (line (red ℓ c)) = ZMod.stdAddChar ((k : ℕ) • red ℓ c) := by
    intro k
    unfold chiL
    rw [tau_line]
  simp only [hchi] at key
  show (∑ i, ∑ j, Complex.normSq (sigmaL ℓ r p i j - sigmaL ℓ r (p * line c) i j)) /
    (Fintype.card (IdxL ℓ r) : ℝ) = _
  rw [hs]
  have key' : (∑ i, ∑ j, Complex.normSq (sigmaL ℓ r p i j -
      cosetRep (lineSubgroup (ZMod (nn ℓ))) (chiL ℓ r)
        (preMap (red ℓ) p * line (red ℓ c)) i j)) =
      (Fintype.card (Pre (ZMod (nn ℓ)) ⧸ lineSubgroup (ZMod (nn ℓ))) : ℝ) *
        ∑ k : Fin r, Complex.normSq (1 - ZMod.stdAddChar ((k : ℕ) • red ℓ c)) := key
  rw [key', card_idxL]
  push_cast
  rw [mul_div_mul_left _ _ hq]

theorem zElt_zpow (k : ℤ) : zElt ^ k = line (k : Dyadic) := by
  unfold zElt line
  rw [zc_zpow]
  congr 1
  funext i
  simp [zsmul_eq_mul]

/-- Multiplicativity up to a power of `z`, for all large levels. -/
theorem eventually_mult (r : ℕ) (hr : 0 < r) {p₁ p₂ p₃ : Pre Dyadic} (m : ℤ)
    (h : p₁ * p₂ = p₃ * line (m : Dyadic)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀, ∀ ℓ ≥ ℓ₀, hsD (sigmaL ℓ r p₃)
      (sigmaL ℓ r p₁ * sigmaL ℓ r p₂) ≤ ε := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * π * r * |(m : ℝ)| := ⟨_, rfl⟩
  refine ⟨⌈X ^ 2 / ε⌉₊ + 1, fun ℓ hℓ ↦ ?_⟩
  rw [← sigmaL_mul, h, hs_line ℓ r hr p₃ (m : Dyadic), map_intCast]
  refine le_trans (avg_normSq_le r hr m) ?_
  rw [← hX]
  have hnpos : (0 : ℝ) < (nn ℓ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (nn ℓ))
  have hn1 : (1 : ℝ) ≤ (nn ℓ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (nn ℓ))
  have hn : X ^ 2 / ε ≤ (nn ℓ : ℝ) := by
    have h1 : X ^ 2 / ε ≤ (⌈X ^ 2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈X ^ 2 / ε⌉₊ : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le hℓ
    have h3 : (ℓ : ℝ) ≤ (nn ℓ : ℝ) := by exact_mod_cast (lt_nn ℓ).le
    linarith
  have h4 : X ^ 2 ≤ ε * (nn ℓ : ℝ) := by
    rw [div_le_iff₀ hε] at hn
    linarith
  have h5 : ε * (nn ℓ : ℝ) ≤ ε * (nn ℓ : ℝ) ^ 2 := by
    have h6 : (nn ℓ : ℝ) ≤ (nn ℓ : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left h6 hε.le
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

/-- Separation of two lifts of different elements, for all large levels. -/
theorem eventually_sep (B : ℕ) {p q : Pre Dyadic} (hx : p⁻¹ * q ∉ Subgroup.zpowers zElt)
    (hB : ∃ A : ℤ, tau (p⁻¹ * q) = (A : Dyadic) * Dyadic.half ^ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀, ∀ ℓ ≥ ℓ₀, 2 - ε ≤ hsD (sigmaL ℓ (2 ^ B) p)
      (sigmaL ℓ (2 ^ B) q) := by
  have hr : 0 < 2 ^ B := by positivity
  by_cases hL : p⁻¹ * q ∈ lineSubgroup Dyadic
  · obtain ⟨A, hA⟩ := hB
    have hxl : line (tau (p⁻¹ * q)) = p⁻¹ * q := mem_lineSubgroup_iff.mp hL
    have hq : q = p * line ((A : Dyadic) * Dyadic.half ^ B) := by
      rw [← hA, hxl]
      group
    have hint : ∀ k : ℤ, tau (p⁻¹ * q) ≠ (k : Dyadic) := by
      intro k hk
      apply hx
      rw [← hxl, hk, ← zElt_zpow]
      exact Subgroup.zpow_mem_zpowers zElt k
    have hdiv := not_dvd_of_not_int hint hA
    refine ⟨B + ⌈4 * π * |(A : ℝ)| / ε⌉₊, fun ℓ hℓ ↦ ?_⟩
    have hBℓ : B ≤ ℓ + 1 := by omega
    rw [hq, hs_line ℓ (2 ^ B) hr p]
    refine le_trans ?_ (two_sub_le_avg ℓ B hBℓ A hdiv)
    have hnpos : (0 : ℝ) < (nn ℓ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (nn ℓ))
    have hn : 4 * π * |(A : ℝ)| / ε ≤ (nn ℓ : ℝ) := by
      have h1 : 4 * π * |(A : ℝ)| / ε ≤ (⌈4 * π * |(A : ℝ)| / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈4 * π * |(A : ℝ)| / ε⌉₊ : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_left _ _) hℓ
      have h3 : (ℓ : ℝ) ≤ (nn ℓ : ℝ) := by exact_mod_cast (lt_nn ℓ).le
      linarith
    have h4 : 4 * π * |(A : ℝ)| / (nn ℓ : ℝ) ≤ ε := by
      rw [div_le_iff₀ hnpos]
      rw [div_le_iff₀ hε] at hn
      linarith
    linarith
  · have hne : line (tau (p⁻¹ * q)) ≠ p⁻¹ * q := fun h ↦ hL (mem_lineSubgroup_iff.mpr h)
    obtain ⟨d, hd, hsep⟩ := exists_separator hne
    obtain ⟨ℓ₀, hℓ₀⟩ := red_ne_zero hd
    refine ⟨ℓ₀, fun ℓ hℓ ↦ ?_⟩
    rw [hs_far ℓ (2 ^ B) hr (preMap_not_mem_line (red ℓ) (hsep (red ℓ) (hℓ₀ ℓ hℓ)))]
    linarith

/-- A choice of exponent for a dyadic number. -/
noncomputable def dexp (c : Dyadic) : ℕ := (Dyadic.exists_rep c).choose_spec.choose

theorem dexp_spec (c : Dyadic) : ∃ A : ℤ, c = (A : Dyadic) * Dyadic.half ^ dexp c :=
  ⟨(Dyadic.exists_rep c).choose, (Dyadic.exists_rep c).choose_spec.choose_spec⟩

/-- Two lifts of a product differ by a power of `z`. -/
theorem section_mul (s : Wit → Pre Dyadic) (hs : ∀ g, toWit (s g) = g) (g h : Wit) :
    ∃ m : ℤ, s g * s h = s (g * h) * line (m : Dyadic) := by
  have hmem : (s (g * h))⁻¹ * (s g * s h) ∈ Subgroup.zpowers zElt := by
    rw [← toWit_eq_one_iff, map_mul, map_inv, map_mul, hs, hs, hs, inv_mul_cancel]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  refine ⟨m, ?_⟩
  rw [← zElt_zpow, hm, mul_inv_cancel_left]

/-- Lifts of different elements differ by an element outside `⟨z⟩`. -/
theorem section_ne (s : Wit → Pre Dyadic) (hs : ∀ g, toWit (s g) = g) {g h : Wit}
    (hne : g ≠ h) : (s g)⁻¹ * s h ∉ Subgroup.zpowers zElt := by
  rw [← toWit_eq_one_iff, map_mul, map_inv, hs, hs]
  intro h1
  exact hne (inv_mul_eq_one.mp h1)

/-- A common exponent for finitely many dyadic numbers. -/
theorem exists_common_exp' {ι : Type*} (I : Finset ι) (c : ι → Dyadic) :
    ∃ B : ℕ, ∀ i ∈ I, ∃ A : ℤ, c i = (A : Dyadic) * Dyadic.half ^ B := by
  classical
  refine ⟨I.sup (fun i ↦ dexp (c i)), fun i hi ↦ ?_⟩
  obtain ⟨A, hA⟩ := dexp_spec (c i)
  exact ⟨_, rep_raise hA (Finset.le_sup (f := fun i ↦ dexp (c i)) hi)⟩

/-- A common exponent for the finitely many coordinates that matter. -/
theorem exists_common_exp (F : Finset Wit) (s : Wit → Pre Dyadic) :
    ∃ B : ℕ, ∀ g ∈ F, ∀ h ∈ F,
      ∃ A : ℤ, tau ((s g)⁻¹ * s h) = (A : Dyadic) * Dyadic.half ^ B := by
  obtain ⟨B, hB⟩ := exists_common_exp' (F ×ˢ F)
    (fun gh : Wit × Wit ↦ tau ((s gh.1)⁻¹ * s gh.2))
  exact ⟨B, fun g hg h hh ↦ hB (g, h) (Finset.mem_product.mpr ⟨hg, hh⟩)⟩

/-- Finitely many properties that hold from some level on hold together at one
level. -/
theorem exists_level {ι : Type*} (I : Finset ι) (Q : ι → ℕ → Prop)
    (h : ∀ i ∈ I, ∃ ℓ₀, ∀ ℓ ≥ ℓ₀, Q i ℓ) : ∃ ℓ, ∀ i ∈ I, Q i ℓ := by
  classical
  choose! ℓ₀ hℓ₀ using h
  exact ⟨I.sup ℓ₀, fun i hi ↦ hℓ₀ i hi _ (Finset.le_sup (f := ℓ₀) hi)⟩

/-- At a suitable level, the approximate representation is as good as wanted on a
finite set. -/
theorem exists_good_level (F : Finset Wit) (s : Wit → Pre Dyadic)
    (hs : ∀ g, toWit (s g) = g) (B : ℕ)
    (hB : ∀ g ∈ F, ∀ h ∈ F, ∃ A : ℤ, tau ((s g)⁻¹ * s h) = (A : Dyadic) * Dyadic.half ^ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ, ∀ gh ∈ F ×ˢ F,
      hsD (sigmaL ℓ (2 ^ B) (s (gh.1 * gh.2)))
        (sigmaL ℓ (2 ^ B) (s gh.1) * sigmaL ℓ (2 ^ B) (s gh.2)) ≤ ε ∧
      (gh.1 ≠ gh.2 → 2 - ε ≤ hsD (sigmaL ℓ (2 ^ B) (s gh.1))
        (sigmaL ℓ (2 ^ B) (s gh.2))) := by
  have hr : 0 < 2 ^ B := by positivity
  apply exists_level
  intro gh hgh
  obtain ⟨hg, hh⟩ := Finset.mem_product.mp hgh
  obtain ⟨m, hm⟩ := section_mul s hs gh.1 gh.2
  obtain ⟨ℓ₁, hℓ₁⟩ := eventually_mult (2 ^ B) hr m hm hε
  by_cases hne : gh.1 = gh.2
  · exact ⟨ℓ₁, fun ℓ hℓ ↦ ⟨hℓ₁ ℓ hℓ, fun h ↦ absurd hne h⟩⟩
  · obtain ⟨ℓ₂, hℓ₂⟩ := eventually_sep B (section_ne s hs hne) (hB gh.1 hg gh.2 hh) hε
    exact ⟨ℓ₁ + ℓ₂, fun ℓ hℓ ↦ ⟨hℓ₁ ℓ (le_trans (Nat.le_add_right _ _) hℓ),
      fun _ ↦ hℓ₂ ℓ (le_trans (Nat.le_add_left _ _) hℓ)⟩⟩

/-- **The witness is hyperlinear**, in the finite-set normalized
Hilbert–Schmidt formulation with the carrier unpacked. -/
theorem wit_hyperlinear_models (F : Finset Wit) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (σ : Wit → Matrix Y Y ℂ),
      0 < Fintype.card Y ∧
      (∀ g : Wit, σ g ∈ Matrix.unitaryGroup Y ℂ) ∧
      (∀ g ∈ F, ∀ h ∈ F, hsD (σ (g * h)) (σ g * σ h) ≤ ε) ∧
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h → 2 - ε ≤ hsD (σ g) (σ h)) := by
  have hsec : ∀ g : Wit, ∃ p : Pre Dyadic, toWit p = g := toWit_surjective
  choose s hs using hsec
  obtain ⟨B, hB⟩ := exists_common_exp F s
  obtain ⟨ℓ, hℓ⟩ := exists_good_level F s hs B hB hε
  refine ⟨IdxL ℓ (2 ^ B), inferInstance, inferInstance, fun g ↦ sigmaL ℓ (2 ^ B) (s g), ?_,
    fun g ↦ sigmaL_unitary ℓ (2 ^ B) (s g), ?_, ?_⟩
  · rw [card_idxL]
    exact Nat.mul_pos (card_quot_pos ℓ) (by positivity)
  · intro g hg h hh
    exact (hℓ (g, h) (Finset.mem_product.mpr ⟨hg, hh⟩)).1
  · intro g hg h hh hne
    exact (hℓ (g, h) (Finset.mem_product.mpr ⟨hg, hh⟩)).2 hne

end HNS
