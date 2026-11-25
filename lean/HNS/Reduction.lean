module

public import HNS.WitnessFacts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Reduction of `ℤ[1/2]` modulo `2^(ℓ+1) + 1`

* `red ℓ : ℤ[1/2] →+* ZMod (2^(ℓ+1) + 1)`;
* `red_ne_zero`: a non-zero element of `ℤ[1/2]` stays non-zero for all large `ℓ`;
* `red_rep`: `red ℓ (A / 2^B) = -(A · 2^(ℓ+1-B))` for `B ≤ ℓ + 1`;
* `not_dvd_of_not_int`, `rep_raise`: bookkeeping for the representation
  `c = A / 2^B` of an element that is not an integer.
-/

@[expose] public section

namespace HNS

/-- The moduli `2^(ℓ+1) + 1`. -/
def nn (ℓ : ℕ) : ℕ := 2 ^ (ℓ + 1) + 1

instance (ℓ : ℕ) : NeZero (nn ℓ) := ⟨Nat.succ_ne_zero _⟩

theorem lt_nn (ℓ : ℕ) : ℓ < nn ℓ := by
  have h := Nat.lt_two_pow_self (n := ℓ + 1)
  unfold nn
  omega

theorem two_pow_eq_neg_one (ℓ : ℕ) : (2 : ZMod (nn ℓ)) ^ (ℓ + 1) = -1 := by
  have h : ((2 ^ (ℓ + 1) + 1 : ℕ) : ZMod (nn ℓ)) = 0 := ZMod.natCast_self (nn ℓ)
  push_cast at h
  linear_combination h

theorem two_mul_neg_pow (ℓ : ℕ) : (2 : ZMod (nn ℓ)) * (-(2 ^ ℓ)) = 1 := by
  have h := two_pow_eq_neg_one ℓ
  rw [pow_succ] at h
  linear_combination -h

/-- Reduction of `ℤ[1/2]` modulo `2^(ℓ+1) + 1`. -/
noncomputable def red (ℓ : ℕ) : Dyadic →+* ZMod (nn ℓ) :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom (ZMod (nn ℓ))) (by
    simpa using IsUnit.of_mul_eq_one _ (two_mul_neg_pow ℓ))

theorem two_mul_red_half (ℓ : ℕ) : (2 : ZMod (nn ℓ)) * red ℓ Dyadic.half = 1 := by
  have h := congrArg (red ℓ) Dyadic.two_mul_half
  rw [map_mul, map_ofNat, map_one] at h
  exact h

/-- `2^B` times the image of `1/2^B` is `1`. -/
theorem two_pow_mul_red_half_pow (ℓ B : ℕ) :
    (2 : ZMod (nn ℓ)) ^ B * red ℓ (Dyadic.half ^ B) = 1 := by
  rw [map_pow, ← mul_pow, two_mul_red_half, one_pow]

theorem red_half_pow (ℓ B : ℕ) (hB : B ≤ ℓ + 1) :
    red ℓ (Dyadic.half ^ B) = -(2 : ZMod (nn ℓ)) ^ (ℓ + 1 - B) := by
  have h1 := two_pow_mul_red_half_pow ℓ B
  have h2 : (2 : ZMod (nn ℓ)) ^ B * (-(2 : ZMod (nn ℓ)) ^ (ℓ + 1 - B)) = 1 := by
    have h3 : (2 : ZMod (nn ℓ)) ^ B * (2 : ZMod (nn ℓ)) ^ (ℓ + 1 - B) = -1 := by
      rw [← pow_add, Nat.add_sub_cancel' hB, two_pow_eq_neg_one]
    linear_combination -h3
  calc red ℓ (Dyadic.half ^ B)
      = red ℓ (Dyadic.half ^ B) *
          ((2 : ZMod (nn ℓ)) ^ B * (-(2 : ZMod (nn ℓ)) ^ (ℓ + 1 - B))) := by
        rw [h2, mul_one]
    _ = ((2 : ZMod (nn ℓ)) ^ B * red ℓ (Dyadic.half ^ B)) *
          (-(2 : ZMod (nn ℓ)) ^ (ℓ + 1 - B)) := by ring
    _ = -(2 : ZMod (nn ℓ)) ^ (ℓ + 1 - B) := by rw [h1, one_mul]

/-- The image of `A / 2^B`. -/
theorem red_rep (ℓ B : ℕ) (hB : B ≤ ℓ + 1) (A : ℤ) :
    red ℓ ((A : Dyadic) * Dyadic.half ^ B) =
      ((-(A * 2 ^ (ℓ + 1 - B)) : ℤ) : ZMod (nn ℓ)) := by
  rw [map_mul, map_intCast, red_half_pow ℓ B hB]
  push_cast
  ring

/-- A non-zero element of `ℤ[1/2]` stays non-zero modulo `2^(ℓ+1) + 1` for all
large `ℓ`. -/
theorem red_ne_zero {d : Dyadic} (hd : d ≠ 0) : ∃ ℓ₀, ∀ ℓ ≥ ℓ₀, red ℓ d ≠ 0 := by
  obtain ⟨a, m, rfl⟩ := Dyadic.exists_rep d
  have ha : a ≠ 0 := by
    rintro rfl
    apply hd
    simp
  refine ⟨a.natAbs, fun ℓ hℓ h ↦ ?_⟩
  have hu : IsUnit (red ℓ (Dyadic.half ^ m)) :=
    IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact two_pow_mul_red_half_pow ℓ m)
  rw [map_mul, map_intCast, hu.mul_left_eq_zero] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have h1 : nn ℓ ≤ a.natAbs := by
    have h2 : nn ℓ ∣ a.natAbs := by
      have h3 := Int.natAbs_dvd_natAbs.mpr h
      simpa using h3
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h2
  have h4 := lt_nn ℓ
  omega

/-- If `c = A / 2^B` is not an integer, then `2^B` does not divide `A`. -/
theorem not_dvd_of_not_int {c : Dyadic} (hc : ∀ k : ℤ, c ≠ (k : Dyadic)) {A : ℤ} {B : ℕ}
    (h : c = (A : Dyadic) * Dyadic.half ^ B) : ¬ ((2 : ℤ) ^ B ∣ A) := by
  rintro ⟨A', rfl⟩
  apply hc A'
  rw [h]
  push_cast
  have h1 : (2 : Dyadic) ^ B * Dyadic.half ^ B = 1 := by
    rw [← mul_pow, Dyadic.two_mul_half, one_pow]
  linear_combination (A' : Dyadic) * h1

/-- Raising the exponent of a representation `c = A / 2^B'`. -/
theorem rep_raise {c : Dyadic} {A : ℤ} {B' : ℕ} (h : c = (A : Dyadic) * Dyadic.half ^ B')
    {B : ℕ} (hB : B' ≤ B) :
    c = ((A * 2 ^ (B - B') : ℤ) : Dyadic) * Dyadic.half ^ B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hB
  rw [h, Nat.add_sub_cancel_left, pow_add]
  push_cast
  have h1 : (2 : Dyadic) ^ k * Dyadic.half ^ k = 1 := by
    rw [← mul_pow, Dyadic.two_mul_half, one_pow]
  linear_combination (-(A : Dyadic) * Dyadic.half ^ B') * h1

end HNS
