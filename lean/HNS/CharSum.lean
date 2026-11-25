module

public import HNS.Reduction
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Character sums

`ee x = exp (2πi x)`.  The standard character of `ZMod N` at an integer `j` is
`ee (j / N)`.

* `avg_normSq_le`: the characters `k ↦ ee (k m / N)`, `k < r`, are within
  `2π r |m| / N` of `1`;
* `norm_sum_ee_le`: for `A` not divisible by `2^B`, the sum over `k < 2^B` of
  `ee (-k A / 2^B + k A / (2^B N))` has norm at most `2^B · 2π |A| / N`: the first
  phase runs over a full period of a non-trivial root of unity, the second is
  close to `1`;
* `two_sub_le_avg`: consequently the average over `k < 2^B` of
  `|1 - χ(k · red ℓ c)|²` is at least `2 - 4π |A| / N` for `c = A / 2^B`.
-/

@[expose] public section

namespace HNS

open Finset

open scoped Real

/-- `x ↦ exp (2πi x)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ee_nat_mul (k : ℕ) (x : ℝ) : ee (k * x) = ee x ^ k := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  have h : (2 * π * Complex.I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem normSq_ee (x : ℝ) : Complex.normSq (ee x) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_ee, one_pow]

theorem norm_ee_sub_one_le (x : ℝ) : ‖ee x - 1‖ ≤ 2 * π * |x| := by
  unfold ee
  have h : (2 * π * Complex.I * x : ℂ) = Complex.I * ((2 * π * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem ee_intCast (n : ℤ) : ee (n : ℝ) = 1 := by
  unfold ee
  have h : (2 * π * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem ee_eq_one {x : ℝ} (h : ee x = 1) : ∃ n : ℤ, x = n := by
  unfold ee at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h3 : ((x : ℝ) : ℂ) = (n : ℂ) := by
    have h4 : (2 * π * Complex.I : ℂ) * (x : ℂ) = (2 * π * Complex.I) * (n : ℂ) := by
      rw [hn]
      ring
    exact mul_left_cancel₀ h2 h4
  exact_mod_cast h3

/-- For a number of modulus one, `|1 - w|² = 2 - 2 Re w`. -/
theorem normSq_one_sub {w : ℂ} (hw : Complex.normSq w = 1) :
    Complex.normSq (1 - w) = 2 - 2 * w.re := by
  rw [Complex.normSq_sub, Complex.normSq_one, hw, one_mul, Complex.conj_re]
  ring

theorem normSq_one_sub_ee_le (x : ℝ) : Complex.normSq (1 - ee x) ≤ (2 * π * |x|) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, norm_sub_rev]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_ee_sub_one_le x) 2

section ZMod

variable {N : ℕ} [NeZero N]

theorem stdAddChar_eq_ee (j : ℤ) : ZMod.stdAddChar ((j : ℤ) : ZMod N) = ee ((j : ℝ) / N) := by
  rw [ZMod.stdAddChar_coe]
  unfold ee
  congr 1
  push_cast
  ring

theorem normSq_stdAddChar (t : ZMod N) : Complex.normSq (ZMod.stdAddChar t) = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.normSq_coe _

theorem stdAddChar_nsmul_intCast (k : ℕ) (j : ℤ) :
    ZMod.stdAddChar (k • ((j : ℤ) : ZMod N)) = ee ((k : ℝ) * ((j : ℝ) / N)) := by
  have h : k • ((j : ℤ) : ZMod N) = (((k : ℤ) * j : ℤ) : ZMod N) := by
    rw [nsmul_eq_mul]
    push_cast
    rfl
  rw [h, stdAddChar_eq_ee]
  congr 1
  push_cast
  ring

/-- The characters `k ↦ χ(k m)`, `k < r`, are close to `1` on average. -/
theorem avg_normSq_le (r : ℕ) (hr : 0 < r) (m : ℤ) :
    (∑ k : Fin r, Complex.normSq (1 - ZMod.stdAddChar ((k : ℕ) • ((m : ℤ) : ZMod N)))) / r ≤
      (2 * π * r * |(m : ℝ)| / N) ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hterm : ∀ k : Fin r,
      Complex.normSq (1 - ZMod.stdAddChar ((k : ℕ) • ((m : ℤ) : ZMod N))) ≤
        (2 * π * r * |(m : ℝ)| / N) ^ 2 := by
    intro k
    rw [stdAddChar_nsmul_intCast]
    refine le_trans (normSq_one_sub_ee_le _) ?_
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
    have hk : (k : ℝ) ≤ r := by exact_mod_cast k.2.le
    have h1 : (k : ℝ) * (|(m : ℝ)| / N) ≤ r * (|(m : ℝ)| / N) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have h2 : 2 * π * ((k : ℝ) * (|(m : ℝ)| / N)) ≤ 2 * π * (r * (|(m : ℝ)| / N)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc 2 * π * ((k : ℝ) * (|(m : ℝ)| / N)) ≤ 2 * π * (r * (|(m : ℝ)| / N)) := h2
      _ = 2 * π * r * |(m : ℝ)| / N := by ring
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  calc (∑ k : Fin r, Complex.normSq (1 - ZMod.stdAddChar ((k : ℕ) • ((m : ℤ) : ZMod N)))) / r
      ≤ (∑ _k : Fin r, (2 * π * r * |(m : ℝ)| / N) ^ 2) / r :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun k _ ↦ hterm k)) (Nat.cast_nonneg _)
    _ = (2 * π * r * |(m : ℝ)| / N) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hr']

end ZMod

/-- A full period of a non-trivial `2^B`-th root of unity, perturbed by a phase
close to `1`, sums to something small. -/
theorem norm_sum_ee_le (B : ℕ) (A : ℤ) (hA : ¬ ((2 : ℤ) ^ B ∣ A)) {N : ℝ} (hN : 0 < N) :
    ‖∑ k : Fin (2 ^ B), ee ((k : ℕ) * (-(A : ℝ) / 2 ^ B) + (k : ℕ) * ((A : ℝ) / (2 ^ B * N)))‖ ≤
      2 ^ B * (2 * π * |(A : ℝ)| / N) := by
  have hP : (0 : ℝ) < 2 ^ B := by positivity
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, ξ = ee (-(A : ℝ) / 2 ^ B) := ⟨_, rfl⟩
  -- the root of unity is not trivial
  have hξ1 : ξ ≠ 1 := by
    intro h1
    rw [hξ] at h1
    obtain ⟨n, hn⟩ := ee_eq_one h1
    apply hA
    refine ⟨-n, ?_⟩
    have h2 : (A : ℝ) = (2 : ℝ) ^ B * (-(n : ℝ)) := by
      field_simp at hn
      linarith
    exact_mod_cast h2
  have hξP : ξ ^ (2 ^ B) = 1 := by
    rw [hξ, ← ee_nat_mul]
    have h2 : (((2 ^ B : ℕ) : ℝ)) * (-(A : ℝ) / 2 ^ B) = ((-A : ℤ) : ℝ) := by
      push_cast
      field_simp
    rw [h2, ee_intCast]
  have hsum : ∑ k : Fin (2 ^ B), ξ ^ (k : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ξ ^ k) (2 ^ B), geom_sum_eq hξ1, hξP, sub_self,
      zero_div]
  have hsplit : ∀ k : Fin (2 ^ B),
      ee ((k : ℕ) * (-(A : ℝ) / 2 ^ B) + (k : ℕ) * ((A : ℝ) / (2 ^ B * N))) =
        ξ ^ (k : ℕ) * (ee ((k : ℕ) * ((A : ℝ) / (2 ^ B * N))) - 1) + ξ ^ (k : ℕ) := by
    intro k
    rw [ee_add, ee_nat_mul, ← hξ]
    ring
  rw [Finset.sum_congr rfl (fun k _ ↦ hsplit k), Finset.sum_add_distrib, hsum, add_zero]
  have hterm : ∀ k : Fin (2 ^ B),
      ‖ξ ^ (k : ℕ) * (ee ((k : ℕ) * ((A : ℝ) / (2 ^ B * N))) - 1)‖ ≤
        2 * π * |(A : ℝ)| / N := by
    intro k
    rw [norm_mul, norm_pow, hξ, norm_ee, one_pow, one_mul]
    refine le_trans (norm_ee_sub_one_le _) ?_
    rw [abs_mul, abs_div, Nat.abs_cast, abs_mul, abs_of_pos hP, abs_of_pos hN]
    have hk : ((k : ℕ) : ℝ) ≤ 2 ^ B := by exact_mod_cast k.2.le
    have h1 : ((k : ℕ) : ℝ) * (|(A : ℝ)| / (2 ^ B * N)) ≤ 2 ^ B * (|(A : ℝ)| / (2 ^ B * N)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have h2 : (2 : ℝ) ^ B * (|(A : ℝ)| / (2 ^ B * N)) = |(A : ℝ)| / N := by
      field_simp
    calc 2 * π * (((k : ℕ) : ℝ) * (|(A : ℝ)| / (2 ^ B * N)))
        ≤ 2 * π * (2 ^ B * (|(A : ℝ)| / (2 ^ B * N))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * π * |(A : ℝ)| / N := by rw [h2]; ring
  calc ‖∑ k : Fin (2 ^ B), ξ ^ (k : ℕ) * (ee ((k : ℕ) * ((A : ℝ) / (2 ^ B * N))) - 1)‖
      ≤ ∑ k : Fin (2 ^ B), ‖ξ ^ (k : ℕ) * (ee ((k : ℕ) * ((A : ℝ) / (2 ^ B * N))) - 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin (2 ^ B), 2 * π * |(A : ℝ)| / N := Finset.sum_le_sum (fun k _ ↦ hterm k)
    _ = 2 ^ B * (2 * π * |(A : ℝ)| / N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Separation on the line.**  For `c = A / 2^B` with `2^B ∤ A`, the average over
`k < 2^B` of `|1 - χ(k · red ℓ c)|²` is at least `2 - 4π |A| / (2^(ℓ+1) + 1)`. -/
theorem two_sub_le_avg (ℓ B : ℕ) (hB : B ≤ ℓ + 1) (A : ℤ) (hA : ¬ ((2 : ℤ) ^ B ∣ A)) :
    2 - 4 * π * |(A : ℝ)| / nn ℓ ≤
      (∑ k : Fin (2 ^ B), Complex.normSq (1 - ZMod.stdAddChar ((k : ℕ) •
        red ℓ ((A : Dyadic) * Dyadic.half ^ B)))) / (2 ^ B : ℕ) := by
  have hN : (0 : ℝ) < (nn ℓ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (nn ℓ))
  have hP : (0 : ℝ) < ((2 ^ B : ℕ) : ℝ) := by positivity
  -- the phases
  have hphase : ∀ k : Fin (2 ^ B),
      ZMod.stdAddChar ((k : ℕ) • red ℓ ((A : Dyadic) * Dyadic.half ^ B)) =
        ee ((k : ℕ) * (-(A : ℝ) / 2 ^ B) + (k : ℕ) * ((A : ℝ) / (2 ^ B * (nn ℓ : ℝ)))) := by
    intro k
    rw [red_rep ℓ B hB, stdAddChar_nsmul_intCast]
    congr 1
    have hq : ((2 : ℝ) ^ (ℓ + 1 - B)) * 2 ^ B = (nn ℓ : ℝ) - 1 := by
      rw [← pow_add, Nat.sub_add_cancel hB]
      unfold nn
      push_cast
      ring
    push_cast
    field_simp
    linear_combination (-((k : ℕ) : ℝ) * (A : ℝ)) * hq
  have hsum := norm_sum_ee_le B A hA hN
  -- real parts
  have hre : (∑ k : Fin (2 ^ B), Complex.normSq (1 - ZMod.stdAddChar ((k : ℕ) •
      red ℓ ((A : Dyadic) * Dyadic.half ^ B)))) =
      2 * ((2 ^ B : ℕ) : ℝ) - 2 * (∑ k : Fin (2 ^ B),
        ee ((k : ℕ) * (-(A : ℝ) / 2 ^ B) + (k : ℕ) * ((A : ℝ) / (2 ^ B * (nn ℓ : ℝ))))).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin (2 ^ B))),
        Complex.normSq (1 - ZMod.stdAddChar ((k : ℕ) •
          red ℓ ((A : Dyadic) * Dyadic.half ^ B))) =
        2 - 2 * (ee ((k : ℕ) * (-(A : ℝ) / 2 ^ B) +
          (k : ℕ) * ((A : ℝ) / (2 ^ B * (nn ℓ : ℝ))))).re := by
      intro k _
      rw [hphase k, normSq_one_sub (normSq_ee _)]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hre, le_div_iff₀ hP]
  have habs := Complex.abs_re_le_norm (∑ k : Fin (2 ^ B),
    ee ((k : ℕ) * (-(A : ℝ) / 2 ^ B) + (k : ℕ) * ((A : ℝ) / (2 ^ B * (nn ℓ : ℝ)))))
  have hle := (abs_le.mp (le_trans habs hsum)).2
  have hcast : ((2 ^ B : ℕ) : ℝ) = 2 ^ B := by push_cast; rfl
  rw [hcast] at *
  have h3 : (2 - 4 * π * |(A : ℝ)| / (nn ℓ : ℝ)) * 2 ^ B =
      2 * 2 ^ B - 2 * (2 ^ B * (2 * π * |(A : ℝ)| / (nn ℓ : ℝ))) := by ring
  rw [h3]
  linarith

end HNS
