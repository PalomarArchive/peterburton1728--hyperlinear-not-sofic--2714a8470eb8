module

public import HNS.Quotient
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# The witness is countable and `Gamma` is infinite
-/

@[expose] public section

namespace HNS

open HAlg

namespace Dyadic

/-- Every element of `ℤ[1/2]` is `a / 2ⁿ`. -/
theorem exists_rep (z : Dyadic) : ∃ (a : ℤ) (n : ℕ), z = (a : Dyadic) * half ^ n := by
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj (2 : ℤ) z
  have h2 : (algebraMap ℤ Dyadic 2) ^ n * half ^ n = 1 := by
    rw [← mul_pow]
    simp [two_mul_half]
  refine ⟨a, n, ?_⟩
  calc z = z * ((algebraMap ℤ Dyadic 2) ^ n * half ^ n) := by rw [h2, mul_one]
    _ = (z * (algebraMap ℤ Dyadic 2) ^ n) * half ^ n := by ring
    _ = (a : Dyadic) * half ^ n := by rw [hz, eq_intCast]

instance : Countable Dyadic := by
  have hs : Function.Surjective (fun p : ℤ × ℕ ↦ (p.1 : Dyadic) * half ^ p.2) := by
    intro z
    obtain ⟨a, n, h⟩ := exists_rep z
    exact ⟨(a, n), h.symm⟩
  exact hs.countable

/-- The embedding `ℤ[1/2] → ℚ`. -/
noncomputable def toRat : Dyadic →+* ℚ :=
  IsLocalization.Away.lift (S := Dyadic) (2 : ℤ) (g := Int.castRingHom ℚ)
    (by simp [isUnit_iff_ne_zero])

theorem intCast_injective : Function.Injective (Int.cast : ℤ → Dyadic) := by
  intro k l h
  have h' := congrArg toRat h
  simp only [map_intCast] at h'
  exact_mod_cast h'

end Dyadic

instance {K : Type*} [Countable K] : Countable (HAlg K) := by
  have hinj : Function.Injective (fun x : HAlg K ↦ (x.s, x.u, x.v, x.c)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact HAlg.ext h.1 h.2.1 h.2.2.1 h.2.2.2
  exact hinj.countable

instance {A : Type*} [Countable A] : Countable (Matrix (Fin 3) (Fin 3) A) :=
  inferInstanceAs (Countable (Fin 3 → Fin 3 → A))

instance {A : Type*} [Ring A] [Countable A] : Countable (Matrix (Fin 3) (Fin 3) A)ˣ :=
  Units.val_injective.countable

instance {K : Type*} [CommRing K] [Countable K] : Countable (Pre K) := by
  have hinj : Function.Injective (fun p : Pre K ↦ (p.left, p.right)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact SemidirectProduct.ext h.1 h.2
  exact hinj.countable

/-- The witness is countable. -/
instance : Countable Wit :=
  toWit_surjective.countable

/-- Two central scalars agree in the witness exactly when they differ by an
integer multiple of `e₀`. -/
theorem toWit_zc_eq_iff (c d : Fin 3 → Dyadic) :
    toWit (zc c) = toWit (zc d) ↔ ∃ m : ℤ, d = c + m • e 0 := by
  change ((zc c : Pre Dyadic) : Wit) = ((zc d : Pre Dyadic) : Wit) ↔ _
  rw [QuotientGroup.eq, zc_inv, zc_mul, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [zElt, zc_zpow] at hm
    refine ⟨m, ?_⟩
    have := zc_injective hm
    rw [this]
    abel
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [zElt, zc_zpow]
    congr 1
    abel

/-- `Gamma` is infinite: the powers of `a` are distinct. -/
instance : Infinite ↥Gamma := by
  let f : ℤ → ↥Gamma := fun k ↦ ⟨toWit (zc (k • e 1)), toWit_zc_mem_Gamma _⟩
  refine Infinite.of_injective f ?_
  intro k l h
  have h1 : toWit (zc ((k : ℤ) • (e 1 : Fin 3 → Dyadic))) = toWit (zc (l • e 1)) :=
    congrArg Subtype.val h
  obtain ⟨m, hm⟩ := (toWit_zc_eq_iff _ _).mp h1
  have h2 := congrFun hm 1
  simp [e] at h2
  exact (Dyadic.intCast_injective h2).symm

end HNS
