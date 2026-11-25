module

public import HNS.Monomial
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.Group

/-!
# The monomial representation on the cosets of a central subgroup

Let `Z` be a central subgroup of finite index in a group `H`, and `χ k`
(`k : Fin r`) functions on `H` that are multiplicative and of modulus one on
`Z`.  With a representative `rep y` chosen in every coset, `h * rep y` equals
`rep (h y) * zeta h y` with `zeta h y ∈ Z`, and

  `cosetRep χ h = Mon ((y, k) ↦ (h y, k)) ((y, k) ↦ χ k (zeta h y))`

is the direct sum over `k` of the representations induced from `χ k`.

* `cosetRep_mul`, `cosetRep_mem_unitaryGroup`: a unitary representation;
* `cosetRep_dist_far`: two elements in different cosets are at squared
  Hilbert–Schmidt distance `2` per index;
* `cosetRep_dist_central`: `h` and `h * c` with `c ∈ Z` are at distance
  `Σ_k |1 - χ k c|²` per coset.
-/

@[expose] public section

namespace HNS

open Finset

variable {H : Type*} [Group H] (Z : Subgroup H) [Z.Normal]

/-- The chosen representative of a coset. -/
noncomputable def rep (y : H ⧸ Z) : H := Quotient.out y

theorem mk_rep (y : H ⧸ Z) : (QuotientGroup.mk (rep Z y) : H ⧸ Z) = y :=
  QuotientGroup.out_eq' y

/-- The cocycle: `h * rep y = rep (h y) * zeta h y`. -/
noncomputable def zeta (h : H) (y : H ⧸ Z) : H :=
  (rep Z ((h : H ⧸ Z) * y))⁻¹ * h * rep Z y

theorem zeta_mem (h : H) (y : H ⧸ Z) : zeta Z h y ∈ Z := by
  rw [← QuotientGroup.eq_one_iff]
  unfold zeta
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_rep, mk_rep]
  group

theorem zeta_mul (h h' : H) (y : H ⧸ Z) :
    zeta Z (h * h') y = zeta Z h ((h' : H ⧸ Z) * y) * zeta Z h' y := by
  unfold zeta
  rw [QuotientGroup.mk_mul, mul_assoc (h : H ⧸ Z)]
  group

theorem zeta_mul_central (h : H) {c : H} (hc : c ∈ Subgroup.center H) (hcZ : c ∈ Z)
    (y : H ⧸ Z) : zeta Z (h * c) y = zeta Z h y * c := by
  unfold zeta
  have hq : ((h * c : H) : H ⧸ Z) = (h : H ⧸ Z) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hcZ, mul_one]
  have hcomm := Subgroup.mem_center_iff.mp hc (rep Z y)
  rw [hq, mul_assoc _ (rep Z y) c, hcomm]
  group

variable [Fintype (H ⧸ Z)] [DecidableEq (H ⧸ Z)] {r : ℕ}

/-- The permutation of the index set given by a group element. -/
def cosetPerm (h : H) : Equiv.Perm ((H ⧸ Z) × Fin r) :=
  (Equiv.mulLeft (h : H ⧸ Z)).prodCongr (Equiv.refl (Fin r))

omit [Fintype (H ⧸ Z)] [DecidableEq (H ⧸ Z)] in
theorem cosetPerm_apply (h : H) (p : (H ⧸ Z) × Fin r) :
    cosetPerm Z h p = ((h : H ⧸ Z) * p.1, p.2) := rfl

omit [Fintype (H ⧸ Z)] [DecidableEq (H ⧸ Z)] in
theorem cosetPerm_mul (h h' : H) :
    (cosetPerm Z (h * h') : Equiv.Perm ((H ⧸ Z) × Fin r)) =
      cosetPerm Z h * cosetPerm Z h' := by
  apply Equiv.ext
  intro p
  rw [Equiv.Perm.mul_apply, cosetPerm_apply, cosetPerm_apply, cosetPerm_apply,
    QuotientGroup.mk_mul, mul_assoc]

/-- The weights of the monomial representation. -/
noncomputable def cosetWeight (χ : Fin r → H → ℂ) (h : H) (p : (H ⧸ Z) × Fin r) : ℂ :=
  χ p.2 (zeta Z h p.1)

/-- The monomial representation. -/
noncomputable def cosetRep (χ : Fin r → H → ℂ) (h : H) :
    Matrix ((H ⧸ Z) × Fin r) ((H ⧸ Z) × Fin r) ℂ :=
  Mon (cosetPerm Z h) (cosetWeight Z χ h)

variable {χ : Fin r → H → ℂ}

theorem cosetRep_mul (hχmul : ∀ k, ∀ x ∈ Z, ∀ x' ∈ Z, χ k (x * x') = χ k x * χ k x')
    (h h' : H) : cosetRep Z χ (h * h') = cosetRep Z χ h * cosetRep Z χ h' := by
  unfold cosetRep
  rw [Mon_mul, cosetPerm_mul]
  congr 1
  funext p
  show χ p.2 (zeta Z (h * h') p.1) =
    χ p.2 (zeta Z h (cosetPerm Z h' p).1) * χ (cosetPerm Z h' p).2 (zeta Z h' p.1)
  rw [zeta_mul, hχmul p.2 _ (zeta_mem Z _ _) _ (zeta_mem Z _ _)]
  rfl

theorem cosetRep_mem_unitaryGroup (hχ1 : ∀ k, ∀ x ∈ Z, Complex.normSq (χ k x) = 1) (h : H) :
    cosetRep Z χ h ∈ Matrix.unitaryGroup ((H ⧸ Z) × Fin r) ℂ :=
  Mon_mem_unitaryGroup _ _ (fun p ↦ hχ1 p.2 _ (zeta_mem Z h p.1))

/-- Elements in different cosets are at squared distance `2` per index. -/
theorem cosetRep_dist_far (hχ1 : ∀ k, ∀ x ∈ Z, Complex.normSq (χ k x) = 1) {p q : H}
    (hpq : p⁻¹ * q ∉ Z) :
    ∑ i', ∑ i, Complex.normSq (cosetRep Z χ p i' i - cosetRep Z χ q i' i) =
      2 * (Fintype.card ((H ⧸ Z) × Fin r) : ℝ) := by
  unfold cosetRep
  rw [sum_normSq_Mon_sub]
  have hne : ∀ i : (H ⧸ Z) × Fin r, cosetPerm Z p i ≠ cosetPerm Z q i := by
    intro i hEq
    apply hpq
    rw [← QuotientGroup.eq]
    have h1 := congrArg Prod.fst hEq
    rw [cosetPerm_apply, cosetPerm_apply] at h1
    exact mul_right_cancel h1
  have hterm : ∀ i ∈ (Finset.univ : Finset ((H ⧸ Z) × Fin r)),
      (if cosetPerm Z p i = cosetPerm Z q i then
        Complex.normSq (cosetWeight Z χ p i - cosetWeight Z χ q i)
      else Complex.normSq (cosetWeight Z χ p i) + Complex.normSq (cosetWeight Z χ q i)) =
        2 := by
    intro i _
    rw [ite_eq_right (hne i)]
    have h1 : Complex.normSq (cosetWeight Z χ p i) = 1 := hχ1 i.2 _ (zeta_mem Z p i.1)
    have h2 : Complex.normSq (cosetWeight Z χ q i) = 1 := hχ1 i.2 _ (zeta_mem Z q i.1)
    rw [h1, h2]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- An element and its product with a central element of `Z` are at squared
distance `Σ_k |1 - χ k c|²` per coset. -/
theorem cosetRep_dist_central (hZc : Z ≤ Subgroup.center H)
    (hχmul : ∀ k, ∀ x ∈ Z, ∀ x' ∈ Z, χ k (x * x') = χ k x * χ k x')
    (hχ1 : ∀ k, ∀ x ∈ Z, Complex.normSq (χ k x) = 1) (p : H) {c : H} (hc : c ∈ Z) :
    ∑ i', ∑ i, Complex.normSq (cosetRep Z χ p i' i - cosetRep Z χ (p * c) i' i) =
      (Fintype.card (H ⧸ Z) : ℝ) * ∑ k : Fin r, Complex.normSq (1 - χ k c) := by
  unfold cosetRep
  rw [sum_normSq_Mon_sub]
  have hperm : ∀ i : (H ⧸ Z) × Fin r, cosetPerm Z p i = cosetPerm Z (p * c) i := by
    intro i
    rw [cosetPerm_apply, cosetPerm_apply, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff c).mpr hc, mul_one]
  have hterm : ∀ i ∈ (Finset.univ : Finset ((H ⧸ Z) × Fin r)),
      (if cosetPerm Z p i = cosetPerm Z (p * c) i then
        Complex.normSq (cosetWeight Z χ p i - cosetWeight Z χ (p * c) i)
      else Complex.normSq (cosetWeight Z χ p i) +
        Complex.normSq (cosetWeight Z χ (p * c) i)) =
        Complex.normSq (1 - χ i.2 c) := by
    intro i _
    rw [ite_eq_left (hperm i)]
    have hw : cosetWeight Z χ (p * c) i = cosetWeight Z χ p i * χ i.2 c := by
      unfold cosetWeight
      rw [zeta_mul_central Z p (hZc hc) hc, hχmul i.2 _ (zeta_mem Z p i.1) _ hc]
    have h1 : Complex.normSq (cosetWeight Z χ p i) = 1 := hχ1 i.2 _ (zeta_mem Z p i.1)
    rw [hw, show cosetWeight Z χ p i - cosetWeight Z χ p i * χ i.2 c =
      cosetWeight Z χ p i * (1 - χ i.2 c) by ring, Complex.normSq_mul, h1, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end HNS
