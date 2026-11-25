module

public import NonSoficSlice
public import Mathlib.InformationTheory.Hamming

/-!
# From the finite-set formulation of soficity to the soficity of the Kun development

`sofic_of_models`: a group that has, for every finite set `F` and every `ε > 0`,
a map to the permutations of a non-empty finite set that is multiplicative on `F`
up to normalized Hamming distance `ε` and separates distinct elements of `F` by
at least `1 - ε`, is sofic in the sense of the class `SoficGroups.Sofic` used by
the Kun decomposition.  The two notions differ in three ways: the carrier (any
finite type, or `Fin n`), the value at `1` (free, or the identity), and the
separation (between any two elements, or from the identity).

The hypothesis is the body of `IsSoficGroup` of the statement file, with the
carrier unpacked; `dY` has the body of its `hammingDist`.
-/

@[expose] public section

namespace HNS

section Dist

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The normalized Hamming distance of two permutations of a finite type. -/
noncomputable def dY (p q : Equiv.Perm Y) : ℝ :=
  (_root_.hammingDist (fun y ↦ p y) (fun y ↦ q y) : ℝ) / Fintype.card Y

theorem dY_self (p : Equiv.Perm Y) : dY p p = 0 := by
  unfold dY
  rw [hammingDist_self]
  simp

theorem dY_comm (p q : Equiv.Perm Y) : dY p q = dY q p := by
  unfold dY
  rw [hammingDist_comm]

theorem dY_triangle (p q r : Equiv.Perm Y) : dY p r ≤ dY p q + dY q r := by
  unfold dY
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hammingDist_triangle (fun y ↦ p y) (fun y ↦ q y) (fun y ↦ r y)

theorem dY_mul_left (c p q : Equiv.Perm Y) : dY (c * p) (c * q) = dY p q := by
  unfold dY
  have h := hammingDist_comp (fun (_ : Y) (y : Y) ↦ c y) (x := fun y ↦ p y) (y := fun y ↦ q y)
    (fun _ ↦ c.injective)
  have h2 : _root_.hammingDist (fun y ↦ (c * p) y) (fun y ↦ (c * q) y) =
      _root_.hammingDist (fun y ↦ p y) (fun y ↦ q y) := h
  rw [h2]

/-- Transport to `Fin n` keeps Hamming distances. -/
theorem hammingDist_permCongr {n : ℕ} (e : Y ≃ Fin n) (p q : Equiv.Perm Y) :
    _root_.hammingDist (fun i ↦ e.permCongr p i) (fun i ↦ e.permCongr q i) =
      _root_.hammingDist (fun y ↦ p y) (fun y ↦ q y) := by
  unfold _root_.hammingDist
  apply Finset.card_bij (fun i _ ↦ e.symm i)
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hEq
    apply hi'
    have hEq' : p (e.symm i) = q (e.symm i) := hEq
    show e (p (e.symm i)) = e (q (e.symm i))
    rw [hEq']
  · intro i _ i' _ h
    exact e.symm.injective h
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    refine ⟨e y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply y⟩
    intro hEq
    apply hy'
    have h2 : e (p (e.symm (e y))) = e (q (e.symm (e y))) := hEq
    rw [e.symm_apply_apply] at h2
    exact e.injective h2

theorem normalizedHamming_permCongr {n : ℕ} (e : Y ≃ Fin n) (hn : Fintype.card Y = n)
    (p q : Equiv.Perm Y) :
    SoficGroups.normalizedHamming (e.permCongr p) (e.permCongr q) = dY p q := by
  unfold SoficGroups.normalizedHamming dY
  rw [hammingDist_permCongr, Fintype.card_fin, hn]

theorem permCongr_one {n : ℕ} (e : Y ≃ Fin n) : e.permCongr (1 : Equiv.Perm Y) = 1 := by
  apply Equiv.ext
  intro i
  simp [Equiv.permCongr_apply]

theorem permCongr_mul {n : ℕ} (e : Y ≃ Fin n) (p q : Equiv.Perm Y) :
    e.permCongr (p * q) = e.permCongr p * e.permCongr q := by
  apply Equiv.ext
  intro i
  simp [Equiv.permCongr_apply]

end Dist

/-- **The finite-set formulation of soficity implies the soficity of the Kun
development.** -/
theorem sofic_of_models {G : Type} [Group G]
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (σ : G → Equiv.Perm Y),
        0 < Fintype.card Y ∧
        (∀ g ∈ F, ∀ k ∈ F, dY (σ (g * k)) (σ g * σ k) ≤ ε) ∧
        (∀ g ∈ F, ∀ k ∈ F, g ≠ k → 1 - ε ≤ dY (σ g) (σ k))) :
    SoficGroups.Sofic G := by
  classical
  refine ⟨fun F ε hε _ ↦ ?_⟩
  obtain ⟨Y, _, _, σ, hY, hmul', hsep'⟩ := h (insert 1 F) (ε / 4) (by positivity)
  have h1F : (1 : G) ∈ insert 1 F := Finset.mem_insert_self _ _
  have hF : ∀ g ∈ F, g ∈ insert 1 F := fun g hg ↦ Finset.mem_insert_of_mem hg
  -- the value at `1` is close to the identity
  have hone : dY (1 : Equiv.Perm Y) (σ 1) ≤ ε / 4 := by
    have h1 := hmul' 1 h1F 1 h1F
    rw [mul_one] at h1
    have h2 := dY_mul_left (σ 1) 1 (σ 1)
    rw [mul_one] at h2
    rw [← h2]
    exact h1
  -- the corrected map
  obtain ⟨τ, hτ⟩ : ∃ τ : G → Equiv.Perm Y, τ = fun g ↦ if g = 1 then 1 else σ g := ⟨_, rfl⟩
  have hτ1 : τ 1 = 1 := by
    rw [hτ]
    simp
  have hτne : ∀ g, g ≠ 1 → τ g = σ g := by
    intro g hg
    rw [hτ]
    simp [hg]
  have hm : ∀ g ∈ F, ∀ k ∈ F, dY (τ (g * k)) (τ g * τ k) < ε := by
    intro g hg k hk
    by_cases hg1 : g = 1
    · rw [hg1, one_mul, hτ1, one_mul, dY_self]
      exact hε
    by_cases hk1 : k = 1
    · rw [hk1, mul_one, hτ1, mul_one, dY_self]
      exact hε
    rw [hτne g hg1, hτne k hk1]
    have h2 := hmul' g (hF g hg) k (hF k hk)
    by_cases hgk : g * k = 1
    · rw [hgk, hτ1]
      rw [hgk] at h2
      have h3 := dY_triangle (1 : Equiv.Perm Y) (σ 1) (σ g * σ k)
      linarith
    · rw [hτne (g * k) hgk]
      linarith
  have hs : ∀ g ∈ F, g ≠ 1 → 1 - ε < dY (τ g) 1 := by
    intro g hg hg1
    rw [hτne g hg1]
    have h2 := hsep' g (hF g hg) 1 h1F hg1
    have h3 := dY_triangle (σ g) 1 (σ 1)
    linarith
  -- the model on `Fin (card Y)`
  refine ⟨{ size := Fintype.card Y
            size_pos := hY
            action := fun g ↦ (Fintype.equivFin Y).permCongr (τ g)
            map_one := by rw [hτ1, permCongr_one] }, ?_, ?_⟩
  · intro g hg k hk
    show SoficGroups.normalizedHamming ((Fintype.equivFin Y).permCongr (τ (g * k)))
      ((Fintype.equivFin Y).permCongr (τ g) * (Fintype.equivFin Y).permCongr (τ k)) < ε
    rw [← permCongr_mul, normalizedHamming_permCongr _ rfl]
    exact hm g hg k hk
  · intro g hg hg1
    show 1 - ε < SoficGroups.normalizedHamming ((Fintype.equivFin Y).permCongr (τ g)) 1
    rw [← permCongr_one (Fintype.equivFin Y), normalizedHamming_permCongr _ rfl]
    exact hs g hg hg1

end HNS
