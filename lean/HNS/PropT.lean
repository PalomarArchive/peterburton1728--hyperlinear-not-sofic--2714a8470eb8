module

public import HNS.Criterion
public import HNS.WitnessFacts
public import GroupApproximation.Pestov91.Kazhdan

/-!
# Property (T) for the subgroup `Gamma` of the witness

* `nonempty_kazhdanPair_of_real`: a Kazhdan pair for orthogonal representations
  (the form proved in the Ershov--Jaikin-Zapirain development) is a Kazhdan pair
  for unitary representations (the form used by the Kun decomposition).
* `gamma_kazhdanPair`: `Gamma`, the image of `EL₃(HAlg ℤ[1/2])` in the witness,
  has a Kazhdan pair.
* `gamma_fg`: `Gamma` is finitely generated.
-/

@[expose] public section

namespace HNS

open GroupApproximation

open scoped commutatorElement

/-- Real property (T) gives a Kazhdan pair for unitary representations. -/
theorem nonempty_kazhdanPair_of_real {G : Type} [Group G]
    (h : GroupApproximation.HasKazhdanPropertyT.{0, 0} G) :
    Nonempty (SoficGroups.KazhdanPair.{0, 0} G) := by
  obtain ⟨Q, ε, hε, hQ⟩ := h
  refine ⟨{ generators := Q, kazhdanConstant := ε, positive := hε, invariant := ?_ }⟩
  intro H _ _ _ π ξ hξ hnear
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let ρ : G →* (H ≃ₗᵢ[ℝ] H) :=
    { toFun := fun g ↦
        { toLinearEquiv := (π g).toLinearEquiv.restrictScalars ℝ
          norm_map' := (π g).norm_map }
      map_one' := by
        apply LinearIsometryEquiv.ext
        intro x
        show (π 1) x = x
        rw [map_one]
        rfl
      map_mul' := by
        intro g g'
        apply LinearIsometryEquiv.ext
        intro x
        show (π (g * g')) x = (π g) ((π g') x)
        rw [map_mul]
        rfl }
  obtain ⟨y, hy, hinv⟩ := hQ H ρ ξ hξ (fun q hq ↦ hnear q hq)
  exact ⟨y, hy, fun g ↦ hinv g⟩

/-- The two copies of the elementary group agree. -/
theorem elementaryGroup_eq_port :
    HNS.elementaryGroup (Fin 3) (HAlg Dyadic) =
      GroupApproximation.elementaryGroup (Fin 3) (HAlg Dyadic) := rfl

/-- The surjection of `EL₃(HAlg ℤ[1/2])` onto `Gamma`. -/
noncomputable def gammaHom' :
    ↥(GroupApproximation.elementaryGroup (Fin 3) (HAlg Dyadic)) →* ↥Gamma :=
  gammaHom.rangeRestrict

theorem gammaHom'_surjective : Function.Surjective gammaHom' :=
  gammaHom.rangeRestrict_surjective

/-- `Gamma` has property (T). -/
theorem gamma_hasT : GroupApproximation.HasKazhdanPropertyT.{0, 0} ↥Gamma :=
  GroupApproximation.Pestov91.hasKazhdanPropertyT_of_surjective
    HAlg.isFinitelyGeneratedRing_dyadic (le_refl 3) gammaHom' gammaHom'_surjective

theorem gamma_kazhdanPair : Nonempty (SoficGroups.KazhdanPair.{0, 0} ↥Gamma) :=
  nonempty_kazhdanPair_of_real gamma_hasT

section FG

variable {R : Type} [Ring R]

/-- The coefficients whose elementary matrices all lie in a subgroup containing
the `x_{ij}(1)` form a subring. -/
def elementaryCoefficientSubring (H : Subgroup (Matrix (Fin 3) (Fin 3) R)ˣ)
    (hunit : ∀ (i j : Fin 3) (h : i ≠ j), GroupApproximation.elementaryUnit i j h (1 : R) ∈ H) :
    Subring R where
  carrier := {a | ∀ (i j : Fin 3) (h : i ≠ j), GroupApproximation.elementaryUnit i j h a ∈ H}
  add_mem' := by
    intro a b ha hb i j hij
    rw [← GroupApproximation.elementaryUnit_mul]
    exact H.mul_mem (ha i j hij) (hb i j hij)
  mul_mem' := by
    intro a b ha hb i j hij
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num : 2 < 3)
    have hik : i ≠ k := hki.symm
    have hc : ⁅GroupApproximation.elementaryUnit i k hik a,
        GroupApproximation.elementaryUnit k j hkj b⁆ ∈ H := by
      rw [commutatorElement_def]
      exact H.mul_mem
        (H.mul_mem (H.mul_mem (ha i k hik) (hb k j hkj)) (H.inv_mem (ha i k hik)))
        (H.inv_mem (hb k j hkj))
    rw [GroupApproximation.elementaryUnit_commutator i k j hik hkj hij a b] at hc
    exact hc
  one_mem' := hunit
  zero_mem' := by
    intro i j hij
    simpa only [GroupApproximation.elementaryUnit_zero] using H.one_mem
  neg_mem' := by
    intro a ha i j hij
    have h1 := GroupApproximation.elementaryUnit_mul i j hij a (-a)
    rw [add_neg_cancel, GroupApproximation.elementaryUnit_zero] at h1
    rw [eq_inv_of_mul_eq_one_right h1]
    exact H.inv_mem (ha i j hij)

/-- `EL₃` of a finitely generated ring is finitely generated. -/
theorem elementaryGroup_fg (hR : GroupApproximation.IsFinitelyGeneratedRing R) :
    Group.FG ↥(GroupApproximation.elementaryGroup (Fin 3) R) := by
  classical
  obtain ⟨s, hs⟩ := hR
  have hEL : GroupApproximation.elementaryGroup (Fin 3) R =
      Subgroup.closure ((GroupApproximation.finiteElementaryGenerators 3 s :
        Finset (Matrix (Fin 3) (Fin 3) R)ˣ) : Set (Matrix (Fin 3) (Fin 3) R)ˣ) := by
    apply le_antisymm
    · have hunit : ∀ (i j : Fin 3) (h : i ≠ j),
          GroupApproximation.elementaryUnit i j h (1 : R) ∈ Subgroup.closure
            ((GroupApproximation.finiteElementaryGenerators 3 s :
              Finset (Matrix (Fin 3) (Fin 3) R)ˣ) : Set (Matrix (Fin 3) (Fin 3) R)ˣ) := by
        intro i j h
        apply Subgroup.subset_closure
        exact Finset.mem_coe.mpr ((GroupApproximation.mem_finiteElementaryGenerators 3 s _).mpr
          ⟨i, j, h, 1, Finset.mem_insert_self _ _, rfl⟩)
      have htop : (⊤ : Subring R) ≤ elementaryCoefficientSubring _ hunit := by
        rw [← hs]
        apply Subring.closure_le.mpr
        intro a ha i j h
        apply Subgroup.subset_closure
        exact Finset.mem_coe.mpr ((GroupApproximation.mem_finiteElementaryGenerators 3 s _).mpr
          ⟨i, j, h, a, Finset.mem_insert_of_mem (Finset.mem_coe.mp ha), rfl⟩)
      unfold GroupApproximation.elementaryGroup
      apply (Subgroup.closure_le _).mpr
      rintro z ⟨i, j, h, a, rfl⟩
      exact htop (Subring.mem_top a) i j h
    · apply (Subgroup.closure_le _).mpr
      intro z hz
      obtain ⟨i, j, h, a, _, rfl⟩ :=
        (GroupApproximation.mem_finiteElementaryGenerators 3 s z).mp (Finset.mem_coe.mp hz)
      exact GroupApproximation.elementaryUnit_mem i j h a
  rw [hEL]
  exact Group.closure_finset_fg _

end FG

/-- `Gamma` is generated by a finite set. -/
theorem gamma_fg : ∃ S₀ : Finset ↥Gamma, Subgroup.closure (S₀ : Set ↥Gamma) = ⊤ := by
  have : Group.FG ↥(GroupApproximation.elementaryGroup (Fin 3) (HAlg Dyadic)) :=
    elementaryGroup_fg HAlg.isFinitelyGeneratedRing_dyadic
  have hfg : Group.FG ↥Gamma := Group.fg_of_surjective gammaHom'_surjective
  exact Group.isMulFG_iff.mp hfg

end HNS
