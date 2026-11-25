module

public import HNS.HyperWit
public import HNS.WitNotSofic

/-!
# Proof that some countable group is hyperlinear and not sofic

This file repeats the shared block of `Challenge.lean` byte for byte and proves
its theorem from the development `HNS`, which does not import the statement
file.

The witness is `HNS.Wit`.  The development proves the two halves with the model
carrier unpacked into a type with its `Fintype` and `DecidableEq` instances:

* `HNS.wit_hyperlinear_models` (`HNS/HyperWit.lean`): for every finite
  `F ⊆ Wit` and `ε > 0` there are unitary matrices over a nonempty finite index
  type, multiplicative on `F` up to `ε` and separating distinct elements of `F`
  by at least `2 - ε`, for the distance `HNS.hsD`, whose body is that of
  `hsDistSq`;
* `HNS.wit_not_sofic_models` (`HNS/WitNotSofic.lean`): there are no such
  permutation models for all `F` and `ε`, for the distance `HNS.dY`, whose body
  is that of `hammingDist` with Mathlib's count of disagreements.

The proof below only packs and unpacks the carrier; every equality of
definitions it needs holds by unfolding.
-/

@[expose] public section

namespace HyperlinearNotSofic

noncomputable section

-- BEGIN SHARED BLOCK (kept byte-identical in `Challenge.lean` and `Solution.lean`)

/-- A finite index type for permutation and matrix models: a type together with
a proof of its finiteness, in the form of an enumeration (`Fintype`), and a
decision procedure for equality of its points. -/
structure FiniteCarrier where
  carrier : Type
  fintype : Fintype carrier
  decidableEq : DecidableEq carrier

/-- A finite carrier is used as the type of its points. -/
instance finiteCarrierCoeSort : CoeSort FiniteCarrier Type :=
  ⟨FiniteCarrier.carrier⟩

/-- The enumeration of the points of a finite carrier. -/
@[reducible, instance] def finiteCarrierFintype (Y : FiniteCarrier) :
    Fintype Y :=
  Y.fintype

/-- Equality of the points of a finite carrier is decidable. -/
@[reducible, instance] def finiteCarrierDecidableEq (Y : FiniteCarrier) :
    DecidableEq Y :=
  Y.decidableEq

/-- The proportion of points where two finite permutations differ: the
normalized Hamming distance of Pestov, arXiv:0804.3968, Example 2.3 (page 5). -/
def hammingDist (Y : FiniteCarrier) (p q : Equiv.Perm Y) : ℝ :=
  ((Finset.univ.filter fun y : Y ↦ p y ≠ q y).card : ℝ) / Fintype.card Y

/-- Soficity in the finite-set normalized-Hamming formulation: for every finite
`F ⊆ G` and every `ε > 0` there is a map `σ` from `G` to the permutations of a
nonempty finite set that is multiplicative on `F` up to distance `ε` and
separates any two distinct elements of `F` by distance at least `1 - ε`.  It is
equivalent to the local criterion of Pestov, Theorem 3.5 (page 8), which asks
multiplicativity only when `gh ∈ F`, closeness of `θ(e)` to the identity, and
separation `1/4` in place of `1 - ε` (`isSoficGroup_iff_isPestovSofic` in
`ModelTests.lean`). -/
def IsSoficGroup (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (Y : FiniteCarrier) (σ : G → Equiv.Perm Y),
      0 < Fintype.card Y ∧
      (∀ g ∈ F, ∀ h ∈ F, hammingDist Y (σ (g * h)) (σ g * σ h) ≤ ε) ∧
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h → 1 - ε ≤ hammingDist Y (σ g) (σ h))

/-- The squared normalized Hilbert–Schmidt distance between two matrices
indexed by a finite carrier: the square of the distance of Pestov, Example 2.7
(page 6), normalized so that the identity has norm one. -/
def hsDistSq (Y : FiniteCarrier) (A B : Matrix Y Y ℂ) : ℝ :=
  (∑ i : Y, ∑ j : Y, Complex.normSq (A i j - B i j)) / Fintype.card Y

/-- Hyperlinearity in the finite-set normalized-Hilbert–Schmidt formulation:
for every finite `F ⊆ G` and every `ε > 0` there is a map `σ` from `G` to the
unitary matrices over a nonempty finite index set that is multiplicative on `F`
up to squared distance `ε` and separates any two distinct elements of `F` by
squared distance at least `2 - ε`.  Pestov's Theorem 3.6 (page 9) is the same
local criterion with separation `1/4`; by Remark 3.7 (page 9) the separation
can be taken as close to `√2` as desired, which is `2 - ε` for the squared
distance.  The block's form implies the three conditions of Theorem 3.6
(`isPestovHyperlinear_of_isHyperlinearGroup` in `ModelTests.lean`). -/
def IsHyperlinearGroup (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (Y : FiniteCarrier) (σ : G → Matrix Y Y ℂ),
      0 < Fintype.card Y ∧
      (∀ g : G, σ g ∈ Matrix.unitaryGroup Y ℂ) ∧
      (∀ g ∈ F, ∀ h ∈ F, hsDistSq Y (σ (g * h)) (σ g * σ h) ≤ ε) ∧
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h → 2 - ε ≤ hsDistSq Y (σ g) (σ h))

-- END SHARED BLOCK

/-- **Pestov's Open question 3.4 has a negative answer**: some countable group
is hyperlinear and not sofic. -/
theorem exists_countable_hyperlinear_not_sofic :
    ∃ (G : Type) (_ : Group G), Countable G ∧ IsHyperlinearGroup G ∧
      ¬ IsSoficGroup G := by
  refine ⟨HNS.Wit, inferInstance, inferInstance, ?_, ?_⟩
  · intro F ε hε
    obtain ⟨Y, hY, hD, σ, hcard, hunit, hmul, hsep⟩ := HNS.wit_hyperlinear_models F ε hε
    exact ⟨⟨Y, hY, hD⟩, σ, hcard, hunit, hmul, hsep⟩
  · intro h
    refine HNS.wit_not_sofic_models fun F ε hε ↦ ?_
    obtain ⟨Y, σ, hcard, hmul, hsep⟩ := h F ε hε
    exact ⟨Y, Y.fintype, Y.decidableEq, σ, hcard, hmul, hsep⟩

end

end HyperlinearNotSofic

#print axioms HyperlinearNotSofic.exists_countable_hyperlinear_not_sofic
