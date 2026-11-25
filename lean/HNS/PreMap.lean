module

public import HNS.Quotient
public import Mathlib.Data.Matrix.Mul

/-!
# Change of scalars for the group `Pre K`

* `HAlg.map f`, `preMap f : Pre K →* Pre K'` for a ring homomorphism `f`;
* the central line `line t = (1 + t C₀)·I`, the subgroup `lineSubgroup K`, and
  the coordinate `tau` with `tau (line t) = t`; all commute with `preMap`;
* `preMap_not_mem_line`: an element whose image differs from the image of its
  projection to the line stays outside the line;
* `exists_separator`: two distinct elements of `Pre K` are separated by every
  ring homomorphism that does not kill a certain non-zero scalar;
* `Pre K` is finite when `K` is.
-/

@[expose] public section

namespace HNS

open HAlg

universe u v

variable {K : Type u} {K' : Type v} [CommRing K] [CommRing K']

namespace HAlg

/-- A ring homomorphism of the scalars, applied to the coefficients. -/
def map (f : K →+* K') : HAlg K →+* HAlg K' where
  toFun x := ⟨f x.s, fun i ↦ f (x.u i), f x.v, fun i ↦ f (x.c i)⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem map_s (f : K →+* K') (x : HAlg K) : (map f x).s = f x.s := rfl
@[simp] theorem map_u (f : K →+* K') (x : HAlg K) (i : Fin 3) : (map f x).u i = f (x.u i) :=
  rfl
@[simp] theorem map_v (f : K →+* K') (x : HAlg K) : (map f x).v = f x.v := rfl
@[simp] theorem map_c (f : K →+* K') (x : HAlg K) (i : Fin 3) : (map f x).c i = f (x.c i) :=
  rfl

theorem map_cz (f : K →+* K') (c : Fin 3 → K) : map f (cz c) = cz (fun i ↦ f (c i)) := by
  ext <;> simp

theorem map_act (f : K →+* K') (B : Matrix (Fin 3) (Fin 3) K) (x : HAlg K) :
    map f (act B x) = act (B.map f) (map f x) := by
  ext i
  · rfl
  · exact RingHom.map_mulVec f B x.u i
  · rfl
  · exact RingHom.map_mulVec f B x.c i

/-- The coefficients of an element of `HAlg K`. -/
def coord (h : HAlg K) : Unit ⊕ Fin 3 ⊕ Unit ⊕ Fin 3 → K :=
  Sum.elim (fun _ ↦ h.s) (Sum.elim h.u (Sum.elim (fun _ ↦ h.v) h.c))

theorem coord_injective : Function.Injective (coord : HAlg K → _) := by
  intro x y h
  ext i
  · exact congrFun h (Sum.inl ())
  · exact congrFun h (Sum.inr (Sum.inl i))
  · exact congrFun h (Sum.inr (Sum.inr (Sum.inl ())))
  · exact congrFun h (Sum.inr (Sum.inr (Sum.inr i)))

theorem coord_map (f : K →+* K') (h : HAlg K) (a : Unit ⊕ Fin 3 ⊕ Unit ⊕ Fin 3) :
    coord (map f h) a = f (coord h a) := by
  rcases a with _ | a | _ | a <;> rfl

end HAlg

theorem map_e0 (f : K →+* K') (i : Fin 3) : f ((e 0 : Fin 3 → K) i) = (e 0 : Fin 3 → K') i := by
  show f ((Pi.single 0 1 : Fin 3 → K) i) = (Pi.single 0 1 : Fin 3 → K') i
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The map on the invertible matrices over `HAlg`. -/
def leftMap (f : K →+* K') :
    (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ →* (Matrix (Fin 3) (Fin 3) (HAlg K'))ˣ :=
  Units.map ((HAlg.map f).mapMatrix :
    Matrix (Fin 3) (Fin 3) (HAlg K) →+* Matrix (Fin 3) (Fin 3) (HAlg K')).toMonoidHom

theorem leftMap_val (f : K →+* K') (g : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ) :
    ((leftMap f g : (Matrix (Fin 3) (Fin 3) (HAlg K'))ˣ) : Matrix (Fin 3) (Fin 3) (HAlg K')) =
      (g : Matrix (Fin 3) (Fin 3) (HAlg K)).map (HAlg.map f) := rfl

/-- The map on the actors. -/
def actorMap (f : K →+* K') : ↥(actorGroup K) →* ↥(actorGroup K') :=
  ((Units.map (f.mapMatrix :
    Matrix (Fin 3) (Fin 3) K →+* Matrix (Fin 3) (Fin 3) K').toMonoidHom).comp
      (actorGroup K).subtype).codRestrict (actorGroup K') (by
    intro B
    show (((B : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K).map f).mulVec (e 0) =
      e 0
    funext i
    have h1 := RingHom.map_mulVec f
      ((B : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K) (e 0) i
    rw [actorGroup_mulVec_e0, map_e0] at h1
    have h2 : (f ∘ (e 0 : Fin 3 → K)) = (e 0 : Fin 3 → K') := funext (map_e0 f)
    rw [h2] at h1
    exact h1.symm)

theorem actorMap_val (f : K →+* K') (B : actorGroup K) :
    (((actorMap f B : actorGroup K') : (Matrix (Fin 3) (Fin 3) K')ˣ) :
        Matrix (Fin 3) (Fin 3) K') =
      ((B : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K).map f := rfl

theorem leftMap_actorAction (f : K →+* K') (B : actorGroup K)
    (g : (Matrix (Fin 3) (Fin 3) (HAlg K))ˣ) :
    leftMap f (actorAction K B g) = actorAction K' (actorMap f B) (leftMap f g) := by
  apply Units.ext
  rw [leftMap_val, actorAction_apply_val, actorAction_apply_val, leftMap_val, actorMap_val]
  apply Matrix.ext
  intro i j
  exact HAlg.map_act f _ _

/-- Change of scalars for `Pre`. -/
def preMap (f : K →+* K') : Pre K →* Pre K' :=
  SemidirectProduct.map (leftMap f) (actorMap f) (by
    intro B
    apply MonoidHom.ext
    intro g
    exact leftMap_actorAction f B g)

theorem preMap_left (f : K →+* K') (x : Pre K) : (preMap f x).left = leftMap f x.left := rfl

theorem preMap_right (f : K →+* K') (x : Pre K) : (preMap f x).right = actorMap f x.right :=
  rfl

theorem preMap_zc (f : K →+* K') (c : Fin 3 → K) :
    preMap f (zc c) = zc (fun i ↦ f (c i)) := by
  unfold zc preMap
  rw [SemidirectProduct.map_inl]
  congr 1
  apply Units.ext
  show (Matrix.diagonal fun _ : Fin 3 ↦ cz c).map (HAlg.map f) =
    Matrix.diagonal fun _ : Fin 3 ↦ cz (fun i ↦ f (c i))
  rw [Matrix.diagonal_map (map_zero _)]
  simp only [HAlg.map_cz]

/-- The central line `t ↦ (1 + t C₀)·I`. -/
def line (t : K) : Pre K := zc (t • e 0)

theorem line_mul (t t' : K) : line t * line t' = line (t + t') := by
  unfold line
  rw [zc_mul, add_smul]

theorem line_zero : line (0 : K) = 1 := by
  unfold line
  rw [zero_smul]
  exact zc_zero

theorem line_comm (t : K) (p : Pre K) : line t * p = p * line t := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, line, zc,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply,
      actorAction_czScalar, Matrix.mulVec_smul, actorGroup_mulVec_e0]
    exact czScalar_comm _ _
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, line, zc,
      SemidirectProduct.right_inl, one_mul, mul_one]

/-- The line, as a subgroup. -/
def lineSubgroup (K : Type u) [CommRing K] : Subgroup (Pre K) where
  carrier := {x | ∃ t : K, line t = x}
  mul_mem' := by
    rintro _ _ ⟨t, rfl⟩ ⟨t', rfl⟩
    exact ⟨t + t', (line_mul t t').symm⟩
  one_mem' := ⟨0, line_zero⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    rw [eq_inv_iff_mul_eq_one, line_mul, neg_add_cancel, line_zero]

theorem line_mem (t : K) : line t ∈ lineSubgroup K := ⟨t, rfl⟩

theorem lineSubgroup_le_center : lineSubgroup K ≤ Subgroup.center (Pre K) := by
  rintro _ ⟨t, rfl⟩
  exact Subgroup.mem_center_iff.mpr (fun g ↦ (line_comm t g).symm)

instance lineSubgroup_normal : (lineSubgroup K).Normal :=
  ⟨fun n hn g ↦ by
    obtain ⟨t, rfl⟩ := hn
    rw [← line_comm, mul_inv_cancel_right]
    exact line_mem t⟩

/-- The coordinate that reads off `t` on the line. -/
def tau (x : Pre K) : K := ((x.left : Matrix (Fin 3) (Fin 3) (HAlg K)) 0 0).c 0

theorem tau_line (t : K) : tau (line t) = t := by
  show ((Matrix.diagonal fun _ : Fin 3 ↦ cz (t • e 0)) 0 0).c 0 = t
  rw [Matrix.diagonal_apply_eq]
  simp [e]

theorem mem_lineSubgroup_iff {x : Pre K} : x ∈ lineSubgroup K ↔ line (tau x) = x :=
  ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, tau_line], fun h ↦ ⟨tau x, h⟩⟩

theorem tau_preMap (f : K →+* K') (x : Pre K) : tau (preMap f x) = f (tau x) := rfl

theorem preMap_line (f : K →+* K') (t : K) : preMap f (line t) = line (f t) := by
  unfold line
  rw [preMap_zc]
  congr 1
  funext i
  show f ((t • e 0 : Fin 3 → K) i) = (f t • (e 0 : Fin 3 → K')) i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_e0]

/-- An element whose image differs from the image of its projection to the line
is mapped outside the line. -/
theorem preMap_not_mem_line (f : K →+* K') {x : Pre K}
    (h : preMap f (line (tau x)) ≠ preMap f x) : preMap f x ∉ lineSubgroup K' := by
  intro hmem
  apply h
  rw [mem_lineSubgroup_iff, tau_preMap] at hmem
  rw [preMap_line]
  exact hmem

/-- The coordinates of an element of `Pre K`. -/
def preCoord (x : Pre K) :
    (Fin 3 × Fin 3 × (Unit ⊕ Fin 3 ⊕ Unit ⊕ Fin 3)) ⊕ (Fin 3 × Fin 3) → K :=
  Sum.elim
    (fun a ↦ HAlg.coord ((x.left : Matrix (Fin 3) (Fin 3) (HAlg K)) a.1 a.2.1) a.2.2)
    (fun b ↦ ((x.right : (Matrix (Fin 3) (Fin 3) K)ˣ) : Matrix (Fin 3) (Fin 3) K) b.1 b.2)

theorem preCoord_injective : Function.Injective (preCoord : Pre K → _) := by
  intro x y h
  apply SemidirectProduct.ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    apply HAlg.coord_injective
    funext a
    exact congrFun h (Sum.inl (i, j, a))
  · apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact congrFun h (Sum.inr (i, j))

theorem preCoord_preMap (f : K →+* K') (x : Pre K)
    (a : (Fin 3 × Fin 3 × (Unit ⊕ Fin 3 ⊕ Unit ⊕ Fin 3)) ⊕ (Fin 3 × Fin 3)) :
    preCoord (preMap f x) a = f (preCoord x a) := by
  rcases a with ⟨i, j, a⟩ | ⟨i, j⟩
  · exact HAlg.coord_map f _ a
  · rfl

/-- Two distinct elements of `Pre K` are separated by every ring homomorphism
that does not kill a certain non-zero scalar. -/
theorem exists_separator {x y : Pre K} (hxy : x ≠ y) :
    ∃ d : K, d ≠ 0 ∧ ∀ {K'' : Type v} [CommRing K''] (f : K →+* K''),
      f d ≠ 0 → preMap f x ≠ preMap f y := by
  have hne : preCoord x ≠ preCoord y := fun h ↦ hxy (preCoord_injective h)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  refine ⟨preCoord x a - preCoord y a, sub_ne_zero.mpr ha, ?_⟩
  intro K'' _ f hf hEq
  apply hf
  rw [map_sub, ← preCoord_preMap, ← preCoord_preMap, hEq, sub_self]

instance [Finite K] : Finite (Pre K) := Finite.of_injective preCoord preCoord_injective

end HNS
