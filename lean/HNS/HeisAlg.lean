module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

/-!
# The coefficient algebra of the witness

`HAlg K` is the ring of 5×5 matrices over a commutative ring `K` of the form

    [ s·I₃  u  c ]
    [  0    s  v ]      s, v ∈ K,  u, c ∈ K³.
    [  0    0  s ]

It is `K ⊕ J` with `J` spanned by `Uᵢ`, `V`, `Cᵢ`, where `Uᵢ * V = Cᵢ` and all
other products of basis elements of `J` vanish.  The elements `1 + c` are
central, and they are group commutators of elementary matrices in `EL₃(HAlg K)`.
-/

@[expose] public section

namespace HNS

/-- Elements `s + Σ uᵢ Uᵢ + v V + Σ cᵢ Cᵢ`. -/
@[ext]
structure HAlg (K : Type*) where
  /-- the scalar part -/
  s : K
  /-- the coefficients of `U₀, U₁, U₂` -/
  u : Fin 3 → K
  /-- the coefficient of `V` -/
  v : K
  /-- the coefficients of the central elements `C₀, C₁, C₂` -/
  c : Fin 3 → K

namespace HAlg

variable {K : Type*} [CommRing K]

instance : Zero (HAlg K) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (HAlg K) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (HAlg K) := ⟨fun x y ↦ ⟨x.s + y.s, x.u + y.u, x.v + y.v, x.c + y.c⟩⟩
instance : Neg (HAlg K) := ⟨fun x ↦ ⟨-x.s, -x.u, -x.v, -x.c⟩⟩
instance : Sub (HAlg K) := ⟨fun x y ↦ ⟨x.s - y.s, x.u - y.u, x.v - y.v, x.c - y.c⟩⟩
instance : Mul (HAlg K) := ⟨fun x y ↦
  ⟨x.s * y.s, x.s • y.u + y.s • x.u, x.s * y.v + y.s * x.v,
    x.s • y.c + y.s • x.c + y.v • x.u⟩⟩

@[simp] theorem zero_s : (0 : HAlg K).s = 0 := rfl
@[simp] theorem zero_u : (0 : HAlg K).u = 0 := rfl
@[simp] theorem zero_v : (0 : HAlg K).v = 0 := rfl
@[simp] theorem zero_c : (0 : HAlg K).c = 0 := rfl
@[simp] theorem one_s : (1 : HAlg K).s = 1 := rfl
@[simp] theorem one_u : (1 : HAlg K).u = 0 := rfl
@[simp] theorem one_v : (1 : HAlg K).v = 0 := rfl
@[simp] theorem one_c : (1 : HAlg K).c = 0 := rfl
@[simp] theorem add_s (x y : HAlg K) : (x + y).s = x.s + y.s := rfl
@[simp] theorem add_u (x y : HAlg K) : (x + y).u = x.u + y.u := rfl
@[simp] theorem add_v (x y : HAlg K) : (x + y).v = x.v + y.v := rfl
@[simp] theorem add_c (x y : HAlg K) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_s (x : HAlg K) : (-x).s = -x.s := rfl
@[simp] theorem neg_u (x : HAlg K) : (-x).u = -x.u := rfl
@[simp] theorem neg_v (x : HAlg K) : (-x).v = -x.v := rfl
@[simp] theorem neg_c (x : HAlg K) : (-x).c = -x.c := rfl
@[simp] theorem sub_s (x y : HAlg K) : (x - y).s = x.s - y.s := rfl
@[simp] theorem sub_u (x y : HAlg K) : (x - y).u = x.u - y.u := rfl
@[simp] theorem sub_v (x y : HAlg K) : (x - y).v = x.v - y.v := rfl
@[simp] theorem sub_c (x y : HAlg K) : (x - y).c = x.c - y.c := rfl
@[simp] theorem mul_s (x y : HAlg K) : (x * y).s = x.s * y.s := rfl
@[simp] theorem mul_u (x y : HAlg K) : (x * y).u = x.s • y.u + y.s • x.u := rfl
@[simp] theorem mul_v (x y : HAlg K) : (x * y).v = x.s * y.v + y.s * x.v := rfl
@[simp] theorem mul_c (x y : HAlg K) :
    (x * y).c = x.s • y.c + y.s • x.c + y.v • x.u := rfl

instance : Ring (HAlg K) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp

/-- The central element `1 + Σ cᵢ Cᵢ`. -/
def cz (c : Fin 3 → K) : HAlg K := ⟨1, 0, 0, c⟩

@[simp] theorem cz_s (c : Fin 3 → K) : (cz c).s = 1 := rfl
@[simp] theorem cz_u (c : Fin 3 → K) : (cz c).u = 0 := rfl
@[simp] theorem cz_v (c : Fin 3 → K) : (cz c).v = 0 := rfl
@[simp] theorem cz_c (c : Fin 3 → K) : (cz c).c = c := rfl

/-- The element `Σ uᵢ Uᵢ` of `J`. -/
def ofU (u : Fin 3 → K) : HAlg K := ⟨0, u, 0, 0⟩

@[simp] theorem ofU_s (u : Fin 3 → K) : (ofU u).s = 0 := rfl
@[simp] theorem ofU_u (u : Fin 3 → K) : (ofU u).u = u := rfl
@[simp] theorem ofU_v (u : Fin 3 → K) : (ofU u).v = 0 := rfl
@[simp] theorem ofU_c (u : Fin 3 → K) : (ofU u).c = 0 := rfl

/-- The element `v V` of `J`. -/
def ofV (v : K) : HAlg K := ⟨0, 0, v, 0⟩

@[simp] theorem ofV_s (v : K) : (ofV v).s = 0 := rfl
@[simp] theorem ofV_u (v : K) : (ofV v).u = 0 := rfl
@[simp] theorem ofV_v (v : K) : (ofV v).v = v := rfl
@[simp] theorem ofV_c (v : K) : (ofV v).c = 0 := rfl

/-- The element `Σ cᵢ Cᵢ` of `J²`. -/
def ofC (c : Fin 3 → K) : HAlg K := ⟨0, 0, 0, c⟩

@[simp] theorem ofC_s (c : Fin 3 → K) : (ofC c).s = 0 := rfl
@[simp] theorem ofC_u (c : Fin 3 → K) : (ofC c).u = 0 := rfl
@[simp] theorem ofC_v (c : Fin 3 → K) : (ofC c).v = 0 := rfl
@[simp] theorem ofC_c (c : Fin 3 → K) : (ofC c).c = c := rfl

theorem cz_zero : cz (0 : Fin 3 → K) = 1 := by ext <;> simp

theorem cz_mul_cz (c d : Fin 3 → K) : cz c * cz d = cz (c + d) := by
  ext <;> simp [add_comm]

/-- The elements `1 + c` are central. -/
theorem cz_comm (c : Fin 3 → K) (x : HAlg K) : cz c * x = x * cz c := by
  ext <;> simp [add_comm]

theorem one_add_ofC (c : Fin 3 → K) : 1 + ofC c = cz c := by ext <;> simp

/-- `Uᵢ * V = Cᵢ`. -/
theorem ofU_mul_ofV (u : Fin 3 → K) (v : K) : ofU u * ofV v = ofC (v • u) := by
  ext <;> simp

/-- `V * Uᵢ = 0`. -/
theorem ofV_mul_ofU (v : K) (u : Fin 3 → K) : ofV v * ofU u = 0 := by
  ext <;> simp

/-- The ring endomorphism induced by a 3×3 matrix acting on the `u` and `c`
coordinates.  For an invertible matrix it is an automorphism. -/
def act (B : Matrix (Fin 3) (Fin 3) K) : HAlg K →+* HAlg K where
  toFun x := ⟨x.s, B.mulVec x.u, x.v, B.mulVec x.c⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [Matrix.mulVec_add]

@[simp] theorem act_s (B : Matrix (Fin 3) (Fin 3) K) (x : HAlg K) : (act B x).s = x.s := rfl
@[simp] theorem act_u (B : Matrix (Fin 3) (Fin 3) K) (x : HAlg K) :
    (act B x).u = B.mulVec x.u := rfl
@[simp] theorem act_v (B : Matrix (Fin 3) (Fin 3) K) (x : HAlg K) : (act B x).v = x.v := rfl
@[simp] theorem act_c (B : Matrix (Fin 3) (Fin 3) K) (x : HAlg K) :
    (act B x).c = B.mulVec x.c := rfl

/-- The actors move the central elements by the matrix itself. -/
theorem act_cz (B : Matrix (Fin 3) (Fin 3) K) (c : Fin 3 → K) :
    act B (cz c) = cz (B.mulVec c) := by
  ext <;> simp

theorem act_one (x : HAlg K) : act (1 : Matrix (Fin 3) (Fin 3) K) x = x := by
  ext <;> simp

theorem act_mul (A B : Matrix (Fin 3) (Fin 3) K) (x : HAlg K) :
    act (A * B) x = act A (act B x) := by
  ext <;> simp [Matrix.mulVec_mulVec]

end HAlg

section Elementary

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- If `y * x = 0`, the group commutator of `1 + x E_ij` and `1 + y E_ji` is
`1 + (x y) E_ii`. -/
theorem commutator_single_single (i j : ι) (h : i ≠ j) (x y : R) (hyx : y * x = 0) :
    (1 + Matrix.single i j x) * (1 + Matrix.single j i y) *
      (1 - Matrix.single i j x) * (1 - Matrix.single j i y) =
      1 + Matrix.single i i (x * y) := by
  have hEE : Matrix.single i j x * Matrix.single i j x = 0 :=
    Matrix.single_mul_single_of_ne (c := x) i j i h.symm x
  have hFF : Matrix.single j i y * Matrix.single j i y = 0 :=
    Matrix.single_mul_single_of_ne (c := y) j i j h y
  have hEF : Matrix.single i j x * Matrix.single j i y = Matrix.single i i (x * y) :=
    Matrix.single_mul_single_same (c := x) i j i y
  have hFE : Matrix.single j i y * Matrix.single i j x = 0 := by
    rw [Matrix.single_mul_single_same (c := y) j i j x, hyx, Matrix.single_zero]
  rw [← hEF]
  generalize Matrix.single i j x = E at *
  generalize Matrix.single j i y = F at *
  have h1 : E * (E * F) = 0 := by rw [← mul_assoc, hEE, zero_mul]
  have h2 : F * (E * F) = 0 := by rw [← mul_assoc, hFE, zero_mul]
  have h3 : E * (F * E) = 0 := by rw [hFE, mul_zero]
  have h4 : E * (F * F) = 0 := by rw [hFF, mul_zero]
  have h5 : E * (F * (E * F)) = 0 := by rw [h2, mul_zero]
  noncomm_ring [hEE, hFF, hFE, h1, h2, h3, h4, h5]

end Elementary

end HNS
