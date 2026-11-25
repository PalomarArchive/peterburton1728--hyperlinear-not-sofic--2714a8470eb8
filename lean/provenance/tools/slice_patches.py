"""Hand patches applied to the extracted ten-proofs slice (Lean 4.32 -> 4.35 drift).

Each entry is (description, old, new); every `old` must occur exactly once.
"""
PATCHES = [
 ("TFAE indices are 1-based now; the wanted form is the third item",
  "  apply ((RKHS.posSemidef_tfae\n    (K := scalarOperatorKernel K)).out 2 0).mp\n",
  "  apply ((RKHS.posSemidef_tfae\n    (K := scalarOperatorKernel K)).out 3 1).mp\n"),
 ("Mathlib's kernel functions of `OfKernel` are private now: use the canonical vectors directly",
  """theorem ofKernel_kerFun_one_eq_coe_single
    {I : Type u} (L : Matrix I I (ℂ →L[ℂ] ℂ))
    [Fact L.PosSemidef] (i : I) :
    RKHS.kerFun (RKHS.OfKernel L) i (1 : ℂ) =
      ((Finsupp.single (i, (1 : ℂ)) (1 : ℂ) : RKHS.H₀ L) :
        RKHS.OfKernel L) := by
  simp [RKHS.kerFun, RKHS.coeCLM]
""",
  """/-- The canonical vector of `OfKernel L` attached to `i`: the class of the
finitely supported function `single (i, 1) 1`.  (Port note: upstream used
`RKHS.kerFun (RKHS.OfKernel L) i 1`, which is this vector; Mathlib has since made
that identification private.) -/
def ofKernelVector
    {I : Type u} (L : Matrix I I (ℂ →L[ℂ] ℂ))
    [Fact L.PosSemidef] (i : I) : RKHS.OfKernel L :=
  ((Finsupp.single (i, (1 : ℂ)) (1 : ℂ) : RKHS.H₀ L) :
    RKHS.OfKernel L)
"""),
 ("restate for the canonical vectors",
  """    actionKernelUnitaryRepresentation K ρ hinv a
      (RKHS.kerFun (RKHS.OfKernel (scalarOperatorKernel K)) i
        (1 : ℂ)) =
      RKHS.kerFun (RKHS.OfKernel (scalarOperatorKernel K))
        (ρ a i) (1 : ℂ) := by
  rw [ofKernel_kerFun_one_eq_coe_single
    (scalarOperatorKernel K) i,
    ofKernel_kerFun_one_eq_coe_single
      (scalarOperatorKernel K) (ρ a i)]
  change
""",
  """    actionKernelUnitaryRepresentation K ρ hinv a
      (ofKernelVector (scalarOperatorKernel K) i) =
      ofKernelVector (scalarOperatorKernel K) (ρ a i) := by
  unfold ofKernelVector
  change
"""),
 ("restate for the canonical vectors",
  """    diagonalPairKernelUnitaryRepresentation K hinv a
      (RKHS.kerFun (RKHS.OfKernel (scalarOperatorKernel K))
        (g, h) (1 : ℂ)) =
      RKHS.kerFun (RKHS.OfKernel (scalarOperatorKernel K))
        (a * g, a * h) (1 : ℂ) := by
""",
  """    diagonalPairKernelUnitaryRepresentation K hinv a
      (ofKernelVector (scalarOperatorKernel K) (g, h)) =
      ofKernelVector (scalarOperatorKernel K) (a * g, a * h) := by
"""),
 ("Gram matrix of the canonical vectors, from the inner product on finitely supported functions",
  """    vector := fun q => RKHS.kerFun H q (1 : ℂ)
    gram := by
      intro q r
      rw [RKHS.kerFun_inner, RKHS.kerFun_apply,
        RKHS.OfKernel.kernel_ofKernel]
      simp [scalarOperatorKernel,
        ContinuousLinearMap.toSpanSingleton_apply]
""",
  """    vector := fun q => ofKernelVector (scalarOperatorKernel K) q
    gram := by
      intro q r
      unfold ofKernelVector
      rw [UniformSpace.Completion.inner_coe, preKernel_inner_single]
      have hherm := hpositive.isHermitian.apply q r
      simp [scalarOperatorKernel,
        ContinuousLinearMap.toSpanSingleton_apply] at hherm ⊢
      exact hherm
"""),
]
