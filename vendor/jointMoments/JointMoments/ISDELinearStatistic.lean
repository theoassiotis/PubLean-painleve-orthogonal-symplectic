import JointMoments.ISDEIntensityTail
import ISDE.HuaPickrellEquilibriumLift

/-! The first correlation identity for the signed Hua–Pickrell point
process, in the form used in (19) of arXiv:2005.13961v2. -/

open Filter MeasureTheory
open scoped ENNReal
open OrbitalBeta.Draft

namespace JointMoments

noncomputable section

private def oneEmbeddingEquiv (α : Type*) : (Fin 1 ↪ α) ≃ α where
  toFun e := e 0
  invFun x := ⟨fun _ => x, by
    intro i j _
    exact Subsingleton.elim i j⟩
  left_inv e := by
    ext i
    change e 0 = e i
    exact congrArg e (Subsingleton.elim 0 i)
  right_inv _ := rfl

/-- The marked sum of the signed labels has expectation given by the
diagonal of the kernel. Zero padding has no contribution. -/
theorem lintegral_signedPoint_eq_diagonal {s : ℝ} {μ : Measure Omega}
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hg₀ : g 0 = 0) :
    (∫⁻ ω, (∑' i : ℕ ⊕ ℕ, g (ISDE.huaPickrellSignedPoint ω i)) ∂μ) =
      ∫⁻ x in ISDE.huaPickrellPointSpace, g x * ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x) := by
  let test := fun y : Fin 1 → ℝ => g (y 0)
  have he := (hμ 0).2 test (hg.comp (measurable_pi_apply _))
  have hL (ω : Omega) :
      ISDE.huaPickrellFactorialStatistic test ω = ∑' i : ℕ ⊕ ℕ, g (ISDE.huaPickrellSignedPoint ω i) := by
    unfold ISDE.huaPickrellFactorialStatistic
    have hi (e : Fin 1 ↪ ℕ ⊕ ℕ) :
        {y : Fin 1 → ℝ | ∀ i, y i ∈ ISDE.huaPickrellPointSpace}.indicator test
          (fun i => ISDE.huaPickrellSignedPoint ω (e i)) =
          g (ISDE.huaPickrellSignedPoint ω (e 0)) := by
      let x := ISDE.huaPickrellSignedPoint ω (e 0)
      have hx : (fun i => ISDE.huaPickrellSignedPoint ω (e i)) ∈
          {y : Fin 1 → ℝ | ∀ i, y i ∈ ISDE.huaPickrellPointSpace} ↔ x ≠ 0 := by
        change (∀ i : Fin 1, ISDE.huaPickrellSignedPoint ω (e i) ∈ ISDE.huaPickrellPointSpace) ↔ x ≠ 0
        constructor
        · exact fun h => h 0
        · intro h i
          rw [Subsingleton.elim i (0 : Fin 1)]
          exact h
      by_cases h : x = 0
      · rw [Set.indicator_of_notMem (fun hmem => (hx.mp hmem) h)]
        change 0 = g x
        rw [h, hg₀]
      · rw [Set.indicator_of_mem (hx.mpr h)]
    simp_rw [hi]
    exact (oneEmbeddingEquiv (ℕ ⊕ ℕ)).tsum_eq (fun i => g (ISDE.huaPickrellSignedPoint ω i))
  simp_rw [hL] at he
  rw [he]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hv : {y : Fin 1 → ℝ | ∀ i, y i ∈ ISDE.huaPickrellPointSpace} =
      e ⁻¹' ISDE.huaPickrellPointSpace := by
    ext y
    constructor
    · intro h
      exact h 0
    · intro h i
      change y 0 ∈ ISDE.huaPickrellPointSpace at h
      rwa [Subsingleton.elim i (0 : Fin 1)]
  rw [hv]
  have hpush : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hEq (y : Fin 1 → ℝ) : ISDE.huaPickrellCorrelation s y = ISDE.huaPickrellBesselKernel s (e y) (e y) := by
    exact Matrix.det_fin_one (Matrix.of fun i j : Fin 1 => ISDE.huaPickrellBesselKernel s (y i) (y j))
  simp_rw [hEq]
  with_unfolding_all
    exact hpush.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun x => g x * ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) ISDE.huaPickrellPointSpace

end

end JointMoments
