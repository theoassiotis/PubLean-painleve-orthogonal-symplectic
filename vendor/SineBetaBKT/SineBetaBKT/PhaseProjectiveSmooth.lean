module

public import SineBetaBKT.PhaseProjectiveDeterministic
public import SineBetaBKT.SmoothPhaseLogLift
public import SineBetaBKT.PhaseCutoffFlowInput

/-! The finite smooth tilt version required in Lemma 3.1. The proof of
this external flow input uses the two-dimensional projective description
and the normalized logarithmic lift. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology ContDiff
open LaguerreGeneral.Internal
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.CappedBrownianShift
open SineBetaBKT.PhaseSampleJets SineBetaBKT.PhaseSmoothCutoff
open SineBetaBKT.SmoothLinearVolterra SineBetaBKT.SmoothPhaseLogLift

namespace SineBetaBKT.PhaseProjective

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x θ : ℝ} (fam : Family P hB hC hBC a x θ)

set_option maxHeartbeats 2000000 in
/-- The exact smooth sample input follows on the original Brownian space.
For each fixed tilt the chosen smooth phase agrees almost surely with the
canonical scalar solution on the whole specified time box. -/
theorem hasSmoothCutoffVersions : HasSmoothCutoffVersions fam := by
  classical
  intro N
  let T : ℝ≥0 := N
  let tau : ℝ≥0 → Time T := fun t => projIcc 0 (T : ℝ) T.property (t : ℝ)
  have hTau : Continuous tau :=
    (show Continuous (projIcc 0 (T : ℝ) T.property) from continuous_projIcc).comp NNReal.continuous_coe
  let z₀ := asComplex (![0, θ/2] : Plane)
  let ell := cutoffTilt T
  let F (w : ContinuousPairPath) (hw : HasContinuousTriangularNoise hB hC hBC w) :
      ℝ → Path T ℂ := phaseComplexCurve hB hC hBC a x θ T w hw ∘ ell
  have hlog (w : ContinuousPairPath) (hw : HasContinuousTriangularNoise hB hC hBC w) :=
    exists_normalized_smooth_log T (F w hw)
      ((phaseComplexCurve_contDiff hB hC hBC a x θ T w hw).comp (cutoffTilt_contDiff T))
      (fun l => phaseComplexCurve_ne_zero hB hC hBC a x θ T w hw (ell l)) z₀
      (fun l => phaseComplexCurve_initial hB hC hBC a x θ T w hw (ell l))
  choose L hE hInit hComplexSmooth hComplexJets hSmooth hJets using hlog
  let β (l : ℝ) (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
    if hw : HasContinuousTriangularNoise hB hC hBC w then 2 * (L w hw (l, tau t)).im else 0
  refine ⟨β, ?_, ?_⟩
  · filter_upwards [ae_hasContinuousTriangularNoise hB hC hBC] with w hw
    constructor
    · intro t
      have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun l => (2 : ℝ) * (L w hw (l, tau t)).im) :=
        ContDiff.mul contDiff_const (hSmooth w hw (tau t))
      simpa only [β, dite_eq_left hw] using hs
    · intro n
      have hjet : Continuous (fun p : ℝ × ℝ≥0 =>
          iteratedDeriv n (fun l => (L w hw (l, tau p.2)).im) p.1) := by
        exact (hJets w hw n).comp (continuous_fst.prodMk (hTau.comp continuous_snd))
      simpa only [β, dite_eq_left hw, iteratedDeriv_const_mul_field] using hjet.const_mul 2
  · intro l
    filter_upwards [ae_hasContinuousTriangularNoise hB hC hBC,
      phaseComplexCurve_ae_eq hB hC hBC fam T (ell l), logPolarPath_continuous fam (ell l),
      logPolarPath_ae_initial fam (ell l)] with w hw he hc h₀ t ht
    let M : Time T → ℂ := fun s => asComplex (logPolarPath fam (ell l) s.val.toNNReal w)
    have hM : Continuous M :=
      asComplex.continuous.comp (hc.comp (continuous_real_toNNReal.comp continuous_subtype_val))
    have hMe (s : Time T) : Complex.exp (M s) = F w hw l s := by
      rw [show F w hw l s = asComplex (liftedPath fam (ell l) s.val.toNNReal w) from he hw s,
        liftedPath, asComplex_polar]
    have hM₀ : L w hw (l, ⟨0, le_rfl, T.property⟩) = M ⟨0, le_rfl, T.property⟩ := by
      rw [hInit w hw l]
      have hM0 : M ⟨0, le_rfl, T.property⟩ = z₀ := by
        simp only [M, Real.toNNReal_zero, h₀, z₀]
      exact hM0.symm
    have hL := fixed_parameter_log_unique T (F w hw) (L w hw) (hE w hw) l M hM hMe hM₀
    have ht' : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.property, by simpa [T] using ht⟩
    have htime : tau t = ⟨(t : ℝ), ht'⟩ := projIcc_of_mem T.property ht'
    have hu := congrArg Complex.im (hL ⟨(t : ℝ), ht'⟩)
    simp only [M, asComplex_im, logPolarPath, Real.toNNReal_coe] at hu
    simp only [β, dite_eq_left hw, htime, hu]
    change 2 * (phasePath fam (ell l) t w / 2) = phasePath fam (ell l) t w
    ring

end SineBetaBKT.PhaseProjective
