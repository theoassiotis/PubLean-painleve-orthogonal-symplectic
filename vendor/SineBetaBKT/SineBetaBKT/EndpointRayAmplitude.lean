module

public import SineBetaBKT.SelbergGammaRatio
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.Prod

/-! Local estimates on the two vertical endpoint rays. The smooth factors
come from the opposite endpoint and from differences between the clusters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Corners

abbrev RayCoordinates (l k : ℕ) := (Fin l → ℝ) × (Fin k → ℝ)

/-- After extracting powers of the real ray coordinates and the constant
Wick factors, all surviving bases have real part one. -/
def rayAmplitude {l k : ℕ} (α γ : ℝ) (v : RayCoordinates l k) : ℂ :=
  (∏ i, (1-Complex.I*(v.1 i:ℂ))^((α-1:ℝ):ℂ)) *
  (∏ j, (1+Complex.I*(v.2 j:ℂ))^((α-1:ℝ):ℂ)) *
  (∏ i, ∏ j, (1+Complex.I*((v.2 j-v.1 i:ℝ):ℂ))^(γ:ℂ))

theorem rayAmplitude_zero {l k : ℕ} (α γ : ℝ) :
    rayAmplitude (l := l) (k := k) α γ 0 = 1 := by
  simp [rayAmplitude]

private theorem contDiff_cpow_of_positive_real_part {l k : ℕ} {f : RayCoordinates l k → ℂ}
    (hf : ContDiff ℝ 1 f) (hRe : ∀ v, 0 < (f v).re) (z : ℂ) :
    ContDiff ℝ 1 (fun v => f v ^ z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  have hs : f v ∈ Complex.slitPlane := Or.inl (hRe v)
  have hA : AnalyticAt ℂ (fun w : ℂ => w^z) (f v) := analyticAt_id.cpow analyticAt_const hs
  have hCD : ContDiffAt ℂ 1 (fun w : ℂ => w^z) (f v) := hA.contDiffAt
  exact (hCD.restrict_scalars ℝ).comp v hf.contDiffAt

theorem contDiff_rayAmplitude {l k : ℕ} (α γ : ℝ) :
    ContDiff ℝ 1 (rayAmplitude (l := l) (k := k) α γ) := by
  have hv₁ (i : Fin l) : ContDiff ℝ 1 (fun v : RayCoordinates l k => v.1 i) := by fun_prop
  have hv₂ (j : Fin k) : ContDiff ℝ 1 (fun v : RayCoordinates l k => v.2 j) := by fun_prop
  have hc {f : RayCoordinates l k → ℝ} (hf : ContDiff ℝ 1 f) :
      ContDiff ℝ 1 (fun v => (f v:ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  unfold rayAmplitude
  apply ContDiff.mul
  · apply ContDiff.mul
    · apply contDiff_prod
      intro i _
      apply contDiff_cpow_of_positive_real_part (contDiff_const.sub (contDiff_const.mul (hc (hv₁ i))))
      intro v
      norm_num [Complex.sub_re, Complex.mul_re]
    · apply contDiff_prod
      intro j _
      apply contDiff_cpow_of_positive_real_part (contDiff_const.add (contDiff_const.mul (hc (hv₂ j))))
      intro v
      norm_num [Complex.add_re, Complex.mul_re]
  · apply contDiff_prod
    intro i _
    apply contDiff_prod
    intro j _
    apply contDiff_cpow_of_positive_real_part (contDiff_const.add (contDiff_const.mul (hc ((hv₂ j).sub (hv₁ i)))))
    intro v
    norm_num [Complex.add_re, Complex.mul_re]

/-- The smooth residual of the rotated integrand has a linear modulus on
every finite ray box. -/
theorem rayAmplitude_norm_sub_le {l k : ℕ} (α γ R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : RayCoordinates l k, ‖v‖ ≤ R →
      ‖rayAmplitude α γ v - rayAmplitude α γ (0 : RayCoordinates l k)‖ ≤ K * ‖v‖ := by
  have hs : Convex ℝ (Metric.closedBall (0 : RayCoordinates l k) R) := convex_closedBall _ _
  obtain ⟨K, hK⟩ := (contDiff_rayAmplitude (l := l) (k := k) α γ).contDiffOn.exists_lipschitzOnWith
    one_ne_zero hs (isCompact_closedBall _ _)
  refine ⟨K, K.coe_nonneg, fun v hv => ?_⟩
  have hv' : v ∈ Metric.closedBall (0 : RayCoordinates l k) R := by simpa [Metric.mem_closedBall] using hv
  have h0 : (0 : RayCoordinates l k) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hR
  simpa only [dist_eq_norm, sub_zero] using hK.dist_le_mul v hv' 0 h0

/-- Product of the two orthant measures from the rescaled vertical rays. -/
def rayMeasure (l k : ℕ) : Measure (RayCoordinates l k) :=
  ((laguerreProductVolume l).restrict (positiveOrthant l)).prod
    ((laguerreProductVolume k).restrict (positiveOrthant k))

/-- Product of the two decaying Laguerre cluster weights after rescaling. -/
def rayWeight {l k : ℕ} (α γ : ℝ) (v : RayCoordinates l k) : ℂ :=
  ((laguerreWeight α γ v.1 * laguerreWeight α γ v.2 : ℝ):ℂ)

/-- The actual local ray integral to which the oscillatory cube must be reduced. -/
def rotatedRayIntegral {l k : ℕ} (α γ R x : ℝ) : ℂ :=
  EndpointLaplace.scaledIntegral (μ := rayMeasure l k) id (rayWeight α γ) (rayAmplitude α γ) R x

/-- After the two-ray reduction the local error is little-o of every envelope
with power less than one. The limiting factor is the product of endpoint masses. -/
theorem rotatedRayIntegral_isLittleO {l k : ℕ} {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ)
    (hγ2 : γ ≤ 2) {R p : ℝ} (hR : 0 < R) (hp : p < 1) :
    (fun x => rotatedRayIntegral (l := l) (k := k) α γ R x -
      (((∫ u in positiveOrthant l, laguerreWeight α γ u ∂laguerreProductVolume l) *
      (∫ u in positiveOrthant k, laguerreWeight α γ u ∂laguerreProductVolume k) : ℝ):ℂ))
      =o[atTop] (fun x : ℝ => x^(-p)) := by
  have hint (n : ℕ) : IntegrableOn (laguerreWeight (n := n) α γ) (positiveOrthant n)
      (laguerreProductVolume n) := by
    simpa only [pow_zero, one_mul] using integrableOn_laguerreNormWeight (n := n) hα hγ hγ2 0
  have hnorm (n : ℕ) : IntegrableOn (fun u : Fin n → ℝ => ‖u‖*laguerreWeight α γ u)
      (positiveOrthant n) (laguerreProductVolume n) := by
    simpa only [pow_one] using integrableOn_laguerreNormWeight (n := n) hα hγ hγ2 1
  have hW : Integrable (rayWeight (l := l) (k := k) α γ) (rayMeasure l k) := by
    exact ((hint l).mul_prod (hint k)).ofReal
  have hU (n : ℕ) : IntegrableOn (fun u : Fin n → ℝ => ‖u‖*‖laguerreWeight α γ u‖)
      (positiveOrthant n) (laguerreProductVolume n) := by
    change Integrable _ ((laguerreProductVolume n).restrict (positiveOrthant n))
    simpa only [norm_mul, Real.norm_of_nonneg (norm_nonneg _)] using (hnorm n).norm
  have hMom : Integrable (fun v : RayCoordinates l k => ‖v‖*‖rayWeight α γ v‖) (rayMeasure l k) := by
    have h₁ := (hU l).mul_prod (hint k).norm
    have h₂ := (hint l).norm.mul_prod (hU k)
    refine (h₁.add h₂).mono' ?_ (ae_of_all _ fun v => ?_)
    · exact (measurable_id.norm.aestronglyMeasurable.mul hW.norm.aestronglyMeasurable)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), rayWeight,
      Complex.norm_real, norm_mul, Prod.norm_def]
    rw [mul_assoc, ← mul_assoc (‖laguerreWeight α γ v.1‖),
      mul_comm (‖laguerreWeight α γ v.1‖) (‖v.2‖), mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))) (by positivity)
  obtain ⟨K, hK, hLip⟩ := rayAmplitude_norm_sub_le (l := l) (k := k) α γ R hR.le
  have h := EndpointLaplace.scaledIntegral_error_isLittleO (μ := rayMeasure l k)
    id (rayWeight α γ) (rayAmplitude α γ) R K p measurable_id hW
    (contDiff_rayAmplitude α γ).continuous.measurable hMom hR hK hp hLip
  have hmass : (∫ v, rayWeight α γ v ∂rayMeasure l k) =
      (((∫ u in positiveOrthant l, laguerreWeight α γ u ∂laguerreProductVolume l) *
      (∫ u in positiveOrthant k, laguerreWeight α γ u ∂laguerreProductVolume k) : ℝ):ℂ) := by
    unfold rayWeight rayMeasure
    let (n : ℕ) : SigmaFinite ((laguerreProductVolume n).restrict (positiveOrthant n)) := by
      unfold laguerreProductVolume
      infer_instance
    rw [integral_complex_ofReal, integral_prod_mul]
  simpa only [rotatedRayIntegral, rayAmplitude_zero, one_mul, hmass] using h

end SineBetaBKT.Selberg.Corners
