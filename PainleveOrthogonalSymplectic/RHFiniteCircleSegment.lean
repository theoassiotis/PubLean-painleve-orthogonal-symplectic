module

public import PainleveOrthogonalSymplectic.RHCauchyCrossRay
import all PainleveOrthogonalSymplectic.RHCauchyCrossRay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Transverse circle–straight-segment geometry and Cauchy kernel estimates. -/
open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal ComplexConjugate
open private integrableOn_and_integral_weighted_le lintegral_weighted_norm_le
  schur_lintegral_sq_le eLpNorm_two_eq_crossRay_lintegral
  measurable_enorm_of_stronglyMeasurable from PainleveOrthogonalSymplectic.RHCauchyCrossRay

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The outward normal component controls distance from the outgoing line
to every point of the circle. -/
theorem circleSegment_normal_separation {R s : ℝ} {n u z : ℂ}
    (hn : ‖n‖ = 1) (hz : ‖z‖ = R) :
    (conj n * u).re * s ≤ ‖(R : ℂ) * n + (s : ℂ) * u - z‖ := by
  have hn' : conj n * n = 1 := by rw [Complex.conj_mul', hn]; norm_num
  have hq : conj n * ((R : ℂ) * n + (s : ℂ) * u - z) =
      (R : ℂ) + (s : ℂ) * (conj n * u) - conj n * z := by
    calc
      _ = (R : ℂ) * (conj n * n) + (s : ℂ) * (conj n * u) - conj n * z := by ring
      _ = _ := by rw [hn', mul_one]
  have hproj := Complex.re_le_norm (conj n * ((R : ℂ) * n + (s : ℂ) * u - z))
  rw [hq, sub_re, add_re, Complex.ofReal_re, mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hproj
  have hzproj : (conj n * z).re ≤ R := by
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_conj, hn, hz, one_mul])
  have hnorm : ‖conj n * ((R : ℂ) * n + (s : ℂ) * u - z)‖ =
      ‖(R : ℂ) * n + (s : ℂ) * u - z‖ := by rw [norm_mul, norm_conj, hn, one_mul]
  rw [← hq, hnorm] at hproj
  linarith

/-- Uniform transverse separation in the sum of the segment parameter and
the circle chord distance from the attachment point. -/
theorem circleSegment_separation {R s : ℝ} {n u z : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hz : ‖z‖ = R) (hs : 0 ≤ s)
    (ha : 0 < (conj n * u).re) :
    ((conj n * u).re / ((conj n * u).re + 2)) *
      (s + ‖(R : ℂ) * n - z‖) ≤ ‖(R : ℂ) * n + (s : ℂ) * u - z‖ := by
  let a := (conj n * u).re
  let D := ‖(R : ℂ) * n + (s : ℂ) * u - z‖
  have hNormal : a * s ≤ D := circleSegment_normal_separation hn hz
  have hTri : ‖(R : ℂ) * n - z‖ ≤ D + s := by
    have he : (R : ℂ) * n - z = ((R : ℂ) * n + (s : ℂ) * u - z) - (s : ℂ) * u := by ring
    rw [he]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, hu, mul_one])
  have hSum : a * (s + ‖(R : ℂ) * n - z‖) ≤ D * (a + 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hTri ha.le]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr hSum

/-- The circle chord dominates physical angle on the principal half-turn. -/
theorem circle_chord_ge_angle {R θ : ℝ} (hR : 0 ≤ R) {n : ℂ} (hn : ‖n‖ = 1)
    (hθ : |θ| ≤ Real.pi) :
    (2 * R / Real.pi) * |θ| ≤
      ‖(R : ℂ) * n - (R : ℂ) * n * Complex.exp (I * (θ : ℂ))‖ := by
  have hsin := Real.mul_abs_le_abs_sin (x := θ / 2) (by rw [abs_div]; norm_num; linarith)
  have hbase : (2 / Real.pi) * |θ| ≤ ‖Complex.exp (I * (θ : ℂ)) - 1‖ := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    simp only [Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
    rw [abs_div, Nat.abs_ofNat] at hsin
    nlinarith
  have he : (R : ℂ) * n - (R : ℂ) * n * Complex.exp (I * (θ : ℂ)) =
      -((R : ℂ) * n * (Complex.exp (I * (θ : ℂ)) - 1)) := by ring
  rw [he, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, hn, mul_one]
  exact (mul_le_mul_of_nonneg_left hbase hR).trans_eq' (by ring)

/-- At a strictly outgoing transverse attachment, the Cauchy denominator
controls segment distance plus angular distance. -/
theorem circleSegment_separation_angle {R s θ : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hs : 0 ≤ s) (hθ : |θ| ≤ Real.pi)
    (ha : 0 < (conj n * u).re) :
    (((conj n * u).re / ((conj n * u).re + 2)) * min 1 (2 * R / Real.pi)) *
      (s + |θ|) ≤
      ‖(R : ℂ) * n + (s : ℂ) * u - (R : ℂ) * n * Complex.exp (I * (θ : ℂ))‖ := by
  let z := (R : ℂ) * n * Complex.exp (I * (θ : ℂ))
  have hz : ‖z‖ = R := by
    dsimp [z]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, hn,
      Complex.norm_exp_I_mul_ofReal, mul_one, mul_one]
  have hSep := circleSegment_separation hn hu hz hs ha
  have hChord := circle_chord_ge_angle hR.le hn hθ
  have hmin0 : 0 ≤ min 1 (2 * R / Real.pi) := le_min (by norm_num) (by positivity)
  have hBound : min 1 (2 * R / Real.pi) * (s + |θ|) ≤ s + ‖(R : ℂ) * n - z‖ := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 (2 * R / Real.pi)) hs
    have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 (2 * R / Real.pi)) (abs_nonneg θ)
    dsimp [z] at *
    nlinarith
  calc
    _ = ((conj n * u).re / ((conj n * u).re + 2)) *
        (min 1 (2 * R / Real.pi) * (s + |θ|)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hBound (by positivity)).trans hSep

section Schur

private instance : SFinite rhPositiveRayMeasure := by
  unfold rhPositiveRayMeasure
  infer_instance

/-- Any measurable complex kernel dominated by `D/(r+s)` obeys the same
weighted Schur estimate as the previously checked cross-ray kernels. -/
theorem lintegral_sq_le_of_carleman_bound {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s))
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, (∫⁻ s, ‖K r s‖ₑ * F s ∂rhPositiveRayMeasure)^2 ∂rhPositiveRayMeasure) ≤
      (ENNReal.ofReal (4*D))^2 * ∫⁻ s, (F s)^2 ∂rhPositiveRayMeasure := by
  let W := fun r => ENNReal.ofReal (rhCrossRayWeight r)
  have hW : Measurable W := measurable_rhCrossRayWeight.ennreal_ofReal
  have hrow : ∀ᵐ r ∂rhPositiveRayMeasure,
      (∫⁻ s, ‖K r s‖ₑ * W s ∂rhPositiveRayMeasure) ≤ ENNReal.ofReal (4*D) * W r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
    have hm : Measurable (fun s => K r s) := hK.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hI, h⟩ := integrableOn_and_integral_weighted_le hm.norm hD hr
      (fun s _ => norm_nonneg _) (fun s hs => hBound r hr s hs)
    apply lintegral_weighted_norm_le (by positivity) hI
    simpa only [mul_comm D 4] using h
  have hcol : ∀ᵐ s ∂rhPositiveRayMeasure,
      (∫⁻ r, ‖K r s‖ₑ * W r ∂rhPositiveRayMeasure) ≤ ENNReal.ofReal (4*D) * W s := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
    have hm : Measurable (fun r => K r s) := hK.comp (measurable_id.prodMk measurable_const)
    obtain ⟨hI, h⟩ := integrableOn_and_integral_weighted_le hm.norm hD hs
      (fun r _ => norm_nonneg _) (fun r hr => by simpa only [add_comm s r] using hBound r hr s hs)
    apply lintegral_weighted_norm_le (by positivity) hI
    simpa only [mul_comm D 4] using h
  exact schur_lintegral_sq_le rhPositiveRayMeasure rhPositiveRayMeasure hK.enorm hW hW hF
    (fun r => (ENNReal.ofReal_pos.mpr (rhCrossRayWeight_pos r)).ne')
    (fun _ => ENNReal.ofReal_ne_top) hrow hcol

/-- Actual integral operator associated to a kernel in positive chart parameters. -/
def circleSegmentKernelIntegral (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ s, K r s * f s ∂rhPositiveRayMeasure

/-- An actual integral with the transverse `1/(r+s)` majorant is `L²`
bounded, with explicit norm constant `4D`. -/
theorem eLpNorm_circleSegmentKernelIntegral_le {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s))
    {f : ℝ → ℂ} (hf : StronglyMeasurable f) :
    eLpNorm (circleSegmentKernelIntegral K f) 2 rhPositiveRayMeasure ≤
      ENNReal.ofReal (4*D) * eLpNorm f 2 rhPositiveRayMeasure := by
  have hInt : StronglyMeasurable (circleSegmentKernelIntegral K f) :=
    (hK.stronglyMeasurable.mul (hf.comp_measurable measurable_snd)).integral_prod_right
  have h := lintegral_sq_le_of_carleman_bound hK hD hBound
    (measurable_enorm_of_stronglyMeasurable hf)
  have he : (∫⁻ r, ‖circleSegmentKernelIntegral K f r‖ₑ^2 ∂rhPositiveRayMeasure) ≤
      (ENNReal.ofReal (4*D))^2 * ∫⁻ s, ‖f s‖ₑ^2 ∂rhPositiveRayMeasure := by
    apply le_trans (lintegral_mono (fun r => pow_le_pow_left' ?_ 2)) h
    simpa only [circleSegmentKernelIntegral, enorm_mul] using
      (enorm_integral_le_lintegral_enorm (μ := rhPositiveRayMeasure) (fun s => K r s * f s))
  have hq := ENNReal.rpow_le_rpow he (show 0 ≤ 1/(2:ℝ) by norm_num)
  rw [eLpNorm_two_eq_crossRay_lintegral hf, eLpNorm_two_eq_crossRay_lintegral hInt]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul] at hq
  simpa only [show (2:ℝ)*(1/2)=1 by norm_num, ENNReal.rpow_one] using hq

/-- A Carleman-dominated measurable kernel maps `L²` data back into `L²`. -/
theorem memLp_circleSegmentKernelIntegral {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s))
    {f : ℝ → ℂ} (hf : StronglyMeasurable f) (hLp : MemLp f 2 rhPositiveRayMeasure) :
    MemLp (circleSegmentKernelIntegral K f) 2 rhPositiveRayMeasure := by
  apply memLp_iff.mpr
  exact (eLpNorm_circleSegmentKernelIntegral_le hK hD hBound hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLp.eLpNorm_lt_top)

private theorem memLp_carlemanBoundKernel {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ}
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s)) {r : ℝ} (hr : 0 < r) :
    MemLp (K r) 2 rhPositiveRayMeasure := by
  have hm : Measurable (K r) := hK.comp (measurable_const.prodMk measurable_id)
  have hpow : Integrable (fun s : ℝ => (s+r)^(-2:ℝ)) rhPositiveRayMeasure :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    ((hpow.const_mul (D^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg (add_pos hs hr).le, Real.rpow_two,
    ← div_eq_mul_inv, ← div_pow, add_comm s r]
  exact pow_le_pow_left₀ (norm_nonneg _) (hBound r hr s hs) 2

private theorem integrable_carlemanBoundIntegrand {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ}
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s)) {r : ℝ} (hr : 0 < r)
    {f : ℝ → ℂ} (hf : MemLp f 2 rhPositiveRayMeasure) :
    Integrable (fun s => K r s * f s) rhPositiveRayMeasure := by
  let _ : ENNReal.HolderTriple 2 2 1 := by simpa using NNReal.HolderConjugate.two_two.coe_ennreal
  exact memLp_one_iff_integrable.mp ((memLp_carlemanBoundKernel hK hBound hr).mul hf)

private def circleSegmentKernelToLp {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s))
    (f : Lp ℂ 2 rhPositiveRayMeasure) : Lp ℂ 2 rhPositiveRayMeasure :=
  (memLp_circleSegmentKernelIntegral hK hD hBound (Lp.stronglyMeasurable f) (Lp.memLp f)).toLp _

private theorem coeFn_circleSegmentKernelToLp {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s))
    (f : Lp ℂ 2 rhPositiveRayMeasure) :
    circleSegmentKernelToLp hK hD hBound f =ᵐ[rhPositiveRayMeasure] circleSegmentKernelIntegral K f :=
  MemLp.coeFn_toLp _

private theorem norm_circleSegmentKernelToLp_le {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s)) (f : Lp ℂ 2 rhPositiveRayMeasure) :
    ‖circleSegmentKernelToLp hK hD hBound f‖ ≤ (4*D)*‖f‖ := by
  rw [circleSegmentKernelToLp, Lp.norm_toLp, Lp.norm_def,
    ← ENNReal.toReal_ofReal (show 0 ≤ 4*D by positivity), ← ENNReal.toReal_mul]
  refine (ENNReal.toReal_le_toReal ?_ ?_).mpr
    (eLpNorm_circleSegmentKernelIntegral_le hK hD hBound (Lp.stronglyMeasurable f))
  · exact (memLp_circleSegmentKernelIntegral hK hD hBound (Lp.stronglyMeasurable f) (Lp.memLp f)).eLpNorm_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top

private def circleSegmentKernelLinear {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s)) :
    Lp ℂ 2 rhPositiveRayMeasure →ₗ[ℂ] Lp ℂ 2 rhPositiveRayMeasure where
  toFun := circleSegmentKernelToLp hK hD hBound
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coeFn_circleSegmentKernelToLp hK hD hBound (f+g),
      coeFn_circleSegmentKernelToLp hK hD hBound f, coeFn_circleSegmentKernelToLp hK hD hBound g,
      Lp.coeFn_add (circleSegmentKernelToLp hK hD hBound f) (circleSegmentKernelToLp hK hD hBound g),
      ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hfg hf hg hAdd hr
    rw [hfg, hAdd, Pi.add_apply, hf, hg]
    unfold circleSegmentKernelIntegral
    rw [← integral_add (integrable_carlemanBoundIntegrand hK hBound hr (Lp.memLp f))
      (integrable_carlemanBoundIntegrand hK hBound hr (Lp.memLp g))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with s hs
    rw [hs, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [coeFn_circleSegmentKernelToLp hK hD hBound (c • f),
      coeFn_circleSegmentKernelToLp hK hD hBound f,
      Lp.coeFn_smul c (circleSegmentKernelToLp hK hD hBound f)] with r hcf hf hSmul
    rw [RingHom.id_apply, hcf, hSmul, Pi.smul_apply, hf]
    unfold circleSegmentKernelIntegral
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with s hs
    rw [hs, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring

/-- The genuine integral operator for any measurable Carleman-dominated kernel. -/
@[no_expose] def circleSegmentKernelOperator {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s)) :
    Lp ℂ 2 rhPositiveRayMeasure →L[ℂ] Lp ℂ 2 rhPositiveRayMeasure :=
  (circleSegmentKernelLinear hK hD hBound).mkContinuous (4*D) (norm_circleSegmentKernelToLp_le hK hD hBound)

theorem coeFn_circleSegmentKernelOperator {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s)) (f : Lp ℂ 2 rhPositiveRayMeasure) :
    circleSegmentKernelOperator hK hD hBound f =ᵐ[rhPositiveRayMeasure] circleSegmentKernelIntegral K f :=
  coeFn_circleSegmentKernelToLp hK hD hBound f

theorem norm_circleSegmentKernelOperator_le {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D / (r+s)) :
    ‖circleSegmentKernelOperator hK hD hBound‖ ≤ 4*D := by
  unfold circleSegmentKernelOperator
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end Schur

/-- Explicit positive transversality constant for the angular chart. -/
def circleSegmentSeparationConstant (R : ℝ) (n u : ℂ) : ℝ :=
  ((conj n * u).re / ((conj n * u).re + 2)) * min 1 (2*R/Real.pi)

theorem circleSegmentSeparationConstant_pos {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (ha : 0 < (conj n * u).re) : 0 < circleSegmentSeparationConstant R n u := by
  unfold circleSegmentSeparationConstant
  positivity

/-- Complex position of the circle arc in a signed angular chart. -/
def circleSegmentArc (R : ℝ) (n : ℂ) (σ θ : ℝ) : ℂ :=
  (R : ℂ) * n * Complex.exp (I * ((σ*θ : ℝ) : ℂ))

/-- Outgoing unit-speed straight segment attached to the circle. -/
def circleSegmentLine (R : ℝ) (n u : ℂ) (s : ℝ) : ℂ :=
  (R : ℂ) * n + (s : ℂ) * u

/-- Circle-to-segment Cauchy kernel in one angular half-chart, with the
clockwise circle orientation and positive angular Lebesgue measure. -/
def circleToSegmentKernel (R : ℝ) (n u : ℂ) (σ L s θ : ℝ) : ℂ :=
  if θ ≤ Real.pi ∧ s ≤ L then
    -circleSegmentArc R n σ θ /
      ((2*Real.pi : ℂ) * (circleSegmentArc R n σ θ - circleSegmentLine R n u s))
  else 0

/-- Segment-to-circle Cauchy kernel for the outgoing orientation of the segment. -/
def segmentToCircleKernel (R : ℝ) (n u : ℂ) (σ L θ s : ℝ) : ℂ :=
  if θ ≤ Real.pi ∧ s ≤ L then
    u / ((2*(Real.pi : ℂ)*I) * (circleSegmentLine R n u s - circleSegmentArc R n σ θ))
  else 0

theorem measurable_circleToSegmentKernel (R : ℝ) (n u : ℂ) (σ L : ℝ) :
    Measurable (Function.uncurry (circleToSegmentKernel R n u σ L)) := by
  unfold circleToSegmentKernel circleSegmentArc circleSegmentLine
  apply Measurable.ite ((measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_le measurable_fst measurable_const))
  · fun_prop
  · exact measurable_const

theorem measurable_segmentToCircleKernel (R : ℝ) (n u : ℂ) (σ L : ℝ) :
    Measurable (Function.uncurry (segmentToCircleKernel R n u σ L)) := by
  unfold segmentToCircleKernel circleSegmentArc circleSegmentLine
  apply Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_const))
  · fun_prop
  · exact measurable_const

/-- Concrete transverse distance bound on either angular half-circle. -/
theorem circleSegment_chart_separation {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 < (conj n * u).re) {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hθπ : θ ≤ Real.pi) :
    circleSegmentSeparationConstant R n u * (s+θ) ≤
      ‖circleSegmentLine R n u s - circleSegmentArc R n σ θ‖ := by
  have hAbs : |σ*θ| = θ := by rw [abs_mul, hσ, one_mul, abs_of_pos hθ]
  have h := circleSegment_separation_angle hR hn hu hs.le (θ := σ*θ) (by simpa only [hAbs] using hθπ) ha
  simpa only [hAbs, circleSegmentSeparationConstant, circleSegmentLine, circleSegmentArc] using h

/-- The actual clockwise arc-source kernel has the Carleman majorant. -/
theorem norm_circleToSegmentKernel_le {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 < (conj n * u).re) (L : ℝ) {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    ‖circleToSegmentKernel R n u σ L s θ‖ ≤
      (R / (2*Real.pi*circleSegmentSeparationConstant R n u)) / (s+θ) := by
  have hc := circleSegmentSeparationConstant_pos hR ha
  unfold circleToSegmentKernel
  split_ifs with h
  · have hSep := circleSegment_chart_separation hR hn hu hσ ha hs hθ h.1
    have hPos : 0 < circleSegmentSeparationConstant R n u * (s+θ) := by positivity
    have hN : ‖circleSegmentArc R n σ θ‖ = R := by
      simp only [circleSegmentArc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
        hn, Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [norm_div, norm_neg, norm_mul, hN, norm_sub_rev]
    have htwo : ‖(2*Real.pi : ℂ)‖ = 2*Real.pi := by simp [Real.pi_pos.le]
    rw [htwo]
    calc
      _ ≤ R / ((2*Real.pi) * (circleSegmentSeparationConstant R n u * (s+θ))) :=
        div_le_div_of_nonneg_left hR.le (by positivity)
          (mul_le_mul_of_nonneg_left hSep (by positivity))
      _ = _ := by field_simp <;> ring
  · simp only [norm_zero]
    positivity

/-- The actual straight-source kernel has the same transverse majorant. -/
theorem norm_segmentToCircleKernel_le {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 < (conj n * u).re) (L : ℝ) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    ‖segmentToCircleKernel R n u σ L θ s‖ ≤
      (1 / (2*Real.pi*circleSegmentSeparationConstant R n u)) / (θ+s) := by
  have hc := circleSegmentSeparationConstant_pos hR ha
  unfold segmentToCircleKernel
  split_ifs with h
  · have hSep := circleSegment_chart_separation hR hn hu hσ ha hs hθ h.1
    rw [norm_div, norm_mul, hu]
    have htwo : ‖(2*(Real.pi : ℂ)*I)‖ = 2*Real.pi := by simp [Real.pi_pos.le]
    rw [htwo]
    calc
      _ ≤ 1 / ((2*Real.pi) * (circleSegmentSeparationConstant R n u * (s+θ))) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left hSep (by positivity))
      _ = _ := by field_simp <;> ring
  · simp only [norm_zero]
    positivity

/-- Actual clockwise half-circle-to-segment integral as a bounded map on
`L²` in the positive Lebesgue chart parameters. The input arc is cut off at
angle `π`; the output segment is cut off at length `L`. -/
@[no_expose] def circleToSegmentOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 < (conj n * u).re) (L : ℝ) :
    Lp ℂ 2 rhPositiveRayMeasure →L[ℂ] Lp ℂ 2 rhPositiveRayMeasure :=
  circleSegmentKernelOperator (measurable_circleToSegmentKernel R n u σ L)
    (D := R/(2*Real.pi*circleSegmentSeparationConstant R n u))
    (by have hc := circleSegmentSeparationConstant_pos hR ha; positivity)
    (fun s hs θ hθ => norm_circleToSegmentKernel_le hR hn hu hσ ha L hs hθ)

/-- Actual outgoing-segment-to-half-circle Cauchy integral, in the positive
Lebesgue chart parameters. -/
@[no_expose] def segmentToCircleOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 < (conj n * u).re) (L : ℝ) :
    Lp ℂ 2 rhPositiveRayMeasure →L[ℂ] Lp ℂ 2 rhPositiveRayMeasure :=
  circleSegmentKernelOperator (measurable_segmentToCircleKernel R n u σ L)
    (D := 1/(2*Real.pi*circleSegmentSeparationConstant R n u))
    (by have hc := circleSegmentSeparationConstant_pos hR ha; positivity)
    (fun θ hθ s hs => norm_segmentToCircleKernel_le hR hn hu hσ ha L hθ hs)

theorem coeFn_circleToSegmentOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 < (conj n * u).re) (L : ℝ) (f : Lp ℂ 2 rhPositiveRayMeasure) :
    circleToSegmentOperator hR hn hu hσ ha L f =ᵐ[rhPositiveRayMeasure]
      fun s => ∫ θ, circleToSegmentKernel R n u σ L s θ * f θ ∂rhPositiveRayMeasure := by
  unfold circleToSegmentOperator
  exact coeFn_circleSegmentKernelOperator _ _ _ _

theorem coeFn_segmentToCircleOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 < (conj n * u).re) (L : ℝ) (f : Lp ℂ 2 rhPositiveRayMeasure) :
    segmentToCircleOperator hR hn hu hσ ha L f =ᵐ[rhPositiveRayMeasure]
      fun θ => ∫ s, segmentToCircleKernel R n u σ L θ s * f s ∂rhPositiveRayMeasure := by
  unfold segmentToCircleOperator
  exact coeFn_circleSegmentKernelOperator _ _ _ _

/-- Explicit `L²` bound for the actual circle-source interaction. -/
theorem norm_circleToSegmentOperator_le {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 < (conj n * u).re) (L : ℝ) :
    ‖circleToSegmentOperator hR hn hu hσ ha L‖ ≤
      4*(R/(2*Real.pi*circleSegmentSeparationConstant R n u)) := by
  unfold circleToSegmentOperator
  exact norm_circleSegmentKernelOperator_le _ _ _

/-- Explicit `L²` bound for the actual segment-source interaction. -/
theorem norm_segmentToCircleOperator_le {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 < (conj n * u).re) (L : ℝ) :
    ‖segmentToCircleOperator hR hn hu hσ ha L‖ ≤
      4*(1/(2*Real.pi*circleSegmentSeparationConstant R n u)) := by
  unfold segmentToCircleOperator
  exact norm_circleSegmentKernelOperator_le _ _ _

end PainleveOrthogonalSymplectic
