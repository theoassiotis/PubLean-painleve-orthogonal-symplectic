module

public import PainleveOrthogonalSymplectic.CircleFourierRegularity
public import PainleveOrthogonalSymplectic.RHUnitCircleError
import all PainleveOrthogonalSymplectic.CircleCauchy
import all PainleveOrthogonalSymplectic.CircleCauchyInfinity
import all PainleveOrthogonalSymplectic.RHUnitCircleError
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The physical clockwise circle transform as a continuous linear function
of its `L²` density, at any spectral point off the circle, including zero. -/

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology ENNReal
open private circleKernelCLM circleKernelCLM_apply_apply
  integral_circleCauchyKernel_eq_circleIntegral from PainleveOrthogonalSymplectic.CircleCauchy
open private tendsto_firstCoefficient_of_remainder tendsto_transform_zero_of_firstCoefficient
  from PainleveOrthogonalSymplectic.CircleCauchyInfinity
open private norm_rhMatrix_le_twice analyticAt_of_rhMatrix_entries
  from PainleveOrthogonalSymplectic.RHUnitCircleError

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

section Scalar
variable {T : ℝ} [Fact (0 < T)]
local notation "μ" => (@AddCircle.haarAddCircle T _)

private def circleSpectralKernel {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≠ R) :
    C(AddCircle T × AddCircle T, ℂ) where
  toFun p := -(circleRadialPoint R p.1 / (circleRadialPoint R p.1 - z))
  continuous_toFun := by
    apply Continuous.neg
    apply Continuous.div
    · exact (continuous_circleRadialPoint R).comp continuous_fst
    · exact ((continuous_circleRadialPoint R).comp continuous_fst).sub continuous_const
    · intro p
      apply sub_ne_zero.mpr
      intro he
      have hn := congrArg norm he
      rw [norm_circleRadialPoint, abs_of_pos hR] at hn
      exact hz hn.symm

/-- Actual clockwise Cauchy evaluation as a bounded linear functional of
angular `L²` data. It is defined to be zero on the excluded circle. -/
@[no_expose] def circleCauchyEvaluationCLM (T : ℝ) [Fact (0 < T)] (R : ℝ) (z : ℂ) : CircleL2 T →L[ℂ] ℂ :=
  if h : 0 < R ∧ ‖z‖ ≠ R then
    (ContinuousMap.evalCLM (R := ℂ) (0 : AddCircle T)).comp
      (circleKernelCLM (circleSpectralKernel h.1 h.2))
  else 0

/-- Exact normalized-Haar kernel, with the clockwise leading minus. -/
theorem circleCauchyEvaluationCLM_apply {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≠ R)
    (f : CircleL2 T) :
    circleCauchyEvaluationCLM T R z f =
      ∫ x : AddCircle T, f x * -(circleRadialPoint R x / (circleRadialPoint R x - z)) ∂μ := by
  rw [circleCauchyEvaluationCLM, dite_eq_left ⟨hR, hz⟩, ContinuousLinearMap.comp_apply]
  exact circleKernelCLM_apply_apply _ _ _

/-- Evaluation agrees with the literal physical contour transform for any
representative of the angular `L²` density. -/
theorem circleCauchyEvaluationCLM_eq_contour {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≠ R)
    (f : CircleL2 T) (g : ℂ → ℂ)
    (hg : f =ᵐ[μ] fun x => g (circleRadialPoint R x)) :
    circleCauchyEvaluationCLM T R z f = clockwiseCircleTransform R g z := by
  rw [circleCauchyEvaluationCLM_apply hR hz]
  trans ∫ x : AddCircle T, g (circleRadialPoint R x) *
    -(circleRadialPoint R x / (circleRadialPoint R x - z)) ∂μ
  · apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  · exact integral_circleCauchyKernel_eq_circleIntegral g z

/-- For every `L²` density, Cauchy evaluation is holomorphic throughout the
full complement of the physical circle, including its center. -/
theorem analyticOnNhd_circleCauchyEvaluationCLM {R : ℝ} (hR : 0 < R) (f : CircleL2 T) :
    AnalyticOnNhd ℂ (fun z => circleCauchyEvaluationCLM T R z f) (sphere 0 R)ᶜ := by
  obtain ⟨g, hg, _, hAn, _⟩ := exists_circleCauchy_analyticInfinity hR f
  apply AnalyticOnNhd.congr isClosed_sphere.isOpen_compl hAn
  intro z hz
  have hz' : ‖z‖ ≠ R := by simpa only [mem_compl_iff, mem_sphere_zero_iff_norm] using hz
  exact (circleCauchyEvaluationCLM_eq_contour hR hz' f g (ae_of_all _ (fun x => (hg x).symm))).symm

/-- Uniform quadratic expansion, with the actual first Cauchy coefficient. -/
theorem norm_circleCauchyEvaluationCLM_remainder_le {R : ℝ} (hR : 0 < R)
    (f : CircleL2 T) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    ‖circleCauchyEvaluationCLM T R z f - z⁻¹ * circleCauchyCoefficientCLM T R f‖ ≤
      (2 * R ^ 2 / ‖z‖ ^ 2) * ‖f‖ := by
  obtain ⟨g, hg, _, _, _, _, hRem⟩ := exists_circleCauchy_analyticInfinity hR f
  have hz' : ‖z‖ ≠ R := ne_of_gt (by linarith)
  rw [circleCauchyEvaluationCLM_eq_contour hR hz' f g (ae_of_all _ (fun x => (hg x).symm))]
  exact hRem z hz

/-- At the center the clockwise evaluation is exactly minus the mean. -/
theorem circleCauchyEvaluationCLM_zero {R : ℝ} (hR : 0 < R) (f : CircleL2 T) :
    circleCauchyEvaluationCLM T R 0 f = -(∫ x : AddCircle T, f x ∂μ) := by
  rw [circleCauchyEvaluationCLM_apply hR (by simpa using hR.ne)]
  have hn (x : AddCircle T) : circleRadialPoint R x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_circleRadialPoint, abs_of_pos hR]; exact hR.ne')
  simp only [sub_zero, div_self (hn _), mul_neg_one, integral_neg]

/-- The center value is the negative zeroth Fourier coefficient. -/
theorem circleCauchyEvaluationCLM_zero_fourierCoeff {R : ℝ} (hR : 0 < R) (f : CircleL2 T) :
    circleCauchyEvaluationCLM T R 0 f = -fourierCoeff f 0 := by
  rw [circleCauchyEvaluationCLM_zero hR]
  simp [fourierCoeff]

/-- The first Cauchy coefficient is the rescaled limit of spectral evaluation. -/
theorem tendsto_circleCauchyEvaluationCLM_firstCoefficient {R : ℝ} (hR : 0 < R) (f : CircleL2 T) :
    Tendsto (fun z => z * circleCauchyEvaluationCLM T R z f) (Bornology.cobounded ℂ)
      (𝓝 (circleCauchyCoefficientCLM T R f)) := by
  apply tendsto_firstCoefficient_of_remainder hR _ _ (2 * R ^ 2 * ‖f‖)
  intro z hz
  simpa only [smul_eq_mul, div_mul_eq_mul_div] using norm_circleCauchyEvaluationCLM_remainder_le hR f hz

/-- Spectral evaluation vanishes at infinity. -/
theorem tendsto_circleCauchyEvaluationCLM_zero {R : ℝ} (hR : 0 < R) (f : CircleL2 T) :
    Tendsto (fun z => circleCauchyEvaluationCLM T R z f) (Bornology.cobounded ℂ) (𝓝 0) :=
  tendsto_transform_zero_of_firstCoefficient _ _ (tendsto_circleCauchyEvaluationCLM_firstCoefficient hR f)

/-- Spectral evaluation commutes exactly with positive-radius rescaling. -/
theorem circleCauchyEvaluationCLM_rescale {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≠ R)
    (f : CircleL2 T) :
    circleCauchyEvaluationCLM T R z f = circleCauchyEvaluationCLM T 1 (z / (R : ℂ)) f := by
  have hR₀ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hz' : ‖z / (R : ℂ)‖ ≠ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    intro he
    exact hz ((div_eq_one_iff_eq hR.ne').mp he)
  rw [circleCauchyEvaluationCLM_apply hR hz, circleCauchyEvaluationCLM_apply zero_lt_one hz']
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have hScale : circleRadialPoint (T := T) R x = (R : ℂ) * circleRadialPoint 1 x := by
    simp only [circleRadialPoint, Complex.ofReal_one, one_mul]
  dsimp only
  rw [hScale]
  congr 2
  field_simp

/-- Weighted Fourier data give the exact interior Laurent representative
of the `L²` evaluation, without any angular regularity of a time derivative. -/
theorem circleCauchyEvaluationCLM_eq_unitLaurentInterior (f : CircleL2 T)
    (hf : Summable (fun n => ‖fourierCoeff f n‖)) {z : ℂ} (hz : ‖z‖ < 1) :
    circleCauchyEvaluationCLM T 1 z f = unitLaurentInterior (fourierCoeff f) z := by
  rw [circleCauchyEvaluationCLM_eq_contour zero_lt_one hz.ne f
    (unitLaurentDensity (fourierCoeff f)) (ae_eq_unitLaurentDensity f hf)]
  exact clockwiseCircleTransform_unitLaurentDensity_inside _ hf hz

/-- Weighted Fourier data give the exact exterior Laurent representative. -/
theorem circleCauchyEvaluationCLM_eq_unitLaurentExterior (f : CircleL2 T)
    (hf : Summable (fun n => ‖fourierCoeff f n‖)) {z : ℂ} (hz : 1 < ‖z‖) :
    circleCauchyEvaluationCLM T 1 z f = unitLaurentExterior (fourierCoeff f) z := by
  rw [circleCauchyEvaluationCLM_eq_contour zero_lt_one hz.ne' f
    (unitLaurentDensity (fourierCoeff f)) (ae_eq_unitLaurentDensity f hf)]
  exact clockwiseCircleTransform_unitLaurentDensity_outside _ hf hz

/-- Exact interior Laurent formula at any positive radius, including `z=0`. -/
theorem circleCauchyEvaluationCLM_eq_rescaled_unitLaurentInterior {R : ℝ} (hR : 0 < R)
    (f : CircleL2 T) (hf : Summable (fun n => ‖fourierCoeff f n‖)) {z : ℂ} (hz : ‖z‖ < R) :
    circleCauchyEvaluationCLM T R z f = unitLaurentInterior (fourierCoeff f) (z / (R : ℂ)) := by
  rw [circleCauchyEvaluationCLM_rescale hR hz.ne]
  apply circleCauchyEvaluationCLM_eq_unitLaurentInterior f hf
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact (div_lt_one hR).mpr hz

/-- Exact exterior Laurent formula at any positive radius. -/
theorem circleCauchyEvaluationCLM_eq_rescaled_unitLaurentExterior {R : ℝ} (hR : 0 < R)
    (f : CircleL2 T) (hf : Summable (fun n => ‖fourierCoeff f n‖)) {z : ℂ} (hz : R < ‖z‖) :
    circleCauchyEvaluationCLM T R z f = unitLaurentExterior (fourierCoeff f) (z / (R : ℂ)) := by
  rw [circleCauchyEvaluationCLM_rescale hR hz.ne']
  apply circleCauchyEvaluationCLM_eq_unitLaurentExterior f hf
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact (one_lt_div hR).mpr hz

end Scalar
section Matrix
open scoped Matrix Matrix.Norms.Operator
variable {T : ℝ} [Fact (0 < T)]

private def rhCircleEntrywiseLinear (A : CircleL2 T →L[ℂ] ℂ) :
    MatrixCircleL2 (Fin 2) T →ₗ[ℂ] RHMatrix where
  toFun f i j := A (f i j)
  map_add' f g := by funext i j; exact map_add A (f i j) (g i j)
  map_smul' c f := by funext i j; exact map_smul A c (f i j)

private theorem norm_rhCircleEntrywiseLinear_le (A : CircleL2 T →L[ℂ] ℂ)
    (f : MatrixCircleL2 (Fin 2) T) :
    ‖rhCircleEntrywiseLinear A f‖ ≤ (2 * ‖A‖) * ‖f‖ := by
  refine (norm_rhMatrix_le_twice (B := ‖A‖ * ‖f‖) (by positivity) ?_).trans_eq (by ring)
  intro i j
  exact (A.le_opNorm (f i j)).trans (mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) (norm_nonneg _))

/-- Entrywise lifting of a scalar functional, using the genuine `2×2`
operator matrix norm as codomain. -/
@[no_expose] def rhCircleEntrywiseCLM (A : CircleL2 T →L[ℂ] ℂ) :
    MatrixCircleL2 (Fin 2) T →L[ℂ] RHMatrix :=
  (rhCircleEntrywiseLinear A).mkContinuous (2 * ‖A‖) (norm_rhCircleEntrywiseLinear_le A)

@[simp] theorem rhCircleEntrywiseCLM_apply (A : CircleL2 T →L[ℂ] ℂ)
    (f : MatrixCircleL2 (Fin 2) T) (i j : Fin 2) :
    rhCircleEntrywiseCLM A f i j = A (f i j) := by
  unfold rhCircleEntrywiseCLM rhCircleEntrywiseLinear
  rfl

/-- Matrix physical Cauchy evaluation, continuous in the `L²` density with
values in the operator norm on `RHMatrix`. -/
def rhCircleCauchyEvaluationCLM (T : ℝ) [Fact (0 < T)] (R : ℝ) (z : ℂ) :
    MatrixCircleL2 (Fin 2) T →L[ℂ] RHMatrix :=
  rhCircleEntrywiseCLM (circleCauchyEvaluationCLM T R z)

@[simp] theorem rhCircleCauchyEvaluationCLM_apply (R : ℝ) (z : ℂ)
    (f : MatrixCircleL2 (Fin 2) T) (i j : Fin 2) :
    rhCircleCauchyEvaluationCLM T R z f i j = circleCauchyEvaluationCLM T R z (f i j) := by
  exact rhCircleEntrywiseCLM_apply _ _ _ _

/-- First coefficient with the same operator-norm codomain as evaluation. -/
def rhCircleCauchyCoefficientCLM (T : ℝ) [Fact (0 < T)] (R : ℝ) :
    MatrixCircleL2 (Fin 2) T →L[ℂ] RHMatrix :=
  rhCircleEntrywiseCLM (circleCauchyCoefficientCLM T R)

@[simp] theorem rhCircleCauchyCoefficientCLM_apply (R : ℝ)
    (f : MatrixCircleL2 (Fin 2) T) (i j : Fin 2) :
    rhCircleCauchyCoefficientCLM T R f i j = circleCauchyCoefficientCLM T R (f i j) := by
  exact rhCircleEntrywiseCLM_apply _ _ _ _

/-- The coefficient agrees exactly with the existing entrywise first-coefficient map. -/
theorem rhCircleCauchyCoefficientCLM_eq (R : ℝ) (f : MatrixCircleL2 (Fin 2) T) :
    rhCircleCauchyCoefficientCLM T R f = matrixCircleCauchyCoefficientCLM (Fin 2) T R f := by
  funext i j
  exact rhCircleCauchyCoefficientCLM_apply _ _ _ _

/-- Matrix evaluation is holomorphic off the physical circle for arbitrary
`L²` data; angular regularity of its time derivative is unnecessary. -/
theorem analyticOnNhd_rhCircleCauchyEvaluationCLM {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 (Fin 2) T) :
    AnalyticOnNhd ℂ (fun z => rhCircleCauchyEvaluationCLM T R z f) (sphere 0 R)ᶜ := by
  intro z hz
  exact analyticAt_of_rhMatrix_entries (fun i j => analyticOnNhd_circleCauchyEvaluationCLM hR (f i j) z hz)

/-- Uniform matrix quadratic remainder in the operator norm. -/
theorem norm_rhCircleCauchyEvaluationCLM_remainder_le {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 (Fin 2) T) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    ‖rhCircleCauchyEvaluationCLM T R z f - z⁻¹ • rhCircleCauchyCoefficientCLM T R f‖ ≤
      (4 * R ^ 2 / ‖z‖ ^ 2) * ‖f‖ := by
  refine (norm_rhMatrix_le_twice (B := (2 * R ^ 2 / ‖z‖ ^ 2) * ‖f‖) (by positivity) ?_).trans_eq (by ring)
  intro i j
  exact (norm_circleCauchyEvaluationCLM_remainder_le hR (f i j) hz).trans
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) (by positivity))

/-- The actual matrix first coefficient is the rescaled spectral limit. -/
theorem tendsto_rhCircleCauchyEvaluationCLM_firstCoefficient {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 (Fin 2) T) :
    Tendsto (fun z => z • rhCircleCauchyEvaluationCLM T R z f) (Bornology.cobounded ℂ)
      (𝓝 (rhCircleCauchyCoefficientCLM T R f)) := by
  apply tendsto_firstCoefficient_of_remainder hR _ _ (4 * R ^ 2 * ‖f‖)
  intro z hz
  simpa only [div_mul_eq_mul_div] using norm_rhCircleCauchyEvaluationCLM_remainder_le hR f hz

/-- The physical matrix evaluation vanishes at infinity. -/
theorem tendsto_rhCircleCauchyEvaluationCLM_zero {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 (Fin 2) T) :
    Tendsto (fun z => rhCircleCauchyEvaluationCLM T R z f) (Bornology.cobounded ℂ) (𝓝 0) :=
  tendsto_transform_zero_of_firstCoefficient _ _ (tendsto_rhCircleCauchyEvaluationCLM_firstCoefficient hR f)

/-- The matrix evaluation is the entrywise literal clockwise contour integral. -/
theorem rhCircleCauchyEvaluationCLM_eq_contour {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≠ R)
    (f : MatrixCircleL2 (Fin 2) T) (g : Fin 2 → Fin 2 → ℂ → ℂ)
    (hg : ∀ i j, f i j =ᵐ[@AddCircle.haarAddCircle T _] fun x => g i j (circleRadialPoint R x)) :
    rhCircleCauchyEvaluationCLM T R z f = matrixClockwiseCircleTransform R g z := by
  funext i j
  exact circleCauchyEvaluationCLM_eq_contour hR hz (f i j) (g i j) (hg i j)

/-- Exact matrix center value for arbitrary `L²` densities. -/
theorem rhCircleCauchyEvaluationCLM_zero {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 (Fin 2) T) :
    rhCircleCauchyEvaluationCLM T R 0 f = fun i j => -fourierCoeff (f i j) 0 := by
  funext i j
  exact circleCauchyEvaluationCLM_zero_fourierCoeff hR (f i j)

/-- The arbitrary-density evaluation agrees exactly with the ordinary
weighted-Fourier interior matrix used in RH reconstruction, after radius scaling. -/
theorem rhCircleCauchyEvaluationCLM_eq_rescaled_unitLaurentInterior {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 (Fin 2) T)
    (hDeriv : ∀ i j, Summable (fun n : ℤ => ((n.natAbs : ℝ) * ‖fourierCoeff (f i j) n‖) ^ 2))
    {z : ℂ} (hz : ‖z‖ < R) :
    rhCircleCauchyEvaluationCLM T R z f =
      fun i j => unitLaurentInterior (fourierCoeff (f i j)) (z / (R : ℂ)) := by
  funext i j
  exact circleCauchyEvaluationCLM_eq_rescaled_unitLaurentInterior hR (f i j)
    (summable_norm_fourierCoeff_of_weighted_derivative _ (hDeriv i j)) hz

/-- The corresponding exact exterior matrix representation. -/
theorem rhCircleCauchyEvaluationCLM_eq_rescaled_unitLaurentExterior {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 (Fin 2) T)
    (hDeriv : ∀ i j, Summable (fun n : ℤ => ((n.natAbs : ℝ) * ‖fourierCoeff (f i j) n‖) ^ 2))
    {z : ℂ} (hz : R < ‖z‖) :
    rhCircleCauchyEvaluationCLM T R z f =
      fun i j => unitLaurentExterior (fourierCoeff (f i j)) (z / (R : ℂ)) := by
  funext i j
  exact circleCauchyEvaluationCLM_eq_rescaled_unitLaurentExterior hR (f i j)
    (summable_norm_fourierCoeff_of_weighted_derivative _ (hDeriv i j)) hz

/-- Specialization to the normalized unit-circle interior matrix. -/
theorem rhCircleCauchyEvaluationCLM_eq_unitLaurentInterior
    (f : MatrixCircleL2 (Fin 2) T)
    (hDeriv : ∀ i j, Summable (fun n : ℤ => ((n.natAbs : ℝ) * ‖fourierCoeff (f i j) n‖) ^ 2))
    {z : ℂ} (hz : ‖z‖ < 1) :
    rhCircleCauchyEvaluationCLM T 1 z f = fun i j => unitLaurentInterior (fourierCoeff (f i j)) z := by
  simpa only [Complex.ofReal_one, div_one] using
    rhCircleCauchyEvaluationCLM_eq_rescaled_unitLaurentInterior zero_lt_one f hDeriv hz

/-- Specialization to the normalized unit-circle exterior matrix. -/
theorem rhCircleCauchyEvaluationCLM_eq_unitLaurentExterior
    (f : MatrixCircleL2 (Fin 2) T)
    (hDeriv : ∀ i j, Summable (fun n : ℤ => ((n.natAbs : ℝ) * ‖fourierCoeff (f i j) n‖) ^ 2))
    {z : ℂ} (hz : 1 < ‖z‖) :
    rhCircleCauchyEvaluationCLM T 1 z f = fun i j => unitLaurentExterior (fourierCoeff (f i j)) z := by
  simpa only [Complex.ofReal_one, div_one] using
    rhCircleCauchyEvaluationCLM_eq_rescaled_unitLaurentExterior zero_lt_one f hDeriv hz

end Matrix
end PainleveOrthogonalSymplectic
