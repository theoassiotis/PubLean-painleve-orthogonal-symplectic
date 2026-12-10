module

public import PainleveOrthogonalSymplectic.RHCircleSpectralEvaluation
import all PainleveOrthogonalSymplectic.CircleCauchy
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Off-diagonal clockwise Cauchy interactions between separated circles. -/

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology ENNReal
open private circleKernelCLM circleKernelCLM_apply_apply norm_circleKernelLinear_le circleKernelLinear
  from PainleveOrthogonalSymplectic.CircleCauchy

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]
local notation "μ" => (@AddCircle.haarAddCircle T _)

/-- The separation between the source and target circles controls every
pointwise denominator of the off-diagonal Cauchy kernel. -/
theorem norm_circleInteraction_denominator_ge {R ρ : ℝ} (hR : 0 < R) (d : ℂ)
    (x y : AddCircle T) :
    ‖d‖ - R - |ρ| ≤ ‖circleRadialPoint R y - (d + circleRadialPoint ρ x)‖ := by
  let s := circleRadialPoint R y
  let t := circleRadialPoint ρ x
  have hs : ‖s‖ = R := by dsimp [s]; rw [norm_circleRadialPoint, abs_of_pos hR]
  have ht : ‖t‖ = |ρ| := norm_circleRadialPoint ρ x
  have he : d = s - (s - (d + t)) - t := by ring
  have hn : ‖d‖ ≤ ‖s‖ + ‖s - (d + t)‖ + ‖t‖ := by
    calc
      _ = ‖s - (s - (d + t)) - t‖ := congrArg norm he
      _ ≤ ‖s - (s - (d + t))‖ + ‖t‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
  rw [hs, ht] at hn
  dsimp [s, t] at hn
  linarith

/-- Every point of a separated target circle lies outside the source circle. -/
theorem norm_circleInteraction_target_gt {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (x : AddCircle T) :
    R < ‖d + circleRadialPoint ρ x‖ := by
  have h := norm_sub_norm_le d (-circleRadialPoint ρ x)
  rw [norm_neg, norm_circleRadialPoint, sub_neg_eq_add] at h
  linarith

private def circleInteractionKernel {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) : C(AddCircle T × AddCircle T, ℂ) where
  toFun p := -(circleRadialPoint R p.1 / (circleRadialPoint R p.1 - (d + circleRadialPoint ρ p.2)))
  continuous_toFun := by
    apply Continuous.neg
    apply Continuous.div
    · exact (continuous_circleRadialPoint R).comp continuous_fst
    · exact ((continuous_circleRadialPoint R).comp continuous_fst).sub
        (continuous_const.add ((continuous_circleRadialPoint ρ).comp continuous_snd))
    · intro p
      apply sub_ne_zero.mpr
      intro he
      have hn := congrArg norm he
      rw [norm_circleRadialPoint, abs_of_pos hR] at hn
      exact (norm_circleInteraction_target_gt hR hSep p.2).ne hn

private theorem norm_circleInteractionKernel_le {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) :
    ‖circleInteractionKernel (T := T) hR hSep‖ ≤ R / (‖d‖ - R - |ρ|) := by
  have hδ : 0 < ‖d‖ - R - |ρ| := by linarith
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  change ‖-(circleRadialPoint R p.1 / (circleRadialPoint R p.1 - (d + circleRadialPoint ρ p.2)))‖ ≤ _
  rw [norm_neg, norm_div, norm_circleRadialPoint, abs_of_pos hR]
  exact div_le_div_of_nonneg_left hR.le hδ (norm_circleInteraction_denominator_ge hR d p.2 p.1)

private theorem norm_circleKernelCLM_le (K : C(AddCircle T × AddCircle T, ℂ)) :
    ‖circleKernelCLM K‖ ≤ ‖K‖ := by
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- The bounded `L²` boundary interaction of a source circle of radius `R`
with a target of radius `ρ` whose center is displaced by `d`. The map is zero
outside the stated separation domain. -/
@[no_expose] def circleOffDiagonalCauchyCLM (T : ℝ) [Fact (0 < T)] (R ρ : ℝ) (d : ℂ) :
    CircleL2 T →L[ℂ] CircleL2 T :=
  if h : 0 < R ∧ R + |ρ| < ‖d‖ then
    (ContinuousMap.toLp 2 (@AddCircle.haarAddCircle T _) ℂ).comp (circleKernelCLM (circleInteractionKernel (T := T) h.1 h.2))
  else 0

/-- Exact normalized-Haar formula for the off-diagonal interaction. -/
theorem coeFn_circleOffDiagonalCauchyCLM {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (f : CircleL2 T) :
    circleOffDiagonalCauchyCLM T R ρ d f =ᵐ[μ] fun x =>
      ∫ y : AddCircle T, f y * -(circleRadialPoint R y /
        (circleRadialPoint R y - (d + circleRadialPoint ρ x))) ∂μ := by
  rw [circleOffDiagonalCauchyCLM, dite_eq_left ⟨hR, hSep⟩, ContinuousLinearMap.comp_apply]
  have h := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ
    (circleKernelCLM (circleInteractionKernel (T := T) hR hSep) f)
  filter_upwards [h] with x hx
  rw [hx, circleKernelCLM_apply_apply]
  rfl

/-- The interaction is the actual spectral Cauchy evaluation on the target circle. -/
theorem coeFn_circleOffDiagonalCauchyCLM_eq_evaluation {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (f : CircleL2 T) :
    circleOffDiagonalCauchyCLM T R ρ d f =ᵐ[μ]
      fun x => circleCauchyEvaluationCLM T R (d + circleRadialPoint ρ x) f := by
  filter_upwards [coeFn_circleOffDiagonalCauchyCLM hR hSep f] with x hx
  rw [circleCauchyEvaluationCLM_apply hR (norm_circleInteraction_target_gt hR hSep x).ne']
  exact hx

/-- Off-diagonal interaction agrees with the literal contour transform of
any physical representative of the source density. -/
theorem coeFn_circleOffDiagonalCauchyCLM_eq_contour {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (f : CircleL2 T) (g : ℂ → ℂ)
    (hg : f =ᵐ[μ] fun y => g (circleRadialPoint R y)) :
    circleOffDiagonalCauchyCLM T R ρ d f =ᵐ[μ]
      fun x => clockwiseCircleTransform R g (d + circleRadialPoint ρ x) := by
  filter_upwards [coeFn_circleOffDiagonalCauchyCLM_eq_evaluation hR hSep f] with x hx
  rw [hx, circleCauchyEvaluationCLM_eq_contour hR
    (norm_circleInteraction_target_gt hR hSep x).ne' f g hg]

/-- Uniform off-diagonal operator bound in terms of the positive distance
between the two circles. -/
theorem norm_circleOffDiagonalCauchyCLM_le {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) :
    ‖circleOffDiagonalCauchyCLM T R ρ d‖ ≤ R / (‖d‖ - R - |ρ|) := by
  rw [circleOffDiagonalCauchyCLM, dite_eq_left ⟨hR, hSep⟩]
  calc
    _ ≤ ‖ContinuousMap.toLp 2 μ ℂ‖ * ‖circleKernelCLM (circleInteractionKernel (T := T) hR hSep)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (R / (‖d‖ - R - |ρ|)) := mul_le_mul
      (by simpa [measureUnivNNReal] using ContinuousMap.toLp_norm_le (p := 2) (𝕜 := ℂ) (E := ℂ) μ)
      ((norm_circleKernelCLM_le _).trans (norm_circleInteractionKernel_le hR hSep)) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Continuous boundary representative of the off-diagonal interaction. -/
@[no_expose] def circleOffDiagonalContinuousCLM (T : ℝ) [Fact (0 < T)] (R ρ : ℝ) (d : ℂ) :
    CircleL2 T →L[ℂ] C(AddCircle T, ℂ) :=
  if h : 0 < R ∧ R + |ρ| < ‖d‖ then circleKernelCLM (circleInteractionKernel (T := T) h.1 h.2)
  else 0

theorem circleOffDiagonalContinuousCLM_apply {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (f : CircleL2 T) (x : AddCircle T) :
    circleOffDiagonalContinuousCLM T R ρ d f x =
      circleCauchyEvaluationCLM T R (d + circleRadialPoint ρ x) f := by
  rw [circleOffDiagonalContinuousCLM, dite_eq_left ⟨hR, hSep⟩, circleKernelCLM_apply_apply,
    circleCauchyEvaluationCLM_apply hR (norm_circleInteraction_target_gt hR hSep x).ne']
  rfl

theorem circleOffDiagonalCauchyCLM_eq_toLp {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) :
    circleOffDiagonalCauchyCLM T R ρ d =
      (ContinuousMap.toLp 2 μ ℂ).comp (circleOffDiagonalContinuousCLM T R ρ d) := by
  simp [circleOffDiagonalCauchyCLM, circleOffDiagonalContinuousCLM, hR, hSep]

/-- The off-diagonal boundary representative depends continuously on the
target radius in the uniform norm while the circles remain separated. -/
theorem continuous_circleOffDiagonalContinuousCLM {R : ℝ} (hR : 0 < R) (d : ℂ) (f : CircleL2 T) :
    Continuous (fun ρ : {ρ : ℝ | R + |ρ| < ‖d‖} => circleOffDiagonalContinuousCLM T R ρ d f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let S := {ρ : ℝ | R + |ρ| < ‖d‖}
  have hRad : Continuous (fun p : S × AddCircle T => circleRadialPoint (p.1 : ℝ) p.2) := by
    change Continuous (fun p : S × AddCircle T => ((p.1 : ℝ) : ℂ) * fourier 1 p.2)
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((fourier (T := T) 1).continuous.comp continuous_snd)
  have hPoint : Continuous (fun p : S × AddCircle T => d + circleRadialPoint (p.1 : ℝ) p.2) :=
    continuous_const.add hRad
  have hCont := (analyticOnNhd_circleCauchyEvaluationCLM hR f).continuousOn.comp_continuous hPoint
    (fun p => by
      simp only [mem_compl_iff, mem_sphere_zero_iff_norm]
      exact (norm_circleInteraction_target_gt hR p.1.property p.2).ne')
  apply hCont.congr
  intro p
  exact (circleOffDiagonalContinuousCLM_apply hR p.1.property f p.2).symm

/-- Strong `L²` continuity in the target radius: off-diagonal interactions
have the same boundary value from either radial side. -/
theorem continuousAt_circleOffDiagonalCauchyCLM {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (f : CircleL2 T) :
    ContinuousAt (fun r : ℝ => circleOffDiagonalCauchyCLM T R r d f) ρ := by
  let S := {r : ℝ | R + |r| < ‖d‖}
  have hOpen : IsOpen S := isOpen_lt (continuous_const.add continuous_abs) continuous_const
  have hCont : Continuous (fun r : S => circleOffDiagonalCauchyCLM T R r d f) := by
    have hh := (ContinuousMap.toLp 2 μ ℂ).continuous.comp
      (continuous_circleOffDiagonalContinuousCLM hR d f)
    apply hh.congr
    intro r
    exact (congrArg (fun A : CircleL2 T →L[ℂ] CircleL2 T => A f)
      (circleOffDiagonalCauchyCLM_eq_toLp hR r.property)).symm
  exact (continuousOn_iff_continuous_domRestrict.mpr hCont).continuousAt (hOpen.mem_nhds hSep)

/-- Both radial approaches converge strongly to the same actual interaction. -/
theorem tendsto_circleOffDiagonalCauchyCLM_both_sides {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (f : CircleL2 T) :
    Tendsto (fun r : ℝ => circleOffDiagonalCauchyCLM T R r d f) (𝓝[<] ρ)
      (𝓝 (circleOffDiagonalCauchyCLM T R ρ d f)) ∧
    Tendsto (fun r : ℝ => circleOffDiagonalCauchyCLM T R r d f) (𝓝[>] ρ)
      (𝓝 (circleOffDiagonalCauchyCLM T R ρ d f)) := by
  have h := continuousAt_circleOffDiagonalCauchyCLM hR hSep f
  exact ⟨h.tendsto.mono_left inf_le_left, h.tendsto.mono_left inf_le_left⟩

section Matrix
variable {ι : Type*} [Fintype ι]

/-- Entrywise off-diagonal interaction on matrix circle `L²`. -/
def matrixCircleOffDiagonalCauchyCLM (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)]
    (R ρ : ℝ) (d : ℂ) : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T :=
  ContinuousLinearMap.piMap fun _i => ContinuousLinearMap.piMap fun _j => circleOffDiagonalCauchyCLM T R ρ d

@[simp] theorem matrixCircleOffDiagonalCauchyCLM_apply (R ρ : ℝ) (d : ℂ)
    (f : MatrixCircleL2 ι T) (i j : ι) :
    matrixCircleOffDiagonalCauchyCLM ι T R ρ d f i j = circleOffDiagonalCauchyCLM T R ρ d (f i j) := rfl

/-- Entrywise physical evaluation formula for the matrix interaction. -/
theorem coeFn_matrixCircleOffDiagonalCauchyCLM_eq_evaluation {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (f : MatrixCircleL2 ι T) (i j : ι) :
    matrixCircleOffDiagonalCauchyCLM ι T R ρ d f i j =ᵐ[μ]
      fun x => circleCauchyEvaluationCLM T R (d + circleRadialPoint ρ x) (f i j) :=
  coeFn_circleOffDiagonalCauchyCLM_eq_evaluation hR hSep (f i j)

/-- For the `2×2` RH matrix, the boundary map is the translated actual
matrix spectral evaluation, entry by entry. -/
theorem coeFn_matrixCircleOffDiagonalCauchyCLM_eq_rhEvaluation {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (f : MatrixCircleL2 (Fin 2) T) (i j : Fin 2) :
    matrixCircleOffDiagonalCauchyCLM (Fin 2) T R ρ d f i j =ᵐ[μ]
      fun x => rhCircleCauchyEvaluationCLM T R (d + circleRadialPoint ρ x) f i j := by
  simpa only [rhCircleCauchyEvaluationCLM_apply] using
    coeFn_matrixCircleOffDiagonalCauchyCLM_eq_evaluation hR hSep f i j

/-- The matrix interaction has the same maximum-entry norm bound. -/
theorem norm_matrixCircleOffDiagonalCauchyCLM_le {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) :
    ‖matrixCircleOffDiagonalCauchyCLM ι T R ρ d‖ ≤ R / (‖d‖ - R - |ρ|) := by
  have hδ : 0 < ‖d‖ - R - |ρ| := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  exact ((circleOffDiagonalCauchyCLM T R ρ d).le_opNorm (f i j)).trans
    (mul_le_mul (norm_circleOffDiagonalCauchyCLM_le hR hSep)
      ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) (norm_nonneg _) (by positivity))

/-- Matrix off-diagonal interactions are strongly continuous in target radius. -/
theorem continuousAt_matrixCircleOffDiagonalCauchyCLM {R ρ : ℝ} (hR : 0 < R) {d : ℂ}
    (hSep : R + |ρ| < ‖d‖) (f : MatrixCircleL2 ι T) :
    ContinuousAt (fun r : ℝ => matrixCircleOffDiagonalCauchyCLM ι T R r d f) ρ := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact continuousAt_circleOffDiagonalCauchyCLM hR hSep (f i j)

/-- For equal small circles around `0` and `1`, both interactions have norm
at most `r/(1-2r)`. -/
theorem norm_matrixCircleOffDiagonalCauchyCLM_zero_one_le {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    ‖matrixCircleOffDiagonalCauchyCLM ι T r r (1 : ℂ)‖ ≤ r / (1 - 2*r) ∧
    ‖matrixCircleOffDiagonalCauchyCLM ι T r r (-1 : ℂ)‖ ≤ r / (1 - 2*r) := by
  have hSep : r + |r| < ‖(1 : ℂ)‖ := by rw [abs_of_pos hr, norm_one]; linarith
  have hSep' : r + |r| < ‖(-1 : ℂ)‖ := by simpa only [norm_neg, norm_one] using hSep
  constructor
  · simpa only [norm_one, abs_of_pos hr, sub_sub, two_mul] using
      norm_matrixCircleOffDiagonalCauchyCLM_le (ι := ι) hr hSep
  · simpa only [norm_neg, norm_one, abs_of_pos hr, sub_sub, two_mul] using
      norm_matrixCircleOffDiagonalCauchyCLM_le (ι := ι) hr hSep'

/-- Data on the two clockwise circles centered at `0` and `1`, respectively. -/
abbrev TwoCircleL2 (ι : Type*) (T : ℝ) [Fact (0 < T)] := MatrixCircleL2 ι T × MatrixCircleL2 ι T

/-- Exterior boundary operator on the disjoint two-circle contour. -/
def twoCircleCauchyPlus (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)] (r : ℝ) :
    TwoCircleL2 ι T →L[ℂ] TwoCircleL2 ι T :=
  let fst := ContinuousLinearMap.fst ℂ (MatrixCircleL2 ι T) (MatrixCircleL2 ι T)
  let snd := ContinuousLinearMap.snd ℂ (MatrixCircleL2 ι T) (MatrixCircleL2 ι T)
  ((matrixCircleCauchyPlus ι T).comp fst +
    (matrixCircleOffDiagonalCauchyCLM ι T r r (-1)).comp snd).prod
  ((matrixCircleOffDiagonalCauchyCLM ι T r r 1).comp fst + (matrixCircleCauchyPlus ι T).comp snd)

/-- Interior boundary operator on the disjoint two-circle contour. -/
def twoCircleCauchyMinus (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)] (r : ℝ) :
    TwoCircleL2 ι T →L[ℂ] TwoCircleL2 ι T :=
  let fst := ContinuousLinearMap.fst ℂ (MatrixCircleL2 ι T) (MatrixCircleL2 ι T)
  let snd := ContinuousLinearMap.snd ℂ (MatrixCircleL2 ι T) (MatrixCircleL2 ι T)
  ((matrixCircleCauchyMinus ι T).comp fst +
    (matrixCircleOffDiagonalCauchyCLM ι T r r (-1)).comp snd).prod
  ((matrixCircleOffDiagonalCauchyCLM ι T r r 1).comp fst + (matrixCircleCauchyMinus ι T).comp snd)

/-- Exact clockwise Plemelj identity on the two-circle contour; off-diagonal
interactions cancel because they have the same value on both sides. -/
theorem twoCircleCauchyPlus_sub_twoCircleCauchyMinus (r : ℝ) :
    twoCircleCauchyPlus ι T r - twoCircleCauchyMinus ι T r =
      ContinuousLinearMap.id ℂ (TwoCircleL2 ι T) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Prod.ext
  · change matrixCircleCauchyPlus ι T f.1 + _ - (matrixCircleCauchyMinus ι T f.1 + _) = f.1
    have h := congrArg (fun A : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T => A f.1)
      (matrixCircleCauchyPlus_sub_matrixCircleCauchyMinus (ι := ι) (T := T))
    change matrixCircleCauchyPlus ι T f.1 - matrixCircleCauchyMinus ι T f.1 = f.1 at h
    simpa only [add_sub_add_right_eq_sub] using h
  · change _ + matrixCircleCauchyPlus ι T f.2 - (_ + matrixCircleCauchyMinus ι T f.2) = f.2
    have h := congrArg (fun A : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T => A f.2)
      (matrixCircleCauchyPlus_sub_matrixCircleCauchyMinus (ι := ι) (T := T))
    change matrixCircleCauchyPlus ι T f.2 - matrixCircleCauchyMinus ι T f.2 = f.2 at h
    simpa only [add_sub_add_left_eq_sub] using h

/-- Actual radial transform on both target circles, before taking traces. -/
def twoCircleCauchyAtRadius (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)] (r ρ : ℝ) :
    TwoCircleL2 ι T →L[ℂ] TwoCircleL2 ι T :=
  let fst := ContinuousLinearMap.fst ℂ (MatrixCircleL2 ι T) (MatrixCircleL2 ι T)
  let snd := ContinuousLinearMap.snd ℂ (MatrixCircleL2 ι T) (MatrixCircleL2 ι T)
  ((matrixCircleCauchyAtRadius ι T r ρ).comp fst +
    (matrixCircleOffDiagonalCauchyCLM ι T r ρ (-1)).comp snd).prod
  ((matrixCircleOffDiagonalCauchyCLM ι T r ρ 1).comp fst + (matrixCircleCauchyAtRadius ι T r ρ).comp snd)

/-- Strong exterior radial trace on both clockwise circles. -/
theorem tendsto_twoCircleCauchyAtRadius_plus {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (f : TwoCircleL2 ι T) :
    Tendsto (fun ρ => twoCircleCauchyAtRadius ι T r ρ f) (𝓝[>] r) (𝓝 (twoCircleCauchyPlus ι T r f)) := by
  have hSep : r + |r| < ‖(1 : ℂ)‖ := by rw [abs_of_pos hr, norm_one]; linarith
  have hSep' : r + |r| < ‖(-1 : ℂ)‖ := by simpa only [norm_neg, norm_one] using hSep
  have h0 := (continuousAt_matrixCircleOffDiagonalCauchyCLM hr hSep' f.2).tendsto.mono_left
    (show 𝓝[>] r ≤ 𝓝 r from inf_le_left)
  have h1 := (continuousAt_matrixCircleOffDiagonalCauchyCLM hr hSep f.1).tendsto.mono_left
    (show 𝓝[>] r ≤ 𝓝 r from inf_le_left)
  exact ((tendsto_matrixCircleCauchyAtRadius_plus hr f.1).add h0).prodMk_nhds
    (h1.add (tendsto_matrixCircleCauchyAtRadius_plus hr f.2))

/-- Strong interior radial trace on both clockwise circles. -/
theorem tendsto_twoCircleCauchyAtRadius_minus {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (f : TwoCircleL2 ι T) :
    Tendsto (fun ρ => twoCircleCauchyAtRadius ι T r ρ f) (𝓝[<] r) (𝓝 (twoCircleCauchyMinus ι T r f)) := by
  have hSep : r + |r| < ‖(1 : ℂ)‖ := by rw [abs_of_pos hr, norm_one]; linarith
  have hSep' : r + |r| < ‖(-1 : ℂ)‖ := by simpa only [norm_neg, norm_one] using hSep
  have h0 := (continuousAt_matrixCircleOffDiagonalCauchyCLM hr hSep' f.2).tendsto.mono_left
    (show 𝓝[<] r ≤ 𝓝 r from inf_le_left)
  have h1 := (continuousAt_matrixCircleOffDiagonalCauchyCLM hr hSep f.1).tendsto.mono_left
    (show 𝓝[<] r ≤ 𝓝 r from inf_le_left)
  exact ((tendsto_matrixCircleCauchyAtRadius_minus hr f.1).add h0).prodMk_nhds
    (h1.add (tendsto_matrixCircleCauchyAtRadius_minus hr f.2))

end Matrix

end PainleveOrthogonalSymplectic
