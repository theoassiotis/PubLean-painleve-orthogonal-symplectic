module

public import PainleveOrthogonalSymplectic.MomentMajorants
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Checked components of the half-plane Carlson argument used in the
Xu--Dai--Zhao vanishing lemma. The extended logarithmic deficit assigns
`+∞` to a zero boundary value, so real-log totalization at zero cannot hide
the Gaussian boundary obstruction. Jensen's formula, the exact boundary
Cayley Jacobian, and Fatou yield the complete special-case vanishing theorem. -/

open Filter MeasureTheory Set Real MeromorphicOn
open scoped Topology ENNReal

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- Extended logarithmic deficit below an upper bound `M`. -/
def boundaryLogDeficit (M : ℝ) (z : ℂ) : ℝ≥0∞ :=
  if z = 0 then ∞ else ENNReal.ofReal (Real.log M - Real.log ‖z‖)

/-- The boundary measure obtained from the disk Cayley map has density
proportional to `(1+y²)⁻¹`. -/
def weightedBoundaryLogDeficit (M : ℝ) (F : ℝ → ℂ) (y : ℝ) : ℝ≥0∞ :=
  boundaryLogDeficit M (F y) / ENNReal.ofReal (1 + y ^ 2)

theorem measurable_boundaryLogDeficit (M : ℝ) : Measurable (boundaryLogDeficit M) := by
  unfold boundaryLogDeficit
  exact measurable_const.ite (measurableSet_singleton 0)
    ((measurable_const.sub (Real.measurable_log.comp (continuous_norm : Continuous (fun z : ℂ => ‖z‖)).measurable)).ennreal_ofReal)

/-- The extended deficit is continuous also at a zero, where its value
tends to `+∞`. This is the zero-safe input for Fatou's lemma. -/
theorem tendsto_boundaryLogDeficit {ι : Type*} {l : Filter ι}
    {Z : ι → ℂ} {z : ℂ} (M : ℝ) (hZ : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => boundaryLogDeficit M (Z i)) l (𝓝 (boundaryLogDeficit M z)) := by
  by_cases hz : z = 0
  · rw [boundaryLogDeficit, ite_eq_left hz]
    apply ENNReal.tendsto_nhds_top_iff_nnreal.mpr
    intro n
    have hNorm : Tendsto (fun i => ‖Z i‖) l (𝓝 (0 : ℝ)) := by
      simpa only [hz, norm_zero] using hZ.norm
    have hSmall : ∀ᶠ i in l, ‖Z i‖ < Real.exp (Real.log M - ((n : ℝ) + 1)) :=
      hNorm.eventually (gt_mem_nhds (Real.exp_pos _))
    filter_upwards [hSmall] with i hi
    by_cases hZi : Z i = 0
    · simp only [boundaryLogDeficit, ite_eq_left hZi, ENNReal.coe_lt_top]
    · rw [boundaryLogDeficit, ite_eq_right hZi, ENNReal.coe_nnreal_eq]
      have hLog := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hZi)).mpr hi
      have hn : 0 ≤ (n : ℝ) := n.property
      have hpos : 0 < Real.log M - Real.log ‖Z i‖ := by linarith
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  · rw [boundaryLogDeficit, ite_eq_right hz]
    have hNe : ∀ᶠ i in l, Z i ≠ 0 := hZ.eventually (isOpen_ne.mem_nhds hz)
    have hLog : Tendsto (fun i => Real.log ‖Z i‖) l (𝓝 (Real.log ‖z‖)) :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).tendsto.comp hZ.norm
    have h : Tendsto (fun i => ENNReal.ofReal (Real.log M - Real.log ‖Z i‖)) l
        (𝓝 (ENNReal.ofReal (Real.log M - Real.log ‖z‖))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hLog)
    exact h.congr' (hNe.mono fun i hi => by simp only [boundaryLogDeficit, ite_eq_right hi])

private theorem measurable_weightedBoundaryLogDeficit {F : ℝ → ℂ}
    (M : ℝ) (hF : Measurable F) : Measurable (weightedBoundaryLogDeficit M F) :=
  ((measurable_boundaryLogDeficit M).comp hF).div
    ((measurable_const.add (measurable_id.pow_const (2 : ℕ))).ennreal_ofReal)

/-- Fatou passes a uniform logarithmic-deficit bound for interior
approximants to their boundary limit. -/
theorem weighted_boundary_log_deficit_fatou {G : ℕ → ℝ → ℂ} {F : ℝ → ℂ} (M : ℝ)
    (hG : ∀ n, Measurable (G n))
    (hLim : ∀ᵐ y : ℝ, Tendsto (fun n => G n y) atTop (𝓝 (F y))) :
    (∫⁻ y : ℝ, weightedBoundaryLogDeficit M F y) ≤
      liminf (fun n => ∫⁻ y : ℝ, weightedBoundaryLogDeficit M (G n) y) atTop := by
  have hPoint : ∀ᵐ y : ℝ, Tendsto
      (fun n => weightedBoundaryLogDeficit M (G n) y) atTop
      (𝓝 (weightedBoundaryLogDeficit M F y)) := by
    filter_upwards [hLim] with y hy
    have hDen : ENNReal.ofReal (1 + y ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 + y ^ 2)).ne'
    simpa only [weightedBoundaryLogDeficit, div_eq_mul_inv] using
      ENNReal.Tendsto.mul_const (b := (ENNReal.ofReal (1 + y ^ 2))⁻¹)
        (tendsto_boundaryLogDeficit M hy) (Or.inr (ENNReal.inv_ne_top.mpr hDen))
  calc
    _ = ∫⁻ y : ℝ, liminf (fun n => weightedBoundaryLogDeficit M (G n) y) atTop :=
      lintegral_congr_ae (hPoint.mono fun y hy => hy.liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le fun n => measurable_weightedBoundaryLogDeficit M (hG n)

/-- Gaussian norm decay gives a quadratic lower bound on the extended
logarithmic deficit, including at boundary zeros. -/
theorem boundaryLogDeficit_ge_gaussian {M C c y : ℝ} {z : ℂ}
    (hC : 0 < C) (hBound : ‖z‖ ≤ C * Real.exp (-c * y ^ 2)) :
    ENNReal.ofReal (c * y ^ 2 - (Real.log C - Real.log M)) ≤ boundaryLogDeficit M z := by
  by_cases hz : z = 0
  · simp only [boundaryLogDeficit, ite_eq_left hz, le_top]
  · rw [boundaryLogDeficit, ite_eq_right hz]
    have hLog := Real.log_le_log (norm_pos_iff.mpr hz) hBound
    rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp] at hLog
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Gaussian boundary decay forces an infinite weighted logarithmic
deficit. This is the obstruction contradicted by the Hardy/Jensen estimate
for a bounded, nonzero analytic half-plane function. -/
theorem gaussian_boundary_log_deficit_eq_top {F : ℝ → ℂ} {M C c R₀ : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (hBound : ∀ y : ℝ, R₀ ≤ |y| → ‖F y‖ ≤ C * Real.exp (-c * y ^ 2)) :
    (∫⁻ y : ℝ, weightedBoundaryLogDeficit M F y) = ∞ := by
  let A : ℝ := Real.log C - Real.log M
  let R : ℝ := max R₀ (max 1 (2 * |A| / c))
  have hTail (y : ℝ) (hy : y ∈ Ioi R) :
      ENNReal.ofReal (c / 4) ≤ weightedBoundaryLogDeficit M F y := by
    have hyR₀ : R₀ ≤ y := (le_max_left _ _).trans hy.le
    have hy₁ : 1 ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy.le
    have hyA : 2 * |A| / c ≤ y :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hy.le
    have hy₀ : 0 ≤ y := zero_le_one.trans hy₁
    have hySq : y ≤ y ^ 2 := by nlinarith [mul_nonneg hy₀ (sub_nonneg.mpr hy₁)]
    have hA : 2 * |A| ≤ c * y := by
      have h := (div_le_iff₀ hc).mp hyA
      nlinarith
    have hDef : ENNReal.ofReal ((c / 2) * y ^ 2) ≤ boundaryLogDeficit M (F y) := by
      apply le_trans (ENNReal.ofReal_le_ofReal (show (c / 2) * y ^ 2 ≤ c * y ^ 2 - A by
        nlinarith [le_abs_self A, mul_le_mul_of_nonneg_left hySq hc.le]))
      exact boundaryLogDeficit_ge_gaussian hC (hBound y (hyR₀.trans (le_abs_self y)))
    have hDen : 0 < 1 + y ^ 2 := by positivity
    have hNum : (c / 4) * (1 + y ^ 2) ≤ (c / 2) * y ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ y ^ 2 by nlinarith) hc.le]
    calc
      _ = ENNReal.ofReal ((c / 4) * (1 + y ^ 2) / (1 + y ^ 2)) := by
        congr 1
        field_simp
      _ = ENNReal.ofReal ((c / 4) * (1 + y ^ 2)) / ENNReal.ofReal (1 + y ^ 2) :=
        ENNReal.ofReal_div_of_pos hDen
      _ ≤ boundaryLogDeficit M (F y) / ENNReal.ofReal (1 + y ^ 2) :=
        ENNReal.div_le_div_right ((ENNReal.ofReal_le_ofReal hNum).trans hDef) _
      _ = _ := rfl
  have hConstant : (∫⁻ y : ℝ in Ioi R, ENNReal.ofReal (c / 4)) = ∞ := by
    simp [Real.volume_Ioi, (ENNReal.ofReal_pos.mpr (by positivity : 0 < c / 4)).ne']
  apply top_unique
  calc
    ∞ = ∫⁻ y : ℝ in Ioi R, ENNReal.ofReal (c / 4) := hConstant.symm
    _ ≤ ∫⁻ y : ℝ in Ioi R, weightedBoundaryLogDeficit M F y :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => hTail y hy)
    _ ≤ ∫⁻ y : ℝ, weightedBoundaryLogDeficit M F y :=
      lintegral_mono' Measure.restrict_le_self le_rfl

/-- Once Jensen's estimate supplies a finite uniform deficit bound, the
Gaussian boundary behavior is impossible. The analytic source of that
bound is deliberately explicit. -/
theorem gaussian_boundary_impossible_of_uniform_log_deficit
    {G : ℕ → ℝ → ℂ} {F : ℝ → ℂ} {M C c R₀ : ℝ} {B : ℝ≥0∞}
    (hC : 0 < C) (hc : 0 < c)
    (hBound : ∀ y : ℝ, R₀ ≤ |y| → ‖F y‖ ≤ C * Real.exp (-c * y ^ 2))
    (hG : ∀ n, Measurable (G n))
    (hLim : ∀ᵐ y : ℝ, Tendsto (fun n => G n y) atTop (𝓝 (F y)))
    (hB : B ≠ ∞)
    (hUniform : ∀ n, (∫⁻ y : ℝ, weightedBoundaryLogDeficit M (G n) y) ≤ B) : False := by
  have h := (weighted_boundary_log_deficit_fatou M hG hLim).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hUniform).frequently)
  rw [gaussian_boundary_log_deficit_eq_top hC hc hBound] at h
  exact hB (top_le_iff.mp h)

/-- The disk Cayley map, with its pole at the boundary point `1`. -/
def rightHalfPlaneCayley (w : ℂ) : ℂ := (1 + w) / (1 - w)

theorem rightHalfPlaneCayley_re (w : ℂ) :
    (rightHalfPlaneCayley w).re = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  simp only [rightHalfPlaneCayley, Complex.div_re, Complex.add_re, Complex.one_re,
    Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im, Complex.normSq_apply]
  ring

private theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have heq : w = 1 := (sub_eq_zero.mp h).symm
  simp only [heq, norm_one, lt_self_iff_false] at hw

/-- Cayley maps every interior disk point into the open right half-plane. -/
theorem rightHalfPlaneCayley_re_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (rightHalfPlaneCayley w).re := by
  rw [rightHalfPlaneCayley_re]
  have hnum : 0 < 1 - Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hden : 0 < Complex.normSq (1 - w) := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one hw))
  exact div_pos hnum hden

theorem analyticOnNhd_rightHalfPlaneCayley :
    AnalyticOnNhd ℂ rightHalfPlaneCayley (Metric.ball 0 1) := by
  intro w hw
  have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  exact (analyticAt_const.add analyticAt_id).div
    (analyticAt_const.sub analyticAt_id) (one_sub_ne_zero_of_norm_lt_one hw')

/-- The Cayley map centered at an arbitrary right-half-plane point. -/
def centeredHalfPlaneCayley (p w : ℂ) : ℂ :=
  (p.re : ℂ) * rightHalfPlaneCayley w + (p.im : ℂ) * Complex.I

theorem centeredHalfPlaneCayley_zero (p : ℂ) : centeredHalfPlaneCayley p 0 = p := by
  apply Complex.ext <;> simp [centeredHalfPlaneCayley, rightHalfPlaneCayley]

theorem centeredHalfPlaneCayley_re_pos {p w : ℂ} (hp : 0 < p.re) (hw : ‖w‖ < 1) :
    0 < (centeredHalfPlaneCayley p w).re := by
  simpa only [centeredHalfPlaneCayley, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, sub_self, add_zero] using
      mul_pos hp (rightHalfPlaneCayley_re_pos hw)

/-- Pullback to a disk preserves analyticity and the uniform norm bound,
and sends a chosen nonzero interior value to the center value. -/
theorem cayley_pullback_analytic_bounded {F : ℂ → ℂ} {p : ℂ} {M : ℝ}
    (hp : 0 < p.re) (hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re})
    (hBound : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M) :
    AnalyticOnNhd ℂ (fun w => F (centeredHalfPlaneCayley p w)) (Metric.ball 0 1) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F (centeredHalfPlaneCayley p w)‖ ≤ M) ∧
    F (centeredHalfPlaneCayley p 0) = F p := by
  have hMap : AnalyticOnNhd ℂ (centeredHalfPlaneCayley p) (Metric.ball 0 1) :=
    (analyticOnNhd_const.mul analyticOnNhd_rightHalfPlaneCayley).add analyticOnNhd_const
  have hMaps (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      0 < (centeredHalfPlaneCayley p w).re :=
    centeredHalfPlaneCayley_re_pos hp (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  exact ⟨hF.comp hMap hMaps, fun w hw => hBound _ (hMaps w hw),
    congrArg F (centeredHalfPlaneCayley_zero p)⟩

/-- Rational parametrization of the unit circle minus the Cayley pole. -/
def cayleyBoundaryPoint (y : ℝ) : ℂ :=
  ((y : ℂ) * Complex.I - 1) / ((y : ℂ) * Complex.I + 1)

private theorem imaginary_add_one_ne_zero (y : ℝ) : (y : ℂ) * Complex.I + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

theorem rightHalfPlaneCayley_boundaryPoint (y : ℝ) :
    rightHalfPlaneCayley (cayleyBoundaryPoint y) = (y : ℂ) * Complex.I := by
  unfold rightHalfPlaneCayley cayleyBoundaryPoint
  field_simp [imaginary_add_one_ne_zero y]
  ring

theorem norm_cayleyBoundaryPoint (y : ℝ) : ‖cayleyBoundaryPoint y‖ = 1 := by
  have hSq : Complex.normSq (cayleyBoundaryPoint y) = 1 := by
    unfold cayleyBoundaryPoint
    rw [Complex.normSq_div]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
      Complex.one_re, Complex.sub_im, Complex.mul_im, mul_one, zero_add, Complex.one_im,
      Complex.add_re, Complex.add_im, add_zero]
    have hden : (0 : ℝ) < 1 + y * y := by nlinarith [sq_nonneg y]
    field_simp
    ring
  rw [Complex.normSq_eq_norm_sq] at hSq
  nlinarith [norm_nonneg (cayleyBoundaryPoint y)]

/-- The Cayley boundary arc-length Jacobian is `2/(1+y²)`. -/
theorem hasDerivAt_cayleyBoundaryPoint (y : ℝ) :
    HasDerivAt cayleyBoundaryPoint (2 * Complex.I / ((y : ℂ) * Complex.I + 1) ^ 2) y := by
  have hI := (hasDerivAt_id y).ofReal_comp.mul_const Complex.I
  have hD := (hI.sub_const 1).div (hI.add_const 1) (imaginary_add_one_ne_zero y)
  convert hD using 1
  · rfl
  · simp only [id_eq, Complex.ofReal_one]
    field_simp
    ring

theorem norm_deriv_cayleyBoundaryPoint (y : ℝ) :
    ‖deriv cayleyBoundaryPoint y‖ = 2 / (1 + y ^ 2) := by
  rw [(hasDerivAt_cayleyBoundaryPoint y).deriv, norm_div, norm_mul, norm_pow,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
    Complex.one_re, Complex.add_im, Complex.mul_im, mul_one, zero_add, Complex.one_im,
    add_zero]
  ring

/-- Jensen gives a uniform lower bound on the circular logarithmic mean
for every disk radius, including when the analytic function has zeros. -/
theorem log_norm_center_le_circleAverage {F : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 R)) (hZero : F 0 ≠ 0) :
    Real.log ‖F 0‖ ≤ circleAverage (fun z => Real.log ‖F z‖) 0 R := by
  have hJ := AnalyticOnNhd.circleAverage_log_norm (c := 0) (R := R) hR.ne'
    (by simpa only [abs_of_pos hR] using hF) hZero
  try rw [abs_of_pos hR] at hJ
  rw [hJ]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ Metric.closedBall (0 : ℂ) R
  · by_cases hUzero : u = 0
    · subst u
      rw [hF.divisor_apply hu, (hF 0 hu).analyticOrderAt_eq_zero.mpr hZero]
      simp
    · apply mul_nonneg (by exact_mod_cast hF.divisor_nonneg u)
      apply Real.log_nonneg
      have hnpos : 0 < ‖(0 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hUzero))
      have hnle : ‖(0 : ℂ) - u‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_eq_norm'] using hu
      rw [← div_eq_mul_inv]
      exact (one_le_div hnpos).mpr hnle
  · simp [hu]

/-- The real logarithmic-deficit circular averages are uniformly bounded
by the nonzero center value. Passing this estimate to the extended deficit
requires removing the finite circle-zero set before applying Fatou. -/
theorem circleAverage_log_deficit_le {F : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 R)) (hZero : F 0 ≠ 0) :
    circleAverage (fun z => Real.log M - Real.log ‖F z‖) 0 R ≤
      Real.log M - Real.log ‖F 0‖ := by
  have hI : CircleIntegrable (fun z => Real.log ‖F z‖) 0 R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    simpa only [abs_of_pos hR] using (hF.mono Metric.sphere_subset_closedBall).meromorphicOn
  rw [circleAverage_fun_sub (circleIntegrable_const (Real.log M) 0 R) hI, circleAverage_const]
  exact sub_le_sub_left (log_norm_center_le_circleAverage hR hF hZero) _

/-- The zero-safe extended deficit satisfies the same finite Jensen
bound. Isolated circle zeros are removed only on an explicitly null set. -/
theorem circle_lintegral_boundaryLogDeficit_le {F : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (_hM : 1 ≤ M)
    (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 R)) (hZero : F 0 ≠ 0)
    (hBound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖F z‖ ≤ M) :
    (∫⁻ θ : ℝ in Ioc 0 (2 * Real.pi), boundaryLogDeficit M (F (circleMap 0 R θ))) ≤
      ENNReal.ofReal ((2 * Real.pi) * (Real.log M - Real.log ‖F 0‖)) := by
  have hNotZero : ¬ EqOn F 0 (Metric.closedBall (0 : ℂ) R) := by
    intro h
    exact hZero (h (by simpa only [Metric.mem_closedBall, dist_self] using hR.le))
  have hNZ := (hF.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_closedBall (0 : ℂ) R).isPreconnected).resolve_left hNotZero
  have hSphere : ∀ᶠ z in codiscreteWithin (Metric.sphere (0 : ℂ) |R|), F z ≠ 0 := by
    apply Filter.codiscreteWithin_mono (s := Metric.closedBall (0 : ℂ) R) ?_ hNZ
    simpa only [abs_of_pos hR] using Metric.sphere_subset_closedBall
  have hNZθ : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc 0 (2 * Real.pi)), F (circleMap 0 R θ) ≠ 0 := by
    apply ae_restrict_le_codiscreteWithin measurableSet_Ioc
    exact Filter.codiscreteWithin_mono (by tauto) (circleMap_preimage_codiscrete hR.ne' hSphere)
  let D (θ : ℝ) := Real.log M - Real.log ‖F (circleMap 0 R θ)‖
  have hDInt : Integrable D (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    have hI : CircleIntegrable (fun z => Real.log M - Real.log ‖F z‖) 0 R :=
      (circleIntegrable_const (Real.log M) 0 R).sub (by
        apply MeromorphicOn.circleIntegrable_log_norm
        simpa only [abs_of_pos hR] using (hF.mono Metric.sphere_subset_closedBall).meromorphicOn)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hI
  have hDNonneg : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc 0 (2 * Real.pi)), 0 ≤ D θ := by
    filter_upwards [hNZθ] with θ hθ
    have hCircle : circleMap 0 R θ ∈ Metric.closedBall (0 : ℂ) R := by
      exact Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le θ)
    exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr hθ) (hBound _ hCircle))
  have hEq : (∫⁻ θ : ℝ in Ioc 0 (2 * Real.pi), boundaryLogDeficit M (F (circleMap 0 R θ))) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..2 * Real.pi, D θ) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    rw [ofReal_integral_eq_lintegral_ofReal hDInt hDNonneg]
    exact lintegral_congr_ae (hNZθ.mono fun θ hθ => by
      simp only [boundaryLogDeficit, ite_eq_right hθ, D])
  rw [hEq]
  apply ENNReal.ofReal_le_ofReal
  have hMean := circleAverage_log_deficit_le hR hF hZero (M := M)
  rw [circleAverage_def, smul_eq_mul] at hMean
  have hRatio : (∫ θ in (0 : ℝ)..2 * Real.pi, D θ) / (2 * Real.pi) ≤
      Real.log M - Real.log ‖F 0‖ := by
    simpa only [D, div_eq_mul_inv, mul_comm] using hMean
  exact ((div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hRatio).trans_eq (by ring)

/-- Jensen and Fatou give the finite boundary logarithmic-deficit bound
for a nonzero bounded analytic disk function with almost-everywhere radial
limits. Boundary zeros are handled by the extended deficit. -/
theorem disk_boundary_log_deficit_bound_of_radial_limits
    {F : ℂ → ℂ} {B : ℝ → ℂ} {M : ℝ} {r : ℕ → ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (hZero : F 0 ≠ 0) (hM : 1 ≤ M)
    (hBound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M)
    (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hRadial : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      Tendsto (fun n => F (circleMap 0 (r n) θ)) atTop (𝓝 (B θ))) :
    (∫⁻ θ : ℝ in Ioc 0 (2 * Real.pi), boundaryLogDeficit M (B θ)) ≤
      ENNReal.ofReal ((2 * Real.pi) * (Real.log M - Real.log ‖F 0‖)) := by
  have hDisk (n : ℕ) : Metric.closedBall (0 : ℂ) (r n) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (hr n).2
  have hUniform (n : ℕ) :
      (∫⁻ θ : ℝ in Ioc 0 (2 * Real.pi), boundaryLogDeficit M (F (circleMap 0 (r n) θ))) ≤
        ENNReal.ofReal ((2 * Real.pi) * (Real.log M - Real.log ‖F 0‖)) :=
    circle_lintegral_boundaryLogDeficit_le (hr n).1 hM (hF.mono (hDisk n)) hZero
      (fun z hz => hBound z (hDisk n hz))
  have hMeas (n : ℕ) : Measurable (fun θ : ℝ => boundaryLogDeficit M (F (circleMap 0 (r n) θ))) := by
    apply (measurable_boundaryLogDeficit M).comp
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hp : circleMap 0 (r n) θ ∈ Metric.ball (0 : ℂ) 1 :=
      hDisk n (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 (hr n).1.le θ))
    exact (hF _ hp).continuousAt.comp (continuous_circleMap 0 (r n)).continuousAt
  have hLim : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      Tendsto (fun n => boundaryLogDeficit M (F (circleMap 0 (r n) θ))) atTop
        (𝓝 (boundaryLogDeficit M (B θ))) :=
    hRadial.mono fun θ hθ => tendsto_boundaryLogDeficit M hθ
  calc
    _ = ∫⁻ θ : ℝ in Ioc 0 (2 * Real.pi),
        liminf (fun n => boundaryLogDeficit M (F (circleMap 0 (r n) θ))) atTop :=
      lintegral_congr_ae (hLim.mono fun θ hθ => hθ.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ θ : ℝ in Ioc 0 (2 * Real.pi),
        boundaryLogDeficit M (F (circleMap 0 (r n) θ))) atTop :=
      lintegral_liminf_le hMeas
    _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall hUniform).frequently

/-- Angular form of the rational boundary Cayley parametrization. -/
def cayleyBoundaryAngle (y : ℝ) : ℝ := Real.pi - 2 * Real.arctan y

theorem range_cayleyBoundaryAngle : Set.range cayleyBoundaryAngle = Ioo (0 : ℝ) (2 * Real.pi) := by
  ext θ
  constructor
  · rintro ⟨y, rfl⟩
    have h := Real.arctan_mem_Ioo y
    constructor <;> dsimp only [cayleyBoundaryAngle] <;> linarith [h.1, h.2]
  · intro hθ
    have hp : (Real.pi - θ) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    rw [← Real.range_arctan] at hp
    obtain ⟨y, hy⟩ := hp
    exact ⟨y, by unfold cayleyBoundaryAngle; rw [hy]; ring⟩

theorem cayleyBoundaryAngle_injective : Function.Injective cayleyBoundaryAngle := by
  intro x y h
  apply Real.arctan_injective
  unfold cayleyBoundaryAngle at h
  linarith

theorem hasDerivAt_cayleyBoundaryAngle (y : ℝ) :
    HasDerivAt cayleyBoundaryAngle (-2 / (1 + y ^ 2)) y := by
  convert (hasDerivAt_const y Real.pi).sub ((Real.hasDerivAt_arctan y).const_mul 2) using 1
  · ext t
    simp only [cayleyBoundaryAngle, Pi.sub_apply]
  · ring

/-- Exact scalar change of variables for the boundary Cayley weight. -/
theorem lintegral_cayleyBoundaryAngle (u : ℝ → ℝ≥0∞) :
    (∫⁻ θ : ℝ in Ioo 0 (2 * Real.pi), u θ) =
      ∫⁻ y : ℝ, ENNReal.ofReal (2 / (1 + y ^ 2)) * u (cayleyBoundaryAngle y) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := (univ : Set ℝ))
    MeasurableSet.univ (fun y _ => (hasDerivAt_cayleyBoundaryAngle y).hasDerivWithinAt)
    cayleyBoundaryAngle_injective.injOn u
  rw [Set.image_univ, range_cayleyBoundaryAngle] at h
  simpa only [Measure.restrict_univ, neg_div, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (1 + _ ^ 2))] using h

theorem circleMap_cayleyBoundaryAngle (y : ℝ) :
    circleMap 0 1 (cayleyBoundaryAngle y) = cayleyBoundaryPoint y := by
  have hsqrt : (Real.sqrt (1 + y ^ 2)) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hsqrt₀ : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  apply Complex.ext
  · simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, sub_zero, Complex.mul_im, mul_one, zero_add, Real.exp_zero,
      cayleyBoundaryAngle, Real.cos_pi_sub, Real.cos_two_mul, Real.cos_sq_arctan,
      cayleyBoundaryPoint, Complex.div_re, Complex.sub_re, Complex.one_re,
      Complex.add_re, Complex.sub_im, Complex.one_im, Complex.add_im, add_zero,
      Complex.normSq_apply]
    field_simp
    ring
  · simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_im,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, sub_zero, Complex.mul_im, mul_one, zero_add, Real.exp_zero,
      cayleyBoundaryAngle, Real.sin_pi_sub, Real.sin_two_mul, Real.sin_arctan,
      Real.cos_arctan, cayleyBoundaryPoint, Complex.div_im, Complex.sub_re,
      Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im, Complex.add_im,
      add_zero, Complex.normSq_apply]
    field_simp [hsqrt₀]
    rw [hsqrt]
    ring

/-- The angular logarithmic deficit is exactly twice its half-plane
weighted counterpart. No integrability is assumed. -/
theorem two_mul_weighted_boundaryLogDeficit_eq (M : ℝ) (B : ℂ → ℂ) :
    2 * (∫⁻ y : ℝ, weightedBoundaryLogDeficit M
      (fun y => B (cayleyBoundaryPoint y)) y) =
      ∫⁻ θ : ℝ in Ioc 0 (2 * Real.pi), boundaryLogDeficit M (B (circleMap 0 1 θ)) := by
  rw [← restrict_Ioo_eq_restrict_Ioc,
    lintegral_cayleyBoundaryAngle]
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  apply lintegral_congr
  intro y
  rw [circleMap_cayleyBoundaryAngle]
  rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2)]
  simp only [weightedBoundaryLogDeficit, ENNReal.ofReal_ofNat, div_eq_mul_inv]
  ac_rfl

private theorem circleMap_mul_radius (r θ : ℝ) :
    circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]

/-- Jensen bounds the half-plane weighted deficit of each interior
Cayley circle uniformly in its radius. -/
theorem weighted_cayley_circle_deficit_le {F : ℂ → ℂ} {r M : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hM : 1 ≤ M)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (hZero : F 0 ≠ 0)
    (hBound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M) :
    (∫⁻ y : ℝ, weightedBoundaryLogDeficit M
      (fun y => F ((r : ℂ) * cayleyBoundaryPoint y)) y) ≤
        ENNReal.ofReal ((2 * Real.pi) * (Real.log M - Real.log ‖F 0‖)) := by
  have hDisk : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hr.2
  calc
    _ ≤ 2 * (∫⁻ y : ℝ, weightedBoundaryLogDeficit M
        (fun y => F ((r : ℂ) * cayleyBoundaryPoint y)) y) := by
      exact le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    _ = ∫⁻ θ : ℝ in Ioc 0 (2 * Real.pi), boundaryLogDeficit M (F (circleMap 0 r θ)) := by
      simpa only [← circleMap_mul_radius r] using
        two_mul_weighted_boundaryLogDeficit_eq M (fun w => F ((r : ℂ) * w))
    _ ≤ _ := circle_lintegral_boundaryLogDeficit_le hr.1 hM (hF.mono hDisk) hZero
      (fun z hz => hBound z (hDisk hz))

private theorem cayleyBoundaryPoint_ne_one (y : ℝ) : cayleyBoundaryPoint y ≠ 1 := by
  intro h
  have heq := (div_eq_one_iff_eq (imaginary_add_one_ne_zero y)).mp h
  have hre := congrArg Complex.re heq
  norm_num at hre

private theorem continuous_cayleyBoundaryPoint : Continuous cayleyBoundaryPoint := by
  exact ((Complex.continuous_ofReal.mul_const Complex.I).sub continuous_const).div
    ((Complex.continuous_ofReal.mul_const Complex.I).add continuous_const)
    imaginary_add_one_ne_zero

private theorem continuousAt_centeredCayley_boundary (p : ℂ) (y : ℝ) :
    ContinuousAt (centeredHalfPlaneCayley p) (cayleyBoundaryPoint y) := by
  have hMap : AnalyticAt ℂ rightHalfPlaneCayley (cayleyBoundaryPoint y) :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
      (sub_ne_zero.mpr (cayleyBoundaryPoint_ne_one y).symm)
  exact (continuousAt_const.mul hMap.continuousAt).add continuousAt_const

/-- The radial interior values approach the actual continuous half-plane
boundary values at every finite boundary coordinate. -/
theorem tendsto_cayley_radial_boundary {F : ℂ → ℂ} {p : ℂ} {r : ℕ → ℝ}
    (hp : 0 < p.re) (hF : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1) (hLim : Tendsto r atTop (𝓝 1)) (y : ℝ) :
    Tendsto (fun n => F (centeredHalfPlaneCayley p ((r n : ℂ) * cayleyBoundaryPoint y)))
      atTop (𝓝 (F (centeredHalfPlaneCayley p (cayleyBoundaryPoint y)))) := by
  have hArg : Tendsto (fun n => (r n : ℂ) * cayleyBoundaryPoint y) atTop
      (𝓝 (cayleyBoundaryPoint y)) := by
    simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
      (Complex.continuous_ofReal.tendsto 1 |>.comp hLim).mul_const (cayleyBoundaryPoint y)
  have hMap := (continuousAt_centeredCayley_boundary p y).tendsto.comp hArg
  have hInside : ∀ n, 0 < (centeredHalfPlaneCayley p
      ((r n : ℂ) * cayleyBoundaryPoint y)).re := by
    intro n
    apply centeredHalfPlaneCayley_re_pos hp
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hr n).1, norm_cayleyBoundaryPoint, mul_one] using (hr n).2
  have hBoundary : 0 ≤ (centeredHalfPlaneCayley p (cayleyBoundaryPoint y)).re := by
    simp [centeredHalfPlaneCayley, rightHalfPlaneCayley_boundaryPoint]
  exact (hF _ hBoundary).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hMap, Eventually.of_forall (fun n => (hInside n).le)⟩)

/-- A bounded analytic half-plane function which is nonzero at `p` has
finite extended logarithmic deficit on the continuous boundary. -/
theorem halfPlane_weighted_log_deficit_le {F : ℂ → ℂ} {p : ℂ} {M : ℝ}
    (hp : 0 < p.re) (hM : 1 ≤ M)
    (hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re})
    (hCont : ContinuousOn F {z : ℂ | 0 ≤ z.re}) (hZero : F p ≠ 0)
    (hBound : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M) :
    (∫⁻ y : ℝ, weightedBoundaryLogDeficit M
      (fun y => F (centeredHalfPlaneCayley p (cayleyBoundaryPoint y))) y) ≤
        ENNReal.ofReal ((2 * Real.pi) * (Real.log M - Real.log ‖F p‖)) := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr (n : ℕ) : r n ∈ Ioo (0 : ℝ) 1 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos : 0 < (n : ℝ) + 2 := by positivity
    have hsmall : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith [one_div_pos.mpr hpos]⟩
  have hrLim : Tendsto r atTop (𝓝 1) := by
    have hi := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have hi' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hi
    simpa only [sub_zero] using tendsto_const_nhds.sub hi'
  let H : ℂ → ℂ := fun w => F (centeredHalfPlaneCayley p w)
  obtain ⟨hH, hHB, hH0⟩ := cayley_pullback_analytic_bounded hp hF hBound
  have hHZ : H 0 ≠ 0 := by simpa only [H, hH0] using hZero
  have hMeas (n : ℕ) : Measurable (fun y => H ((r n : ℂ) * cayleyBoundaryPoint y)) := by
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro y
    have hArg : (r n : ℂ) * cayleyBoundaryPoint y ∈ Metric.ball (0 : ℂ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hr n).1, norm_cayleyBoundaryPoint, mul_one]
      exact (hr n).2
    have hIn : ContinuousAt (fun t : ℝ => (r n : ℂ) * cayleyBoundaryPoint t) y :=
      (continuous_const.mul continuous_cayleyBoundaryPoint).continuousAt
    have hOut : ContinuousAt H ((r n : ℂ) * cayleyBoundaryPoint y) := (hH _ hArg).continuousAt
    exact hOut.comp (f := fun t : ℝ => (r n : ℂ) * cayleyBoundaryPoint t) hIn
  have hLim : ∀ᵐ y : ℝ, Tendsto (fun n => H ((r n : ℂ) * cayleyBoundaryPoint y)) atTop
      (𝓝 (F (centeredHalfPlaneCayley p (cayleyBoundaryPoint y)))) :=
    Eventually.of_forall (tendsto_cayley_radial_boundary hp hCont hr hrLim)
  calc
    _ ≤ liminf (fun n => ∫⁻ y : ℝ, weightedBoundaryLogDeficit M
        (fun y => H ((r n : ℂ) * cayleyBoundaryPoint y)) y) atTop :=
      weighted_boundary_log_deficit_fatou M hMeas hLim
    _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall fun n => by
      simpa only [H, hH0] using weighted_cayley_circle_deficit_le (hr n) hM hH hHZ hHB).frequently

/-- Gaussian decay is preserved by every positive affine boundary
coordinate change, with an explicit smaller Gaussian exponent. -/
theorem gaussian_bound_affine {F : ℝ → ℂ} {C c R₀ a b : ℝ}
    (hC : 0 < C) (hc : 0 < c) (ha : 0 < a)
    (hBound : ∀ y : ℝ, R₀ ≤ |y| → ‖F y‖ ≤ C * Real.exp (-c * y ^ 2)) :
    ∃ R : ℝ, ∀ y : ℝ, R ≤ |y| →
      ‖F (a * y + b)‖ ≤ C * Real.exp (-(c * (a / 2) ^ 2) * y ^ 2) := by
  refine ⟨max (2 * |b| / a) (2 * max R₀ 0 / a), ?_⟩
  intro y hy
  have hb : 2 * |b| ≤ a * |y| := by
    have h := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hy)
    nlinarith
  have hR : 2 * max R₀ 0 ≤ a * |y| := by
    have h := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hy)
    nlinarith
  have hTriangle : a * |y| ≤ |a * y + b| + |b| := by
    calc
      _ = |a * y| := by rw [abs_mul, abs_of_pos ha]
      _ = |(a * y + b) - b| := by congr 1; ring
      _ ≤ _ := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (a * y + b) 0 b
  have hLower : (a / 2) * |y| ≤ |a * y + b| := by linarith
  have hArg : R₀ ≤ |a * y + b| := by linarith [le_max_left R₀ 0]
  have hSq : (a / 2) ^ 2 * y ^ 2 ≤ (a * y + b) ^ 2 := by
    have h := sq_le_sq₀ (by positivity : 0 ≤ (a / 2) * |y|) (abs_nonneg (a * y + b))
    have hh := h.mpr hLower
    simpa only [mul_pow, sq_abs] using hh
  apply (hBound _ hArg).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hSq hc.le]

/-- Carlson's Gaussian-boundary special case on the open right
half-plane. The proof uses Jensen and Fatou and allows boundary zeros. -/
theorem carlson_halfPlane_gaussian_open {F : ℂ → ℂ} {M C c R₀ : ℝ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re})
    (hCont : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hBound : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M)
    (hC : 0 < C) (hc : 0 < c)
    (hGaussian : ∀ y : ℝ, R₀ ≤ |y| →
      ‖F ((y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-c * y ^ 2)) :
    ∀ p : ℂ, 0 < p.re → F p = 0 := by
  intro p hp
  by_contra hZero
  let M' : ℝ := max 1 M
  have hBound' : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M' :=
    fun z hz => (hBound z hz).trans (le_max_right _ _)
  have hJ := halfPlane_weighted_log_deficit_le hp (le_max_left 1 M)
    hF hCont hZero hBound'
  obtain ⟨R, hR⟩ := gaussian_bound_affine hC hc hp hGaussian (b := p.im)
  have hCoord (y : ℝ) : centeredHalfPlaneCayley p (cayleyBoundaryPoint y) =
      ((p.re * y + p.im : ℝ) : ℂ) * Complex.I := by
    rw [centeredHalfPlaneCayley, rightHalfPlaneCayley_boundaryPoint]
    push_cast
    ring
  have hDecay : ∀ y : ℝ, R ≤ |y| →
      ‖F (centeredHalfPlaneCayley p (cayleyBoundaryPoint y))‖ ≤
        C * Real.exp (-(c * (p.re / 2) ^ 2) * y ^ 2) := by
    intro y hy
    simpa only [hCoord] using hR y hy
  have hInf := gaussian_boundary_log_deficit_eq_top (M := M') hC
    (by positivity : 0 < c * (p.re / 2) ^ 2) hDecay
  rw [hInf] at hJ
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hJ)

/-- The same vanishing conclusion holds on the closed half-plane by
continuity from its interior. -/
theorem carlson_halfPlane_gaussian {F : ℂ → ℂ} {M C c R₀ : ℝ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re})
    (hCont : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hBound : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M)
    (hC : 0 < C) (hc : 0 < c)
    (hGaussian : ∀ y : ℝ, R₀ ≤ |y| →
      ‖F ((y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-c * y ^ 2)) :
    ∀ p : ℂ, 0 ≤ p.re → F p = 0 := by
  have hOpen := carlson_halfPlane_gaussian_open hF hCont hBound hC hc hGaussian
  intro p hp
  let z : ℕ → ℂ := fun n => p + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hzPos (n : ℕ) : 0 < (z n).re := by
    simp only [z, Complex.add_re, Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos hp (one_div_pos.mpr (by positivity))
  have hzLim : Tendsto z atTop (𝓝 p) := by
    have h := (tendsto_const_nhds (x := p)).add ((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    simpa only [Function.comp_def, z, Complex.ofReal_zero, add_zero] using h
  have hFLim : Tendsto (fun n => F (z n)) atTop (𝓝 (F p)) :=
    (hCont p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hzLim, Eventually.of_forall (fun n => (hzPos n).le)⟩)
  have hZLim : Tendsto (fun n => F (z n)) atTop (𝓝 0) := by
    have hEq : (fun n => F (z n)) = fun _ : ℕ => (0 : ℂ) :=
      funext (fun n => hOpen (z n) (hzPos n))
    rw [hEq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hFLim hZLim

end

end PainleveOrthogonalSymplectic
