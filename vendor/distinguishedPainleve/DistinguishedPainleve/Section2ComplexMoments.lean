import DistinguishedPainleve.Moments
import JointMoments.PaperTheorem1_2
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The complex moment strip and the analytic continuation in (69)–(71),
including the removable cosine singularities in Remark 1.6. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DistinguishedPainleve

noncomputable section

/-- The pinned real-moment theorem supplies the positive powers in (6). -/
theorem integrable_xLaw_abs_rpow (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (q : ℝ) (hq : 0 ≤ q) (hqs : q < 2 * s + 1) :
    Integrable (fun x : ℝ => |x| ^ q) (xLaw s hs).toMeasure := by
  have h := (JointMoments.normalizedTrace_moment_limit s (q / 2)
    (JointMoments.huaPickrellConfiguration s hs) hs (by positivity)
    (by linarith) (JointMoments.huaPickrellConfiguration_isPointLaw s hs)).1
  rw [xLaw, ProbabilityMeasure.toMeasure_map, integrable_map_measure
    (by fun_prop) JointMoments.Configuration.measurable_principalValue.aemeasurable]
  simpa [Function.comp_def, show 2 * (q / 2) = q by ring] using h

/-- A bounded density makes the negative powers integrable at the origin.
The complement of the unit ball is bounded by the constant function one. -/
theorem HasDensity.integrable_abs_rpow_of_neg {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℝ → ℝ} (hp : HasDensity μ p) {M q : ℝ}
    (hM : ∀ x, p x ≤ M) (hq : -1 < q) (hq0 : q < 0) :
    Integrable (fun x : ℝ => |x| ^ q) μ := by
  have hp0 := hp.2.2.1
  have hf : Measurable (fun x : ℝ => |x| ^ q) := by fun_prop
  have hnear : IntegrableOn (fun x : ℝ => p x * |x| ^ q) (Metric.ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (by simp : 1 ≤ Module.finrank ℝ ℝ)
      (α := -q) (C := M)
    · simpa using (show -q < (1 : ℝ) by linarith)
    · exact ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 x),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q), neg_neg]
        exact mul_le_mul_of_nonneg_right (hM x) (by positivity)
    · exact (hp.1.mul hf).aestronglyMeasurable
  have hnearμ : IntegrableOn (fun x : ℝ => |x| ^ q) (Metric.ball 0 1) μ := by
    rw [IntegrableOn, hp.2.2.2, restrict_withDensity measurableSet_ball,
      integrable_withDensity_iff_integrable_smul' hp.1.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa [IntegrableOn, ENNReal.toReal_ofReal (hp0 _), smul_eq_mul] using hnear
  have hfar : IntegrableOn (fun x : ℝ => |x| ^ q) (Metric.ball 0 1)ᶜ μ := by
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx1 : 1 ≤ |x| := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 hq0.le
  simpa using hnearμ.union hfar

theorem HasDensity.ae_ne_zero {μ : Measure ℝ} {p : ℝ → ℝ} (hp : HasDensity μ p) :
    ∀ᵐ x ∂μ, x ≠ 0 := by
  have hzero : μ {0} = 0 := by
    rw [hp.2.2.2, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  simpa using (measure_eq_zero_iff_ae_notMem.mp hzero)

/-- The two sides of the strip use different inputs: bounded density at
zero and the already checked positive absolute moments at infinity. -/
theorem integrable_xLaw_abs_rpow_of_bounded_density (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) {p : ℝ → ℝ}
    (hp : HasDensity (xLaw s hs).toMeasure p) {M : ℝ} (hM : ∀ x, p x ≤ M)
    (q : ℝ) (hq : -1 < q) (hqs : q < 2 * s + 1) :
    Integrable (fun x : ℝ => |x| ^ q) (xLaw s hs).toMeasure := by
  by_cases hq0 : 0 ≤ q
  · exact integrable_xLaw_abs_rpow s hs q hq0 hqs
  · exact hp.integrable_abs_rpow_of_neg hM hq (lt_of_not_ge hq0)

/-- The principal power is measurable, including its totalized value at zero. -/
theorem measurable_absComplexPower (z : ℂ) : Measurable (fun x => absComplexPower x z) := by
  unfold absComplexPower
  fun_prop

theorem integrable_xLaw_absComplexPower (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {p : ℝ → ℝ} (hp : HasDensity (xLaw s hs).toMeasure p)
    {M : ℝ} (hM : ∀ x, p x ≤ M) {h : ℂ} (hh : h ∈ momentStrip s) :
    Integrable (fun x => absComplexPower x (2 * h)) (xLaw s hs).toMeasure := by
  have hI := integrable_xLaw_abs_rpow_of_bounded_density s hs hp hM (2 * h.re)
    (by have := hh.1; linarith) (by have := hh.2; linarith)
  apply hI.mono' (measurable_absComplexPower _).aestronglyMeasurable
  filter_upwards [hp.ae_ne_zero] with x hx
  rw [absComplexPower, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hx)]
  simp

private theorem absComplexPower_eq_exp_log {x : ℝ} (hx : x ≠ 0) (z : ℂ) :
    absComplexPower x z = Complex.exp (z * (Real.log |x| : ℂ)) := by
  rw [absComplexPower, Complex.cpow_def_of_ne_zero (by exact_mod_cast (abs_pos.mpr hx).ne'),
    ← Complex.ofReal_log (abs_nonneg x), mul_comm]

private theorem complexJointMoment_eq_complexMGF (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {p : ℝ → ℝ} (hp : HasDensity (xLaw s hs).toMeasure p) (h : ℂ) :
    complexJointMoment s hs h =
      (JointMoments.barnesConstant s : ℂ) * (2 : ℂ) ^ (-2 * h) *
        ProbabilityTheory.complexMGF (fun x : ℝ => Real.log |x|) (xLaw s hs).toMeasure (2 * h) := by
  unfold complexJointMoment ProbabilityTheory.complexMGF
  congr 1
  apply integral_congr_ae
  filter_upwards [hp.ae_ne_zero] with x hx
  exact absComplexPower_eq_exp_log hx _

/-- The complex absolute moment is analytic on the full strip. The logarithm
of the absolute value turns it into a complex moment-generating function. -/
theorem analyticOnNhd_complexJointMoment_of_bounded_density (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) {p : ℝ → ℝ}
    (hp : HasDensity (xLaw s hs).toMeasure p) {M : ℝ} (hM : ∀ x, p x ≤ M) :
    AnalyticOnNhd ℂ (complexJointMoment s hs) (momentStrip s) := by
  have hExp : Ioo (-1 : ℝ) (2 * s + 1) ⊆
      ProbabilityTheory.integrableExpSet (fun x : ℝ => Real.log |x|) (xLaw s hs).toMeasure := by
    intro q hq
    have hI := integrable_xLaw_abs_rpow_of_bounded_density s hs hp hM q hq.1 hq.2
    apply hI.congr
    filter_upwards [hp.ae_ne_zero] with x hx
    rw [Real.rpow_def_of_pos (abs_pos.mpr hx), mul_comm]
  intro h hh
  have hi : (2 * h).re ∈ interior
      (ProbabilityTheory.integrableExpSet (fun x : ℝ => Real.log |x|) (xLaw s hs).toMeasure) := by
    apply mem_interior.mpr
    refine ⟨Ioo (-1 : ℝ) (2 * s + 1), hExp, isOpen_Ioo, ?_⟩
    have htwo : (2 * h).re = 2 * h.re := by simp
    rw [htwo]
    change -1 < 2 * h.re ∧ 2 * h.re < 2 * s + 1
    constructor <;> linarith [hh.1, hh.2]
  have ha := (ProbabilityTheory.analyticAt_complexMGF hi).comp
    (show AnalyticAt ℂ (fun z : ℂ => 2 * z) h by fun_prop)
  have hpow : AnalyticAt ℂ (fun z : ℂ => (2 : ℂ) ^ (-2 * z)) h := by
    simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  have heq : complexJointMoment s hs = fun z =>
      (JointMoments.barnesConstant s : ℂ) * (2 : ℂ) ^ (-2 * z) *
        ProbabilityTheory.complexMGF (fun x : ℝ => Real.log |x|) (xLaw s hs).toMeasure (2 * z) :=
    funext (complexJointMoment_eq_complexMGF s hs hp)
  rw [heq]
  exact (analyticAt_const.mul hpow).mul ha

theorem isOpen_momentStrip (s : ℝ) : IsOpen (momentStrip s) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem isPreconnected_momentStrip (s : ℝ) : IsPreconnected (momentStrip s) :=
  (convex_halfSpace_re_gt (-(1 / 2 : ℝ))).inter
    (convex_halfSpace_re_lt (s + 1 / 2)) |>.isPreconnected

private theorem analyticAt_momentCosine (h : ℂ) : AnalyticAt ℂ momentCosine h := by
  unfold momentCosine
  fun_prop

private theorem analyticAt_momentPower (h : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (2 : ℂ) ^ (-2 * z)) h := by
  simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
  fun_prop

private theorem hasDerivAt_momentCosine (h : ℂ) :
    HasDerivAt momentCosine
      (-Complex.sin ((Real.pi : ℂ) * h) * (Real.pi : ℂ)) h := by
  unfold momentCosine
  exact (Complex.hasDerivAt_cos _).comp h (hasDerivAt_const_mul (Real.pi : ℂ))

/-- Every zero of the cosine denominator is simple. -/
theorem deriv_momentCosine_ne_zero {h : ℂ} (hh : momentCosine h = 0) :
    deriv momentCosine h ≠ 0 := by
  rw [(hasDerivAt_momentCosine h).deriv]
  apply mul_ne_zero
  · apply neg_ne_zero.mpr
    intro hs
    have hid := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * h)
    change Complex.cos ((Real.pi : ℂ) * h) = 0 at hh
    rw [hs, hh] at hid
    norm_num at hid
  · exact_mod_cast Real.pi_pos.ne'

/-- The identity theorem propagates (69) from its initial negative real
interval to the whole moment strip. The cosine-multiplied identity has no poles. -/
theorem momentStrip_eqOn_of_eq_negativeReal {s : ℝ} (hs : 0 ≤ s)
    {A B : ℂ → ℂ} (hA : AnalyticOnNhd ℂ A (momentStrip s))
    (hB : AnalyticOnNhd ℂ B (momentStrip s))
    (hreal : ∀ t : ℝ, -(1 / 2 : ℝ) < t → t < 0 → A (t : ℂ) = B (t : ℂ)) :
    EqOn A B (momentStrip s) := by
  let a : ℝ := -(1 / 4 : ℝ)
  have ha : (a : ℂ) ∈ momentStrip s := by
    constructor
    · norm_num [a]
    · change a < s + 1 / 2
      dsimp [a]
      linarith
  apply hA.eqOn_of_preconnected_of_frequently_eq hB (isPreconnected_momentStrip s) ha
  have hmap : Tendsto Complex.ofReal (𝓝[Ioi a] a) (𝓝[≠] (a : ℂ)) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro t ht heq
    have heq' : (t : ℂ) = (a : ℂ) := Set.mem_singleton_iff.mp heq
    have hta : t = a := Complex.ofReal_injective heq'
    exact ht.ne' hta
  have : NeBot (𝓝[Ioi a] a) := nhdsWithin_Ioi_neBot le_rfl
  apply hmap.frequently
  have hnear : ∀ᶠ t in 𝓝[Ioi a] a, t ∈ Ioi a := self_mem_nhdsWithin
  have hneg : ∀ᶠ t in 𝓝[Ioi a] a, t < (0 : ℝ) :=
    (eventually_lt_nhds (by norm_num [a] : a < (0 : ℝ))).filter_mono inf_le_left
  exact ((hnear.and hneg).mono fun t ht =>
    hreal t (lt_trans (by norm_num [a] : -(1 / 2 : ℝ) < a) ht.1) ht.2).frequently

/-- The analytic identity determines the quotient and all removable values,
including a complex punctured limit rather than a totalized division by zero. -/
theorem complexMomentFormula_of_analytic_identity (s : ℕ) {numerator : ℂ → ℂ}
    (hn : AnalyticOnNhd ℂ numerator (momentStrip (s : ℝ)))
    (hR : AnalyticOnNhd ℂ (complexJointMoment (s : ℝ) (naturalParameter_admissible s))
      (momentStrip (s : ℝ)))
    (hI : ∀ h ∈ momentStrip (s : ℝ),
      Integrable (fun x => absComplexPower x (2 * h))
        (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure)
    (hid : ∀ h ∈ momentStrip (s : ℝ),
      momentCosine h * complexJointMoment (s : ℝ) (naturalParameter_admissible s) h =
        (2 : ℂ) ^ (-2 * h) * numerator h) :
    ComplexMomentFormula s numerator := by
  let R := complexJointMoment (s : ℝ) (naturalParameter_admissible s)
  refine ⟨hn, hR, fun h hh => ⟨hI h hh, ?_, ?_⟩⟩
  · intro hc
    unfold momentQuotient
    exact (eq_div_iff hc).mpr (by simpa [mul_comm] using hid h hh)
  · intro hc
    have hp : (2 : ℂ) ^ (-2 * h) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    have hn0 : numerator h = 0 := by
      have hi := hid h hh
      rw [hc, zero_mul] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hp
    have hdc := deriv_momentCosine_ne_zero hc
    refine ⟨hn0, hdc, ?_, ?_⟩
    · have hne : ∀ᶠ z in 𝓝[≠] h, momentCosine z ≠ 0 := by
        have ht := (hasDerivAt_momentCosine h).tendsto_nhdsNE
          (by rwa [← (hasDerivAt_momentCosine h).deriv])
        simpa [hc] using ht.eventually self_mem_nhdsWithin
      have hstrip : ∀ᶠ z in 𝓝[≠] h, z ∈ momentStrip (s : ℝ) :=
        (show ∀ᶠ z in 𝓝 h, z ∈ momentStrip (s : ℝ) from
          (isOpen_momentStrip (s : ℝ)).mem_nhds hh).filter_mono inf_le_left
      have heq : momentQuotient numerator =ᶠ[𝓝[≠] h] R := by
        filter_upwards [hstrip, hne] with z hz hcz
        exact ((eq_div_iff hcz).mpr (by simpa [R, mul_comm] using hid z hz)).symm
      exact ((hR h hh).continuousAt.tendsto.mono_left inf_le_left).congr' heq.symm
    · have heq : (fun z => momentCosine z * R z) =ᶠ[𝓝 h]
          (fun z => (2 : ℂ) ^ (-2 * z) * numerator z) := by
        filter_upwards [(isOpen_momentStrip (s : ℝ)).mem_nhds hh] with z hz
        exact hid z hz
      have hd := heq.deriv_eq
      change deriv (momentCosine * complexJointMoment (s : ℝ) (naturalParameter_admissible s)) h =
        deriv ((fun z : ℂ => (2 : ℂ) ^ (-2 * z)) * numerator) h at hd
      rw [(((analyticAt_momentCosine h).differentiableAt.hasDerivAt).mul
          (hR h hh).differentiableAt.hasDerivAt).deriv,
        (((analyticAt_momentPower h).differentiableAt.hasDerivAt).mul
          (hn h hh).differentiableAt.hasDerivAt).deriv] at hd
      rw [hc, hn0] at hd
      simp only [mul_zero, zero_mul, add_zero, zero_add] at hd
      apply (eq_div_iff hdc).mpr
      simpa [R, mul_comm] using hd

/-- Equations (69)–(71) and the removable values, separated from evaluation
of the initial Mellin integral and from construction of the density. -/
theorem complexMomentFormula_of_bounded_density (s : ℕ) {p : ℝ → ℝ}
    (hp : HasDensity (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure p)
    {M : ℝ} (hM : ∀ x, p x ≤ M) {numerator : ℂ → ℂ}
    (hn : AnalyticOnNhd ℂ numerator (momentStrip (s : ℝ)))
    (hreal : ∀ t : ℝ, -(1 / 2 : ℝ) < t → t < 0 →
      momentCosine (t : ℂ) * complexJointMoment (s : ℝ) (naturalParameter_admissible s) (t : ℂ) =
        (2 : ℂ) ^ (-2 * (t : ℂ)) * numerator (t : ℂ)) :
    ComplexMomentFormula s numerator := by
  have hR := analyticOnNhd_complexJointMoment_of_bounded_density
    (s : ℝ) (naturalParameter_admissible s) hp hM
  apply complexMomentFormula_of_analytic_identity s hn hR
    (fun _ hh => integrable_xLaw_absComplexPower _ _ hp hM hh)
  apply momentStrip_eqOn_of_eq_negativeReal (Nat.cast_nonneg s)
    (fun h hh => (analyticAt_momentCosine h).mul (hR h hh))
    (fun h hh => (analyticAt_momentPower h).mul (hn h hh)) hreal

end

end DistinguishedPainleve
