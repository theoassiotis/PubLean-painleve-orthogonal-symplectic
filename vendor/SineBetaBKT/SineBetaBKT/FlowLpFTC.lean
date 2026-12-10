module

public import SineBetaBKT.FlowContinuousPathLp
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Lp differentiation from samplewise calculus and sectional higher moments.
The moment hypotheses concern each parameter separately, never a parameter
supremum of sample paths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace SineBetaBKT.FlowLpFTC

variable {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {p q : ℝ≥0∞}

/-- A higher moment controls small-set Lp norms uniformly in the index. -/
theorem unifIntegrable_of_higher_moment (f : ι → Ω → E)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hpq : p ≤ q)
    (hgap : 0 < 1 / p.toReal - 1 / q.toReal)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hbound : ∀ i, eLpNorm (f i) q μ ≤ C) :
    UnifIntegrable f p μ := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC hgap)
  · intro ε
    exact zero_le
  · intro ε
    simp only [iSup_le_iff]
    intro i s hs
    calc
      eLpNorm (f i) p (μ.restrict s) ≤
          eLpNorm (f i) q (μ.restrict s) * (μ.restrict s) univ ^
            (1 / p.toReal - 1 / q.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (hf i).restrict
      _ ≤ C * ε ^ (1 / p.toReal - 1 / q.toReal) := by
        rw [Measure.restrict_apply_univ]
        exact mul_le_mul ((eLpNorm_restrict_le _ _ _ _).trans (hbound i))
          (ENNReal.rpow_le_rpow hs hgap.le) (zero_le) (zero_le)

/-- Vitali convergence with the uniform-integrability premise discharged by
sectional higher moments. Valid also for continuous-path-valued variables. -/
theorem tendsto_eLpNorm_of_ae_tendsto_higher_moment [IsFiniteMeasure μ]
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hpq : p ≤ q)
    (hgap : 0 < 1 / p.toReal - 1 / q.toReal)
    (f : ℕ → Ω → E) (g : Ω → E)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g p μ)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hbound : ∀ n, eLpNorm (f n) q μ ≤ C)
    (hfg : ∀ᵐ w ∂μ, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) :=
  tendsto_Lp_finite_of_tendsto_ae hp hpt hf hg
    (unifIntegrable_of_higher_moment f hf hpq hgap C hC hbound) hfg

/-- The same principle for every countably generated parameter filter. -/
theorem tendsto_eLpNorm_of_ae_tendsto_higher_moment_filter
    [IsFiniteMeasure μ] {T : Type*} {l : Filter T} [l.IsCountablyGenerated]
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hpq : p ≤ q)
    (hgap : 0 < 1 / p.toReal - 1 / q.toReal)
    (f : T → Ω → E) (g : Ω → E)
    (hf : ∀ t, AEStronglyMeasurable (f t) μ) (hg : MemLp g p μ)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hbound : ∀ t, eLpNorm (f t) q μ ≤ C)
    (hfg : ∀ᵐ w ∂μ, Tendsto (fun t => f t w) l (𝓝 (g w))) :
    Tendsto (fun t => eLpNorm (f t - g) p μ) l (𝓝 0) := by
  apply tendsto_iff_seq_tendsto.2
  intro u hu
  exact tendsto_eLpNorm_of_ae_tendsto_higher_moment hp hpt hpq hgap
    (fun n => f (u n)) g (fun n => hf (u n)) hg C hC (fun n => hbound (u n))
    (hfg.mono fun w hw => hw.comp hu)

/-- Local higher moments suffice: a bound is required only eventually along
 the parameter filter. -/
theorem tendsto_eLpNorm_of_ae_tendsto_eventual_higher_moment
    [IsFiniteMeasure μ] {T : Type*} {l : Filter T} [l.IsCountablyGenerated]
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hpq : p ≤ q)
    (hgap : 0 < 1 / p.toReal - 1 / q.toReal)
    (f : T → Ω → E) (g : Ω → E)
    (hf : ∀ t, AEStronglyMeasurable (f t) μ) (hg : MemLp g p μ)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hbound : ∀ᶠ t in l, eLpNorm (f t) q μ ≤ C)
    (hfg : ∀ᵐ w ∂μ, Tendsto (fun t => f t w) l (𝓝 (g w))) :
    Tendsto (fun t => eLpNorm (f t - g) p μ) l (𝓝 0) := by
  classical
  let f₀ : T → Ω → E := fun t => if eLpNorm (f t) q μ ≤ C then f t else 0
  have he : ∀ᶠ t in l, f₀ t = f t := hbound.mono fun t ht => ite_eq_left ht
  have hm : ∀ t, AEStronglyMeasurable (f₀ t) μ := by
    intro t
    by_cases ht : eLpNorm (f t) q μ ≤ C
    · simpa [f₀, ht] using hf t
    · rw [show f₀ t = 0 from ite_eq_right ht]
      change AEStronglyMeasurable (fun _ : Ω => (0 : E)) μ
      exact aestronglyMeasurable_const
  have hb : ∀ t, eLpNorm (f₀ t) q μ ≤ C := by
    intro t
    by_cases ht : eLpNorm (f t) q μ ≤ C
    · simp [f₀, ht]
    · simp [f₀, ht]
  have ht := tendsto_eLpNorm_of_ae_tendsto_higher_moment_filter hp hpt hpq hgap
    f₀ g hm hg C hC hb (hfg.mono fun w hw =>
      hw.congr' (he.mono fun t ht => (congrFun ht w).symm))
  exact ht.congr' (he.mono fun t ht => by rw [ht])

section Lp
variable [IsFiniteMeasure μ] [Fact (1 ≤ p)]

/-- Samplewise convergence and uniform sectional higher moments give convergence
of the actual Lp classes. -/
theorem tendsto_toLp_of_ae_tendsto_higher_moment
    {T : Type*} {l : Filter T} [l.IsCountablyGenerated]
    (hpt : p ≠ ∞) (hpq : p ≤ q) (hgap : 0 < 1 / p.toReal - 1 / q.toReal)
    (f : T → Ω → E) (g : Ω → E) (hf : ∀ t, MemLp (f t) p μ) (hg : MemLp g p μ)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hbound : ∀ t, eLpNorm (f t) q μ ≤ C)
    (hfg : ∀ᵐ w ∂μ, Tendsto (fun t => f t w) l (𝓝 (g w))) :
    Tendsto (fun t => (hf t).toLp (f t)) l (𝓝 (hg.toLp g)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg]
  exact tendsto_eLpNorm_of_ae_tendsto_higher_moment_filter (Fact.out : 1 ≤ p)
    hpt hpq hgap f g (fun t => (hf t).aestronglyMeasurable) hg C hC hbound hfg

variable [NormedSpace ℝ E]

/-- The calculus bridge when the FTC estimate has supplied sectional higher
moments of the difference quotients. No samplewise envelope is required. -/
theorem hasDerivAt_toLp_of_quotient_higher_moment
    (hpt : p ≠ ∞) (hpq : p ≤ q) (hgap : 0 < 1 / p.toReal - 1 / q.toReal)
    (F : ℝ → Ω → E) (V : Ω → E) (a : ℝ)
    (hF : ∀ t, MemLp (F t) p μ) (hV : MemLp V p μ)
    (hderiv : ∀ᵐ w ∂μ, HasDerivAt (fun t => F t w) (V w) a)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
      eLpNorm (fun w => δ⁻¹ • (F (a + δ) w - F a w)) q μ ≤ C) :
    HasDerivAt (fun t => (hF t).toLp (F t)) (hV.toLp V) a := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let Q : ℝ → Ω → E := fun δ w => δ⁻¹ • (F (a + δ) w - F a w)
  have hQ : ∀ δ, MemLp (Q δ) p μ := fun δ => ((hF (a + δ)).sub (hF a)).const_smul _
  have ht : Tendsto (fun δ => (hQ δ).toLp (Q δ)) (𝓝[≠] 0) (𝓝 (hV.toLp V)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Q hQ V hV).2
      (tendsto_eLpNorm_of_ae_tendsto_eventual_higher_moment (Fact.out : 1 ≤ p)
        hpt hpq hgap Q V (fun δ => (hQ δ).aestronglyMeasurable) hV C hC hbound
        (hderiv.mono fun w hw => hasDerivAt_iff_tendsto_slope_zero.1 hw))
  have he : ∀ δ, (hQ δ).toLp (Q δ) =
      δ⁻¹ • ((hF (a + δ)).toLp (F (a + δ)) - (hF a).toLp (F a)) := by
    intro δ
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hQ δ), MemLp.coeFn_toLp (hF (a + δ)),
      MemLp.coeFn_toLp (hF a), Lp.coeFn_sub ((hF (a + δ)).toLp (F (a + δ)))
      ((hF a).toLp (F a)), Lp.coeFn_smul δ⁻¹
      ((hF (a + δ)).toLp (F (a + δ)) - (hF a).toLp (F a))] with w h1 h2 h3 h4 h5
    rw [h1, h5]
    change Q δ w = δ⁻¹ • ((hF (a + δ)).toLp (F (a + δ)) - (hF a).toLp (F a)) w
    rw [h4]
    change Q δ w = δ⁻¹ • (((hF (a + δ)).toLp (F (a + δ))) w - ((hF a).toLp (F a)) w)
    rw [h2, h3]
  simpa only [he] using ht

end Lp

section Averaging
variable [NormedSpace ℝ E]
variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν]

/-- Jensen's inequality for an average of Banach-valued variables. -/
theorem norm_integral_rpow_le (D : T → E) {r : ℝ} (hr : 1 ≤ r)
    (hD : Integrable D ν) (hDr : Integrable (fun t => ‖D t‖ ^ r) ν) :
    ‖∫ t, D t ∂ν‖ ^ r ≤ ∫ t, ‖D t‖ ^ r ∂ν := by
  calc
    _ ≤ (∫ t, ‖D t‖ ∂ν) ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) (by linarith)
    _ ≤ _ := (convexOn_rpow hr).map_integral_le
      (Real.continuous_rpow_const (by linarith : 0 ≤ r)).continuousOn isClosed_Ici
      (ae_of_all _ fun t => norm_nonneg (D t)) hD.norm hDr

/-- Tonelli upgrades sectional higher moments to the same higher-moment bound
for an average. Joint measurability suffices; no sample supremum is used. -/
theorem lintegral_norm_average_rpow_le [SFinite μ]
    (D : T → Ω → E) {r : ℝ} (hr : 1 ≤ r)
    (hjoint : AEMeasurable (fun z : T × Ω => ENNReal.ofReal (‖D z.1 z.2‖ ^ r)) (ν.prod μ))
    (hD : ∀ᵐ w ∂μ, Integrable (fun t => D t w) ν)
    (hDr : ∀ᵐ w ∂μ, Integrable (fun t => ‖D t w‖ ^ r) ν) :
    (∫⁻ w, ENNReal.ofReal (‖∫ t, D t w ∂ν‖ ^ r) ∂μ) ≤
      ∫⁻ t, ∫⁻ w, ENNReal.ofReal (‖D t w‖ ^ r) ∂μ ∂ν := by
  calc
    _ ≤ ∫⁻ w, ∫⁻ t, ENNReal.ofReal (‖D t w‖ ^ r) ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hD, hDr] with w hw hwr
      calc
        _ ≤ ENNReal.ofReal (∫ t, ‖D t w‖ ^ r ∂ν) :=
          ENNReal.ofReal_le_ofReal (norm_integral_rpow_le (D := fun t => D t w) hr hw hwr)
        _ = _ := ofReal_integral_eq_lintegral_ofReal hwr
          (ae_of_all _ fun t => Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := (lintegral_lintegral_swap hjoint).symm

/-- The Lq norm of a probability average is bounded by a uniform sectional
Lq bound. The proof uses Jensen and Tonelli, not a random envelope. -/
theorem eLpNorm_average_le [SFinite μ]
    (D : T → Ω → E) (q : ℝ≥0) (hq : 1 ≤ q)
    (hjoint : AEStronglyMeasurable (Function.uncurry D) (ν.prod μ))
    (havg : AEStronglyMeasurable (fun w => ∫ t, D t w ∂ν) μ)
    (hD : ∀ᵐ w ∂μ, Integrable (fun t => D t w) ν)
    (hDr : ∀ᵐ w ∂μ, Integrable (fun t => ‖D t w‖ ^ (q : ℝ)) ν)
    (C : ℝ≥0∞) (hbound : ∀ᵐ t ∂ν, eLpNorm (D t) q μ ≤ C) :
    eLpNorm (fun w => ∫ t, D t w ∂ν) q μ ≤ C := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have he (f : Ω → E) (hf : AEStronglyMeasurable f μ) :
      (∫⁻ w, ENNReal.ofReal (‖f w‖ ^ (q : ℝ)) ∂μ) = (eLpNorm f q μ) ^ (q : ℝ) := by
    simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) q.coe_nonneg,
      ofReal_norm]
    rw [eLpNorm_nnreal_eq_eLpNorm' hq0 hf,
      lintegral_rpow_enorm_eq_rpow_eLpNorm' hqR]
  have hb : (∫⁻ w, ENNReal.ofReal (‖∫ t, D t w ∂ν‖ ^ (q : ℝ)) ∂μ) ≤ C ^ (q : ℝ) := by
    calc
      _ ≤ ∫⁻ t, ∫⁻ w, ENNReal.ofReal (‖D t w‖ ^ (q : ℝ)) ∂μ ∂ν :=
        lintegral_norm_average_rpow_le D (by exact_mod_cast hq)
          (hjoint.norm.aemeasurable.pow_const _ |>.ennreal_ofReal) hD hDr
      _ ≤ ∫⁻ _t, C ^ (q : ℝ) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hbound, hjoint.prodMk_left] with t ht hmt
        have hmt' : AEStronglyMeasurable (D t) μ := by
          simpa only [Function.uncurry] using hmt
        rw [he (D t) hmt']
        exact ENNReal.rpow_le_rpow ht q.coe_nonneg
      _ = _ := by simp
  rw [eLpNorm_nnreal_eq_lintegral hq0 havg]
  have he' : (∫⁻ w, ‖∫ t, D t w ∂ν‖ₑ ^ (q : ℝ) ∂μ) ≤ C ^ (q : ℝ) := by
    simpa only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) q.coe_nonneg,
      ofReal_norm] using hb
  calc
    _ ≤ (C ^ (q : ℝ)) ^ (1 / (q : ℝ)) := ENNReal.rpow_le_rpow he' (by positivity)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hqR.ne', ENNReal.rpow_one]

end Averaging
section Joint
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Carathéodory joint measurability after discarding a single null set of
noncontinuous sample paths. -/
theorem aestronglyMeasurable_uncurry_of_ae_continuous
    (D : ℝ → Ω → E) (hm : ∀ t, Measurable (D t))
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => D t w)) (ν : Measure ℝ) :
    AEStronglyMeasurable (Function.uncurry D) (ν.prod μ) := by
  classical
  obtain ⟨s, hs, hsm, hcont⟩ := hc.exists_measurable_mem
  let G : ℝ → Ω → E := fun t w => if w ∈ s then D t w else 0
  have hG : StronglyMeasurable (Function.uncurry G) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun w => by
        by_cases hw : w ∈ s
        · simpa only [G, ite_eq_left hw] using hcont w hw
        · simpa only [G, ite_eq_right hw] using (continuous_const : Continuous (fun _ : ℝ => (0 : E))))
      (fun t => ((hm t).piecewise hsm measurable_const).stronglyMeasurable)
  apply hG.aestronglyMeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with z hz
  exact ite_eq_left hz
end Joint

/-- Lebesgue probability measure on the interpolation parameter [0,1]. -/
def unitParameterMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance unitParameterMeasure_probability : IsProbabilityMeasure unitParameterMeasure := by
  apply isProbabilityMeasure_iff.2
  simp [unitParameterMeasure, Real.volume_Icc]

section FTC
variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Samplewise FTC written as an average on the fixed unit interval. -/
theorem slope_eq_unitAverage (F D : ℝ → E) (a δ : ℝ) (hδ : δ ≠ 0)
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : Continuous D) :
    δ⁻¹ • (F (a + δ) - F a) =
      ∫ t, D (a + δ * t) ∂unitParameterMeasure := by
  rw [unitParameterMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    intervalIntegral.integral_comp_add_mul D hδ a]
  simp only [mul_zero, add_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hD.intervalIntegrable _ _)]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The samplewise FTC and sectional higher moments control each difference
quotient in Lq. The constant is exactly the sectional Lq bound. -/
theorem eLpNorm_slope_le_of_section_moments [SFinite μ]
    (F D : ℝ → Ω → E) (a δ : ℝ) (hδ : δ ≠ 0)
    (hFm : ∀ t, AEStronglyMeasurable (F t) μ)
    (hDm : ∀ t, Measurable (D t))
    (hderiv : ∀ᵐ w ∂μ, ∀ t, HasDerivAt (fun s => F s w) (D t w) t)
    (hDc : ∀ᵐ w ∂μ, Continuous (fun t => D t w))
    (q : ℝ≥0) (hq : 1 ≤ q) (C : ℝ≥0∞)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, eLpNorm (D (a + δ * t)) q μ ≤ C) :
    eLpNorm (fun w => δ⁻¹ • (F (a + δ) w - F a w)) q μ ≤ C := by
  let A : ℝ → Ω → E := fun t w => D (a + δ * t) w
  have hAc : ∀ᵐ w ∂μ, Continuous (fun t => A t w) := hDc.mono fun w hw =>
    hw.comp (continuous_const.add (continuous_const.mul continuous_id))
  have he : (fun w => δ⁻¹ • (F (a + δ) w - F a w)) =ᵐ[μ]
      (fun w => ∫ t, A t w ∂unitParameterMeasure) := by
    filter_upwards [hderiv, hDc] with w hw hcw
    exact slope_eq_unitAverage (fun t => F t w) (fun t => D t w) a δ hδ hw hcw
  rw [eLpNorm_congr_ae he]
  apply eLpNorm_average_le A q hq
    (aestronglyMeasurable_uncurry_of_ae_continuous A (fun t => hDm _) hAc unitParameterMeasure)
    ((((hFm (a + δ)).sub (hFm a)).const_smul δ⁻¹).congr he)
  · exact hAc.mono fun w hw => hw.integrableOn_Icc
  · exact hAc.mono fun w hw =>
      ((Real.continuous_rpow_const q.coe_nonneg).comp hw.norm).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hbound t ht

/-- Every short segment issuing from a lies in any given neighborhood of a. -/
theorem eventually_unitSegment {P : ℝ → Prop} (a : ℝ) (hP : ∀ᶠ t in 𝓝 a, P t) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, P (a + δ * t) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hP
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with δ hδ
  intro t ht
  apply hball
  rw [Metric.mem_ball, Real.dist_eq]
  have hδ' : |δ| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hδ
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  calc
    |a + δ * t - a| = |δ| * |t| := by rw [add_sub_cancel_left, abs_mul]
    _ ≤ |δ| * 1 := mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
    _ < r := by simpa using hδ'

/-- A.e. C1 sample paths and uniform local higher sectional moments imply a
true derivative in Lp. The target Banach space may be the supremum-norm space
of continuous time paths. No parameter-supremum moment is assumed. -/
theorem hasDerivAt_toLp_of_samplewise_C1 [IsFiniteMeasure μ] [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) (q : ℝ≥0) (hq : 1 ≤ q) (hpq : p ≤ q)
    (hgap : 0 < 1 / p.toReal - 1 / (q : ℝ))
    (F D : ℝ → Ω → E) (a : ℝ)
    (hF : ∀ t, MemLp (F t) p μ) (hD : MemLp (D a) p μ)
    (hDm : ∀ t, Measurable (D t))
    (hderiv : ∀ᵐ w ∂μ, ∀ t, HasDerivAt (fun s => F s w) (D t w) t)
    (hDc : ∀ᵐ w ∂μ, Continuous (fun t => D t w))
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ᶠ t in 𝓝 a, eLpNorm (D t) q μ ≤ C) :
    HasDerivAt (fun t => (hF t).toLp (F t)) (hD.toLp (D a)) a := by
  apply hasDerivAt_toLp_of_quotient_higher_moment hpt hpq
    (by simpa using hgap) F (D a) a hF hD
    (hderiv.mono fun w hw => hw a) C hC
  filter_upwards [(eventually_unitSegment a hbound).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with δ hδ hδ0
  apply eLpNorm_slope_le_of_section_moments F D a δ
    (by simpa using hδ0) (fun t => (hF t).aestronglyMeasurable) hDm hderiv hDc q hq C hδ

/-- Convenient source-facing version: local L(2r) moments suffice for an Lr
 derivative, and derivative membership is inferred from the same moments. -/
theorem hasDerivAt_toLp_of_samplewise_C1_two_mul [IsFiniteMeasure μ]
    (r : ℝ≥0) [Fact (1 ≤ (r : ℝ≥0∞))]
    (F D : ℝ → Ω → E) (a : ℝ) (hF : ∀ t, MemLp (F t) r μ)
    (hDm : ∀ t, Measurable (D t))
    (hderiv : ∀ᵐ w ∂μ, ∀ t, HasDerivAt (fun s => F s w) (D t w) t)
    (hDc : ∀ᵐ w ∂μ, Continuous (fun t => D t w))
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ᶠ t in 𝓝 a, eLpNorm (D t) (2 * r : ℝ≥0) μ ≤ C) :
    ∃ hD : MemLp (D a) r μ,
      HasDerivAt (fun t => (hF t).toLp (F t)) (hD.toLp (D a)) a := by
  have hr : (1 : ℝ≥0) ≤ r := by exact_mod_cast (Fact.out : 1 ≤ (r : ℝ≥0∞))
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hr)
  have hle : r ≤ 2 * r := by
    calc
      r = 1 * r := (one_mul r).symm
      _ ≤ 2 * r := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have hq : (1 : ℝ≥0) ≤ 2 * r := hr.trans hle
  have hpq : (r : ℝ≥0∞) ≤ (2 * r : ℝ≥0) := by exact_mod_cast hle
  have hgap : 0 < 1 / (r : ℝ) - 1 / ((2 * r : ℝ≥0) : ℝ) := by
    apply sub_pos.2
    apply one_div_lt_one_div_of_lt hr0
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    linarith
  have hDq : MemLp (D a) (2 * r : ℝ≥0) μ :=
    (mem_of_mem_nhds hbound).trans_lt (lt_top_iff_ne_top.2 hC)
  have hD := hDq.mono_exponent hpq
  refine ⟨hD, ?_⟩
  exact hasDerivAt_toLp_of_samplewise_C1 ENNReal.coe_ne_top (2 * r) hq hpq
    (by simpa using hgap) F D a hF hD hDm hderiv hDc C hC hbound

end FTC

/-- Continuity of the Lp derivative follows from continuity of its sample
paths and the same local sectional higher moments. -/
theorem continuousAt_toLp_of_samplewise_continuous [IsFiniteMeasure μ] [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) (q : ℝ≥0) (hpq : p ≤ q)
    (hgap : 0 < 1 / p.toReal - 1 / (q : ℝ))
    (D : ℝ → Ω → E) (a : ℝ) (hD : ∀ t, MemLp (D t) p μ)
    (hDc : ∀ᵐ w ∂μ, ContinuousAt (fun t => D t w) a)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ᶠ t in 𝓝 a, eLpNorm (D t) q μ ≤ C) :
    ContinuousAt (fun t => (hD t).toLp (D t)) a := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D hD (D a) (hD a)).2
  exact tendsto_eLpNorm_of_ae_tendsto_eventual_higher_moment (Fact.out : 1 ≤ p)
    hpt hpq (by simpa using hgap) D (D a) (fun t => (hD t).aestronglyMeasurable)
    (hD a) C hC hbound hDc

end SineBetaBKT.FlowLpFTC
