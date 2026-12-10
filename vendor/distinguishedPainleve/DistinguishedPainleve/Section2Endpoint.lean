import DistinguishedPainleve.Section2
import JointMoments.PaperTheorem1_2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DistinguishedPainleve

noncomputable section

/-- The absolute moments needed for the two separate thresholds in (17). -/
theorem integrable_xLaw_abs_pow (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (k : ℕ) (hk : (k : ℝ) < 2 * s + 1) :
    Integrable (fun x : ℝ => |x| ^ k) (xLaw s hs).toMeasure := by
  have h := (JointMoments.normalizedTrace_moment_limit s ((k : ℝ) / 2)
    (JointMoments.huaPickrellConfiguration s hs) hs (by positivity)
    (by linarith) (JointMoments.huaPickrellConfiguration_isPointLaw s hs)).1
  rw [xLaw, ProbabilityMeasure.toMeasure_map, integrable_map_measure
    (by fun_prop) JointMoments.Configuration.measurable_principalValue.aemeasurable]
  simpa [Function.comp_def, show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring,
    Real.rpow_natCast] using h

private theorem memLp_id_of_abs_pow {μ : Measure ℝ} {k : ℕ} (hk : k ≠ 0)
    (hint : Integrable (fun x : ℝ => |x| ^ k) μ) : MemLp (id : ℝ → ℝ) k μ := by
  apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
    (by exact_mod_cast hk) (by simp)).mp
  simpa [Real.norm_eq_abs, Real.rpow_natCast] using hint

private theorem contDiff_halfCharFun {μ : Measure ℝ} [IsFiniteMeasure μ] {k : ℕ}
    (hk : k ≠ 0) (hint : Integrable (fun x : ℝ => |x| ^ k) μ) :
    ContDiff ℝ k (fun t : ℝ => charFun μ (t / 2)) :=
  (contDiff_charFun (memLp_id_of_abs_pow hk hint)).comp (by fun_prop)

/-- Regularity at the origin comes from moments, using the scale in (14). -/
theorem contDiff_phi_of_moment (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (k : ℕ) (hk0 : k ≠ 0) (hk : (k : ℝ) < 2 * s + 1) :
    ContDiff ℝ k (phi s hs) := by
  rw [funext (phi_eq_charFun s hs)]
  exact contDiff_halfCharFun hk0 (integrable_xLaw_abs_pow s hs k hk)

private theorem deriv_zero_of_even {f : ℝ → ℝ} (he : Function.Even f)
    (hf : DifferentiableAt ℝ f 0) : deriv f 0 = 0 := by
  have h : HasDerivAt f (deriv f 0) 0 := hf.hasDerivAt
  have hneg : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by simpa only [neg_zero] using h
  have hc : HasDerivAt (fun t => f (-t)) (deriv f 0 * -1) 0 :=
    hneg.comp 0 ((hasDerivAt_id (0 : ℝ)).neg)
  rw [funext he, mul_neg_one] at hc
  linarith [h.unique hc]

private theorem contDiffOn_logPhi (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (k : ℕ) (hk0 : k ≠ 0) (hk : (k : ℝ) < 2 * s + 1) :
    ContDiffOn ℝ k (fun t => Real.log (phi s hs t).re) {t | (phi s hs t).re ≠ 0} :=
  fun _ ht => ((Complex.reCLM.contDiff.comp
    (contDiff_phi_of_moment s hs k hk0 hk)).contDiffAt.log ht).contDiffWithinAt

/-- The first boundary condition of (17) uses (s>0). -/
theorem tau_continuousAt_zero (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (hpos : 0 < s) :
    ContinuousAt (tau s hs) 0 ∧ tau s hs 0 = 0 := by
  let S : Set ℝ := {t | (phi s hs t).re ≠ 0}
  have hc := contDiff_phi_of_moment s hs 1 (by decide) (by simp; linarith)
  have ho : IsOpen S := isOpen_ne.preimage (Complex.continuous_re.comp hc.continuous)
  have h0 : (0 : ℝ) ∈ S := by simp [S, phi_zero]
  have hlog := contDiffOn_logPhi s hs 1 (by decide) (by simp; linarith)
  have hd := hlog.deriv_of_isOpen (m := 0) ho (by norm_num)
  have hcont := (hd.contDiffAt (ho.mem_nhds h0)).continuousAt
  exact ⟨continuousAt_id.mul hcont, by simp [tau]⟩

/-- The second moment gives a differentiable logarithmic derivative near
zero. For an even characteristic function its value at zero vanishes. -/
theorem scaledLogDerivative_hasDerivAt_zero {U : ℝ → ℂ} (hc : ContDiff ℝ 2 U)
    (h0 : U 0 = 1) (he : Function.Even U) :
    HasDerivAt (fun t => t * deriv (fun u => Real.log (U u).re) t) 0 0 := by
  let L : ℝ → ℝ := fun t => Real.log (U t).re
  let S : Set ℝ := {t | (U t).re ≠ 0}
  have ho : IsOpen S := isOpen_ne.preimage (Complex.continuous_re.comp hc.continuous)
  have h0' : (0 : ℝ) ∈ S := by simp [S, h0]
  have hlog : ContDiffOn ℝ 2 L S := fun _ ht =>
    ((Complex.reCLM.contDiff.comp hc).contDiffAt.log ht).contDiffWithinAt
  have hlocal := hlog.contDiffAt (ho.mem_nhds h0')
  have hEven : Function.Even L := fun t => congrArg (fun z : ℂ => Real.log z.re) (he t)
  have hL0 : deriv L 0 = 0 :=
    deriv_zero_of_even hEven (hlocal.differentiableAt (by norm_num))
  have hd := hlog.deriv_of_isOpen (m := 1) ho (by norm_num)
  have hD := (hd.contDiffAt (ho.mem_nhds h0')).differentiableAt (by norm_num)
  change HasDerivAt (id * deriv L) 0 0
  simpa [hL0] using (hasDerivAt_id (0 : ℝ)).mul hD.hasDerivAt

/-- The second boundary condition of (17) uses (s>1/2). -/
theorem tau_hasDerivAt_zero (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (hpos : 1 / 2 < s) :
    HasDerivAt (tau s hs) 0 0 := by
  have hc : ContDiff ℝ 2 (phi s hs) := by
    exact mod_cast contDiff_phi_of_moment s hs 2 (by decide) (by simp; linarith)
  exact scaledLogDerivative_hasDerivAt_zero hc (phi_zero s hs) (phi_even s hs)

private def finiteRowLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    ProbabilityMeasure (JointMoments.Row (n + 1)) :=
  ⟨JointMoments.huaPickrell (n + 1) s, JointMoments.huaPickrellFiniteLaw _ s (Nat.succ_pos n) hs⟩

/-- The probability law of the normalized trace in (35). -/
def finiteTraceLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) : ProbabilityMeasure ℝ :=
  (finiteRowLaw s hs n).map JointMoments.normalizedTrace

theorem finiteTraceLaw_toMeasure (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (finiteTraceLaw s hs n).toMeasure =
      (JointMoments.huaPickrell (n + 1) s).map JointMoments.normalizedTrace :=
  ProbabilityMeasure.toMeasure_map _

private theorem measurable_normalizedTrace (N : ℕ) :
    Measurable (JointMoments.normalizedTrace (N := N)) := by
  unfold JointMoments.normalizedTrace JointMoments.traceSum
  fun_prop

theorem tendsto_finiteTraceLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    Tendsto (finiteTraceLaw s hs) atTop (𝓝 (xLaw s hs)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  convert tendsto_finiteTrace s hs f using 2
  rw [finiteTraceLaw_toMeasure, integral_map
    (measurable_normalizedTrace _).aemeasurable f.continuous.aestronglyMeasurable]

theorem finiteTraceLaw_charFun (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    JointMoments.normalizedTraceCharacteristic (n + 1) s =
      fun t => charFun (finiteTraceLaw s hs n).toMeasure (t / 2) := by
  funext t
  rw [finiteTraceLaw_toMeasure]
  exact JointMoments.normalizedTraceCharacteristic_eq_charFun _ _ _ (measurable_normalizedTrace _)

private theorem integrable_finiteTraceLaw_abs_pow (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (k : ℕ) (hk : (k : ℝ) < 2 * s + 1) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k) (finiteTraceLaw s hs n).toMeasure := by
  rw [finiteTraceLaw_toMeasure, integrable_map_measure
    (by fun_prop) (measurable_normalizedTrace _).aemeasurable]
  simpa [Function.comp_def, show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring,
    Real.rpow_natCast] using JointMoments.integrable_normalizedTrace_absRpow s ((k : ℝ) / 2) hs
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith) n

theorem contDiff_finitePhi_of_moment (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (k : ℕ) (hk0 : k ≠ 0) (hk : (k : ℝ) < 2 * s + 1) (n : ℕ) :
    ContDiff ℝ k (JointMoments.normalizedTraceCharacteristic (n + 1) s) := by
  rw [finiteTraceLaw_charFun s hs n]
  exact contDiff_halfCharFun hk0 (integrable_finiteTraceLaw_abs_pow s hs k hk n)

/-- The uniform integrability used in (57), on the scalar pushforward laws. -/
theorem finiteTraceLaw_uniform_abs_pow_tails (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (k : ℕ) (hk : (k : ℝ) < 2 * s + 1) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (∫ x in {x : ℝ | R < |x| ^ k}, |x| ^ k ∂(finiteTraceLaw s hs n).toMeasure) ≤ ε := by
  intro ε hε
  obtain ⟨R, hR, htail⟩ := JointMoments.normalizedTrace_uniform_tails s ((k : ℝ) / 2)
    (JointMoments.huaPickrellConfiguration s hs) hs (by positivity) (by linarith)
    (JointMoments.huaPickrellConfiguration_isPointLaw s hs) ε hε
  refine ⟨R, hR, fun n => ?_⟩
  have hm : MeasurableSet {x : ℝ | R < |x| ^ k} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [finiteTraceLaw_toMeasure,
    setIntegral_map hm (by fun_prop) (measurable_normalizedTrace _).aemeasurable]
  simpa [Set.preimage, show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast] using htail n

private theorem tendsto_integral_of_domination {P : ℕ → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hweak : Tendsto P atTop (𝓝 Q)) (hint : ∀ n, Integrable w (P n).toMeasure)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (∫ x in {x : ℝ | R < w x}, w x ∂(P n).toMeasure) ≤ ε)
    {g : ℝ → ℝ} (hg : Continuous g) (hgw : ∀ x, |g x| ≤ w x) :
    Tendsto (fun n => ∫ x, g x ∂(P n).toMeasure) atTop (𝓝 (∫ x, g x ∂Q.toMeasure)) := by
  have hw₀ (x : ℝ) : 0 ≤ w x := (abs_nonneg _).trans (hgw x)
  have hconv {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) (hfw : ∀ x, f x ≤ w x) :
      Integrable f Q.toMeasure ∧
        Tendsto (fun n => ∫ x, f x ∂(P n).toMeasure) atTop (𝓝 (∫ x, f x ∂Q.toMeasure)) := by
    have hfi (n : ℕ) : Integrable f (P n).toMeasure :=
      (hint n).mono' hf.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa [Real.norm_of_nonneg (hf₀ x)] using hfw x)
    apply JointMoments.tendsto_integral_of_weak_uniform_tails f hf hf₀ hweak hfi
    intro ε hε
    obtain ⟨R, hR, hRtail⟩ := htail ε hε
    refine ⟨R, hR, fun n => ?_⟩
    have hm : MeasurableSet {x | R < f x} := measurableSet_lt measurable_const hf.measurable
    calc
      _ ≤ ∫ x in {x | R < f x}, w x ∂(P n).toMeasure :=
        setIntegral_mono_on (hfi n).integrableOn (hint n).integrableOn hm (fun x _ => hfw x)
      _ ≤ ∫ x in {x | R < w x}, w x ∂(P n).toMeasure :=
        setIntegral_mono_set (hint n).integrableOn (Eventually.of_forall hw₀)
          (Eventually.of_forall fun x hx => (show R < f x from hx).trans_le (hfw x))
      _ ≤ ε := hRtail n
  let f := fun x => (g x + w x) / 2
  have hf : Continuous f := (hg.add hw).div_const 2
  have hf₀ (x : ℝ) : 0 ≤ f x := by dsimp [f]; linarith [(abs_le.mp (hgw x)).1]
  have hfw (x : ℝ) : f x ≤ w x := by dsimp [f]; linarith [(abs_le.mp (hgw x)).2]
  obtain ⟨hW, hWlim⟩ := hconv hw hw₀ (fun _ => le_rfl)
  obtain ⟨hF, hFlim⟩ := hconv hf hf₀ hfw
  have hreconstruct (μ : Measure ℝ) (hI : Integrable w μ) :
      (∫ x, g x ∂μ) = 2 * (∫ x, f x ∂μ) - ∫ x, w x ∂μ := by
    have hfi : Integrable f μ :=
      hI.mono' hf.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa [Real.norm_of_nonneg (hf₀ x)] using hfw x)
    rw [← integral_const_mul, ← integral_sub (hfi.const_mul 2) hI]
    congr 1
    funext x
    dsimp [f]
    ring
  simpa only [hreconstruct _ hW, funext fun n => hreconstruct _ (hint n)] using
    (hFlim.const_mul 2).sub hWlim

private theorem tendsto_integral_fourier_weight (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (k : ℕ) (hk : (k : ℝ) < 2 * s + 1) (t : ℝ) :
    let g := fun x : ℝ =>
      ((x / 2 : ℝ) : ℂ) ^ k * Complex.exp (((t * (x / 2) : ℝ) : ℂ) * Complex.I)
    Tendsto (fun n => ∫ x, g x ∂(finiteTraceLaw s hs n).toMeasure) atTop
      (𝓝 (∫ x, g x ∂(xLaw s hs).toMeasure)) := by
  dsimp only
  let g := fun x : ℝ =>
    ((x / 2 : ℝ) : ℂ) ^ k * Complex.exp (((t * (x / 2) : ℝ) : ℂ) * Complex.I)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hbound (x : ℝ) : ‖g x‖ ≤ |x| ^ k := by
    simp only [g, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_self (abs_nonneg _) (by norm_num)
  have hInt (μ : Measure ℝ) (h : Integrable (fun x : ℝ => |x| ^ k) μ) : Integrable g μ :=
    h.mono' hg.aestronglyMeasurable (Eventually.of_forall hbound)
  have hreal {f : ℝ → ℝ} (hf : Continuous f) (hfBound : ∀ x, |f x| ≤ |x| ^ k) :=
    tendsto_integral_of_domination (continuous_abs.pow k) (tendsto_finiteTraceLaw s hs)
      (integrable_finiteTraceLaw_abs_pow s hs k hk)
      (finiteTraceLaw_uniform_abs_pow_tails s hs k hk) hf hfBound
  have hRe := hreal (Complex.continuous_re.comp hg)
    (fun x => (Complex.abs_re_le_norm (g x)).trans (hbound x))
  have hIm := hreal (Complex.continuous_im.comp hg)
    (fun x => (Complex.abs_im_le_norm (g x)).trans (hbound x))
  have hsplit (μ : Measure ℝ) (hi : Integrable g μ) :
      (∫ x, g x ∂μ) =
        ((∫ x, (g x).re ∂μ : ℝ) : ℂ) + ((∫ x, (g x).im ∂μ : ℝ) : ℂ) * Complex.I :=
    (integral_re_add_im hi).symm
  change Tendsto (fun n => ∫ x, g x ∂(finiteTraceLaw s hs n).toMeasure) atTop
    (𝓝 (∫ x, g x ∂(xLaw s hs).toMeasure))
  rw [hsplit _ (hInt _ (integrable_xLaw_abs_pow s hs k hk))]
  simp_rw [hsplit _ (hInt _ (integrable_finiteTraceLaw_abs_pow s hs k hk _))]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hRe).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hIm).mul_const Complex.I)

private theorem iteratedDeriv_halfCharFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (k : ℕ) (hk : k ≠ 0) (hint : Integrable (fun x : ℝ => |x| ^ k) μ) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ => charFun μ (u / 2)) t =
      Complex.I ^ k * ∫ x, ((x / 2 : ℝ) : ℂ) ^ k *
        Complex.exp (((t * (x / 2) : ℝ) : ℂ) * Complex.I) ∂μ := by
  let a : ℝ → ℝ := fun x => (1 / 2 : ℝ) * x
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hLp := memLp_id_of_abs_pow hk hint
  have haph : MemLp (id : ℝ → ℝ) k (μ.map a) := by
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable ha.aemeasurable]
    exact hLp.const_smul (1 / 2 : ℝ)
  have hchar : (fun u : ℝ => charFun μ (u / 2)) = charFun (μ.map a) := by
    funext u
    change charFun μ (u / 2) = charFun (μ.map (fun x => (1 / 2 : ℝ) * x)) u
    rw [charFun_map_mul]
    congr 1
    ring
  rw [hchar, iteratedDeriv_charFun haph, integral_map ha.aemeasurable (by fun_prop)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [show a x = x / 2 by dsimp [a]; ring]
  push_cast
  rfl

/-- The characteristic-function derivative convergence preceding (57), for
each integer order in the absolute-moment range, including both endpoints. -/
theorem tendsto_iteratedDeriv_finitePhi_of_moment (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (k : ℕ) (hk : (k : ℝ) < 2 * s + 1) (t : ℝ) :
    Tendsto (fun n => iteratedDeriv k (JointMoments.normalizedTraceCharacteristic (n + 1) s) t)
      atTop (𝓝 (iteratedDeriv k (phi s hs) t)) := by
  by_cases hk0 : k = 0
  · simpa [hk0] using tendsto_finitePhi s hs t
  have hphi : phi s hs = fun u => charFun (xLaw s hs).toMeasure (u / 2) :=
    funext (phi_eq_charFun s hs)
  rw [hphi, iteratedDeriv_halfCharFun k hk0 (integrable_xLaw_abs_pow s hs k hk)]
  apply ((tendsto_integral_fourier_weight s hs k hk t).const_mul (Complex.I ^ k)).congr
  intro n
  rw [finiteTraceLaw_charFun s hs n,
    iteratedDeriv_halfCharFun k hk0 (integrable_finiteTraceLaw_abs_pow s hs k hk n)]

end

end DistinguishedPainleve
