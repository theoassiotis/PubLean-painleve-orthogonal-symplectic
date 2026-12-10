import JointMoments.CharacteristicLimitRegularity
import JointMoments.PaperTraceRationality
import JointMoments.TraceReflection
import JointMoments.ISDEPositiveMoments
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Local regularity, reality and initial values in Proposition 1.6 of
arXiv:2005.13961v2. -/

open Filter MeasureTheory Set
open scoped Topology

namespace JointMoments

noncomputable section

/-- Pointwise convergence of the characteristic functions with the factor
of one half in Proposition 1.6, by the bounded continuous tests of Theorem 2.2. -/
theorem tendsto_normalizedTraceCharacteristic (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) (t : ℝ) :
    Tendsto (fun n : ℕ => normalizedTraceCharacteristic (n + 1) s t) atTop
      (𝓝 (principalCharacteristic μ t)) := by
  let ρ (n : ℕ) : ProbabilityMeasure (Row (n + 1)) :=
    ⟨huaPickrell (n + 1) s, huaPickrellFiniteLaw _ s (Nat.succ_pos n) hs⟩
  let P (n : ℕ) := (ρ n).map (normalizedTrace (N := n + 1))
  let Q := μ.map Configuration.principalValue
  have hT (n : ℕ) : Measurable (normalizedTrace (N := n + 1)) := by unfold normalizedTrace traceSum; fun_prop
  have hWeak : Tendsto P atTop (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have h₁ (n : ℕ) : (∫ u, g u ∂(P n).toMeasure) = ∫ x, g (normalizedTrace x) ∂huaPickrell (n + 1) s :=
      integral_map (hT n).aemeasurable g.continuous.measurable.aestronglyMeasurable
    have h₂ : (∫ u, g u ∂Q.toMeasure) = ∫ C, g C.principalValue ∂μ.toMeasure :=
      integral_map Configuration.measurable_principalValue.aemeasurable g.continuous.measurable.aestronglyMeasurable
    simpa only [h₁, h₂] using theorem2_2.2 s μ hs hμ g
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hWeak
    (BoundedContinuousFunction.innerProbChar (t / 2))
  simp only [← charFun_eq_integral_innerProbChar] at ht
  have h₁ (n : ℕ) : charFun (P n).toMeasure (t / 2) = normalizedTraceCharacteristic (n + 1) s t :=
    (normalizedTraceCharacteristic_eq_charFun (n + 1) s t (hT n)).symm
  have h₂ : charFun Q.toMeasure (t / 2) = principalCharacteristic μ t :=
    (principalCharacteristic_eq_principalValue_charFun μ t).symm
  simpa only [h₁, h₂] using ht

private theorem realPart_halfCharacteristic_ge {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (X : α → ℝ) (hX : Measurable X)
    (hI : Integrable (fun x => |X x|) P) (t : ℝ) (ht : 0 ≤ t) :
    1 - (t / 2) * (∫ x, |X x| ∂P) ≤
      (∫ x, Complex.exp (Complex.I * ((t * X x / 2 : ℝ) : ℂ)) ∂P).re := by
  let f := fun x => Complex.exp (Complex.I * ((t * X x / 2 : ℝ) : ℂ))
  have hm : Measurable f := by unfold f; fun_prop
  have hInt : Integrable f P := Integrable.of_bound hm.aestronglyMeasurable 1 (by
    filter_upwards [] with x
    simp [f, Complex.norm_exp, Complex.mul_re])
  have hSub : (∫ x, f x ∂P) - 1 = ∫ x, f x - 1 ∂P := by
    rw [integral_sub hInt (integrable_const 1)]
    simp
  have hb : ‖(∫ x, f x ∂P) - 1‖ ≤ (t / 2) * (∫ x, |X x| ∂P) := by
    rw [hSub, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hI.const_mul (t / 2))
    filter_upwards [] with x
    calc
      _ ≤ ‖t * X x / 2‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = (t / 2) * |X x| := by rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg ht]; norm_num; ring
  have hr := Complex.abs_re_le_norm ((∫ x, f x ∂P) - 1)
  simp only [Complex.sub_re, Complex.one_re] at hr
  linarith [(neg_le_of_abs_le (hr.trans hb))]

/-- A single interval of positive real parts for all finite ranks and the
limit, using the uniform first absolute moment from (17). -/
theorem traceCharacteristic_common_positive_interval (s : ℕ) (hs : 2 ≤ s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw (s : ℝ) μ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Icc 0 T,
      0 < (principalCharacteristic μ t).re ∧
        ∀ n : ℕ, 0 < (normalizedTraceCharacteristic (n + 1) (s : ℝ) t).re := by
  have hsℝ : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs' : -(1 / 2 : ℝ) < (s : ℝ) := by linarith
  let K := ∫ x, |x| ∂pearsonIV (s : ℝ)
  have hK : 0 ≤ K := integral_nonneg fun _ => abs_nonneg _
  let T := 1 / (K + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro t ht
  have hTK : T * K ≤ 1 := by
    dsimp [T]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hFin (n : ℕ) : (1 / 2 : ℝ) ≤ (normalizedTraceCharacteristic (n + 1) (s : ℝ) t).re := by
    have hMom := normalizedTrace_rpow_le_pearsonIV (s : ℝ) 1 hs' le_rfl (by linarith) n
    simp only [Real.rpow_one] at hMom
    have hMeas : Measurable (normalizedTrace (N := n + 1)) := by unfold normalizedTrace traceSum; fun_prop
    haveI := huaPickrellFiniteLaw (n + 1) (s : ℝ) (Nat.succ_pos n) hs'
    have hb := realPart_halfCharacteristic_ge _ _ hMeas hMom.1 t ht.1
    have hk := mul_le_mul_of_nonneg_left hMom.2 (div_nonneg ht.1 (by norm_num : (0 : ℝ) ≤ 2))
    change 1 - t / 2 * (∫ x, |normalizedTrace x| ∂huaPickrell (n + 1) (s : ℝ)) ≤
      (normalizedTraceCharacteristic (n + 1) (s : ℝ) t).re at hb
    have htk := (mul_le_mul_of_nonneg_right ht.2 hK).trans hTK
    change (t / 2) * (∫ x, |normalizedTrace x| ∂huaPickrell (n + 1) (s : ℝ)) ≤ (t / 2) * K at hk
    linarith
  have hLim := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_normalizedTraceCharacteristic (s : ℝ) hs' μ hμ t)
  have hP : (1 / 2 : ℝ) ≤ (principalCharacteristic μ t).re :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Eventually.of_forall hFin)
  exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hP,
    fun n => (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hFin n)⟩

private theorem deriv_even_at_zero {f : ℝ → ℝ} (he : Function.Even f) (hf : DifferentiableAt ℝ f 0) :
    deriv f 0 = 0 := by
  have h₁ : HasDerivAt f (deriv f 0) 0 := hf.hasDerivAt
  have h₂ : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by simpa only [neg_zero] using h₁
  have h₃ : HasDerivAt (fun t => f (-t)) (deriv f 0 * -1) 0 :=
    h₂.comp 0 (hasDerivAt_id (0 : ℝ)).neg
  have hh : (fun t => f (-t)) = f := funext he
  rw [hh, mul_neg_one] at h₃
  linarith [h₁.unique h₃]

/-- The exact principal characteristic function is real and positive near
zero, and its scaled logarithmic derivative is twice continuously differentiable
there with both initial values zero. -/
theorem xi_local_regularity_and_initial (s : ℕ) (μ : ProbabilityMeasure Configuration) (hs : 2 ≤ s)
    (hμ : IsHuaPickrellPointLaw (s : ℝ) μ) :
    ∃ T : ℝ, 0 < T ∧
      (∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 (xi μ) t) ∧
      (∀ t ∈ Icc 0 T, (principalCharacteristic μ t).im = 0 ∧ 0 < (principalCharacteristic μ t).re) ∧
      xi μ 0 = 0 ∧ deriv (xi μ) 0 = 0 := by
  have hsℝ : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs' : -(1 / 2 : ℝ) < (s : ℝ) := by linarith
  have hC := principalCharacteristic_contDiff_of_prop14 s μ hs hμ
    Configuration.measurable_principalValue proposition1_4
  obtain ⟨T, hT, hPos⟩ := principalCharacteristic_positive_on_small_interval s μ hs hμ
    Configuration.measurable_principalValue proposition1_4
  let f : ℝ → ℝ := fun t => (principalCharacteristic μ t).re
  let L : ℝ → ℝ := fun t => Real.log (f t)
  let S : Set ℝ := {t | 0 < f t}
  have hReal : ContDiff ℝ 3 f := Complex.reCLM.contDiff.comp hC
  have hOpen : IsOpen S := isOpen_lt continuous_const hReal.continuous
  have hLog : ContDiffOn ℝ 3 L S := fun t ht =>
    (hReal.contDiffAt.log (ne_of_gt ht)).contDiffWithinAt
  have hD : ContDiffOn ℝ 2 (deriv L) S := hLog.deriv_of_isOpen hOpen (by norm_num)
  have hXi : ContDiffOn ℝ 2 (xi μ) S := by
    change ContDiffOn ℝ 2 (fun t => t * deriv L t) S
    exact contDiff_id.contDiffOn.mul hD
  have hZ : (0 : ℝ) ∈ S := hPos 0 ⟨le_rfl, hT.le⟩
  have hEven : Function.Even L := fun t =>
    congrArg (fun c : ℂ => Real.log c.re) (principalCharacteristic_even (s : ℝ) hs' μ hμ t)
  have hLogAt : DifferentiableAt ℝ L 0 := (hReal.contDiffAt.log (ne_of_gt hZ)).differentiableAt (by norm_num)
  have hDL₀ : deriv L 0 = 0 := deriv_even_at_zero hEven hLogAt
  have hDAt : DifferentiableAt ℝ (deriv L) 0 :=
    (hD.contDiffAt (hOpen.mem_nhds hZ)).differentiableAt (by norm_num)
  refine ⟨T, hT, fun t ht => hXi.contDiffAt (hOpen.mem_nhds (hPos t ht)),
    fun t ht => ⟨principalCharacteristic_im_eq_zero (s : ℝ) hs' μ hμ t, hPos t ht⟩, ?_, ?_⟩
  · simp [xi]
  · change deriv (id * deriv L) 0 = 0
    simpa only [id_eq, one_mul, zero_mul, add_zero, hDL₀] using
      ((hasDerivAt_id (0 : ℝ)).mul hDAt.hasDerivAt).deriv

end
end JointMoments
