module

public import JointMoments.Limit
public import JointMoments.FiniteIntegrability
public import JointMoments.FiniteIdentity
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Checked characteristic-function regularity at the start of Proposition 1.6. -/

open MeasureTheory Filter Set
open scoped Topology

namespace JointMoments

@[expose] public noncomputable section

abbrev principalValueHalf (C : Configuration) : ℝ := (1 / 2 : ℝ) * C.principalValue

theorem principalCharacteristic_eq_charFun (μ : ProbabilityMeasure Configuration)
    (hmeas : Measurable Configuration.principalValue) (t : ℝ) :
    principalCharacteristic μ t =
      MeasureTheory.charFun ((μ : Measure Configuration).map principalValueHalf) t := by
  unfold principalCharacteristic
  rw [MeasureTheory.charFun_apply_real]
  calc
    (∫ C, Complex.exp (Complex.I * ((t * C.principalValue / 2 : ℝ) : ℂ))
        ∂(μ : Measure Configuration)) =
      ∫ C, Complex.exp (t * principalValueHalf C * Complex.I)
        ∂(μ : Measure Configuration) := by
      apply integral_congr_ae
      filter_upwards [] with C
      congr 1
      push_cast
      ring_nf
    _ = ∫ x, Complex.exp (t * x * Complex.I)
        ∂Measure.map principalValueHalf (μ : Measure Configuration) :=
      (integral_map (μ := (μ : Measure Configuration)) (φ := principalValueHalf)
        (by
          change AEMeasurable (fun x : Configuration => (1 / 2 : ℝ) * x.principalValue)
            (μ : Measure Configuration)
          exact (hmeas.const_mul (1 / 2 : ℝ)).aemeasurable)
        (by
          change AEStronglyMeasurable (fun x : ℝ => Complex.exp (t * x * Complex.I)) _
          fun_prop)).symm

theorem principalCharacteristic_contDiff_of_fourthMoment
    (μ : ProbabilityMeasure Configuration)
    (hmeas : Measurable Configuration.principalValue)
    (hfourth : Integrable (fun C : Configuration => |C.principalValue| ^ (4 : ℕ))
      (μ : Measure Configuration)) :
    ContDiff ℝ 3 (principalCharacteristic μ) := by
  have hpv4 : MemLp Configuration.principalValue 4 (μ : Measure Configuration) := by
    apply (integrable_norm_rpow_iff hmeas.aestronglyMeasurable
      (by norm_num) (by norm_num)).mp
    simpa [Real.norm_eq_abs] using hfourth
  have hpv3 : MemLp Configuration.principalValue 3 (μ : Measure Configuration) :=
    hpv4.mono_exponent (by norm_num)
  have hhalf3 : MemLp principalValueHalf 3 (μ : Measure Configuration) := by
    change MemLp (fun C : Configuration => (1 / 2 : ℝ) • C.principalValue) 3 _
    exact hpv3.const_smul (1 / 2 : ℝ)
  have hhalfMeas : Measurable principalValueHalf := by
    change Measurable (fun x : Configuration => (1 / 2 : ℝ) * x.principalValue)
    exact hmeas.const_mul (1 / 2 : ℝ)
  have hpush : MemLp id 3 ((μ : Measure Configuration).map principalValueHalf) := by
    rw [memLp_map_measure_iff
      (show AEStronglyMeasurable (id : ℝ → ℝ)
        ((μ : Measure Configuration).map principalValueHalf) from
        (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (id : ℝ → ℝ)
          ((μ : Measure Configuration).map principalValueHalf))) hhalfMeas.aemeasurable]
    simpa using hhalf3
  have hfun : principalCharacteristic μ =
      MeasureTheory.charFun ((μ : Measure Configuration).map principalValueHalf) :=
    funext (principalCharacteristic_eq_charFun μ hmeas)
  rw [hfun]
  exact MeasureTheory.contDiff_charFun hpush

theorem principalCharacteristic_contDiff_of_prop14
    (s : ℕ) (μ : ProbabilityMeasure Configuration)
    (hs : 2 ≤ s) (hμ : IsHuaPickrellPointLaw (s : ℝ) μ)
    (hμmeas : Measurable Configuration.principalValue)
    (hprop : Proposition1_4) :
    ContDiff ℝ 3 (principalCharacteristic μ) := by
  have hsreal : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hmoment := hprop.2.1 (s : ℝ) 2 μ (by norm_num) (by
    have hs' : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith) hμ
  have hfourth : Integrable
      (fun C : Configuration => |C.principalValue| ^ (4 : ℕ)) (μ : Measure Configuration) := by
    apply hmoment.1.congr
    filter_upwards [] with C
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ C.principalValue ^ (4 : ℕ))]
  exact principalCharacteristic_contDiff_of_fourthMoment μ hμmeas hfourth

/-- The full Proposition 1.4 hypothesis supplies the actual law and the
measurability needed for the principal-value characteristic function. -/
theorem exists_principalCharacteristic_contDiff_of_prop14
    (s : ℕ) (hs : 2 ≤ s) (hprop : Proposition1_4) :
    ∃ μ : ProbabilityMeasure Configuration,
      IsHuaPickrellPointLaw (s : ℝ) μ ∧
        ContDiff ℝ 3 (principalCharacteristic μ) := by
  have hsreal : -(1 / 2 : ℝ) < (s : ℝ) := by
    have hs' : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  obtain ⟨μ, hμ, _, hmeas, _⟩ := hprop.1 (s : ℝ) hsreal
  exact ⟨μ, hμ, principalCharacteristic_contDiff_of_prop14 s μ hs hμ hmeas hprop⟩

def normalizedTraceCharacteristic (N : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  ∫ x : Row N, Complex.exp (Complex.I * ((t * normalizedTrace x / 2 : ℝ) : ℂ))
    ∂huaPickrell N s

theorem normalizedTraceCharacteristic_eq_charFun (N : ℕ) (s t : ℝ)
    (hmeas : Measurable (normalizedTrace (N := N))) :
    normalizedTraceCharacteristic N s t =
      MeasureTheory.charFun ((huaPickrell N s).map normalizedTrace) (t / 2) := by
  unfold normalizedTraceCharacteristic
  rw [MeasureTheory.charFun_apply_real]
  calc
    (∫ x : Row N, Complex.exp (Complex.I * ((t * normalizedTrace x / 2 : ℝ) : ℂ))
        ∂huaPickrell N s) =
      ∫ x : Row N, Complex.exp (((t / 2 : ℝ) : ℂ) * normalizedTrace x * Complex.I)
        ∂huaPickrell N s := by
      apply integral_congr_ae
      filter_upwards [] with x
      congr 1
      push_cast
      ring
    _ = ∫ x, Complex.exp (((t / 2 : ℝ) : ℂ) * x * Complex.I)
        ∂Measure.map normalizedTrace (huaPickrell N s) :=
      (integral_map (μ := huaPickrell N s) (φ := normalizedTrace)
        hmeas.aemeasurable
        (by
          change AEStronglyMeasurable (fun x : ℝ => Complex.exp (((t / 2 : ℝ) : ℂ) * x * Complex.I)) _
          fun_prop)).symm

theorem normalizedTraceCharacteristic_contDiff_of_fourthMoment
    (N : ℕ) (s : ℝ) [IsProbabilityMeasure (huaPickrell N s)]
    (hfourth : Integrable (fun x : Row N => |normalizedTrace x| ^ (4 : ℕ))
      (huaPickrell N s)) :
    ContDiff ℝ 3 (normalizedTraceCharacteristic N s) := by
  have htrace : Measurable (normalizedTrace (N := N)) := by
    unfold normalizedTrace traceSum
    fun_prop
  have hM4 : MemLp (normalizedTrace (N := N)) 4 (huaPickrell N s) := by
    apply (integrable_norm_rpow_iff htrace.aestronglyMeasurable
      (by norm_num) (by norm_num)).mp
    simpa [Real.norm_eq_abs] using hfourth
  have hM3 : MemLp (normalizedTrace (N := N)) 3 (huaPickrell N s) :=
    hM4.mono_exponent (by norm_num)
  have hpush : MemLp id 3 ((huaPickrell N s).map normalizedTrace) := by
    rw [memLp_map_measure_iff
      (show AEStronglyMeasurable (id : ℝ → ℝ)
        ((huaPickrell N s).map normalizedTrace) from
        (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (id : ℝ → ℝ)
          ((huaPickrell N s).map normalizedTrace))) htrace.aemeasurable]
    simpa using hM3
  have hfun : normalizedTraceCharacteristic N s =
      fun t => MeasureTheory.charFun ((huaPickrell N s).map normalizedTrace) (t / 2) :=
    funext (normalizedTraceCharacteristic_eq_charFun N s · htrace)
  rw [hfun]
  exact (MeasureTheory.contDiff_charFun hpush).comp (by fun_prop)

theorem normalizedTraceCharacteristic_contDiff_of_integer_parameter
    (N s : ℕ) (hs : 2 ≤ s) (hN : 0 < N)
    (hfinite : HuaPickrellFiniteLaw) :
    ContDiff ℝ 3 (normalizedTraceCharacteristic N (s : ℝ)) := by
  have hsreal : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  letI : IsProbabilityMeasure (huaPickrell N (s : ℝ)) :=
    hfinite N (s : ℝ) hN (by linarith)
  have hfourth : Integrable
      (fun x : Row N => |normalizedTrace x| ^ (4 : ℕ)) (huaPickrell N (s : ℝ)) := by
    have hraw := integrable_huaPickrellWeight_mul_abs_trace_rpow N (s : ℝ) 4
      hN (by linarith) (by norm_num) (by nlinarith)
    have hrest : Integrable
        (fun x : Row N => traceWeightedDensity (s : ℝ) 2 x)
        (volume.restrict (descendingChamber N)) := by
      simpa [traceWeightedDensity, show (2 : ℝ) * 2 = 4 by ring] using hraw.restrict
    have hi := (integrable_traceRpowMoment_iff (N := N) (s : ℝ) 2 (by linarith)).2 hrest
    have htraceM4 : MemLp (traceSum (N := N)) 4 (huaPickrell N (s : ℝ)) := by
      have htraceSum : Measurable (traceSum (N := N)) := by
        unfold traceSum
        fun_prop
      apply (integrable_norm_rpow_iff htraceSum.aestronglyMeasurable
        (by norm_num) (by norm_num)).mp
      simpa [Real.norm_eq_abs, show (2 : ℝ) * 2 = 4 by ring] using hi
    have hnormM4 : MemLp (normalizedTrace (N := N)) 4 (huaPickrell N (s : ℝ)) := by
      unfold normalizedTrace
      have hscale : (fun x : Row N => traceSum x / (N : ℝ)) =
          fun x => (N : ℝ)⁻¹ • traceSum x := by
        funext x
        simp [div_eq_mul_inv, smul_eq_mul, mul_comm]
      rw [hscale]
      exact htraceM4.const_smul ((N : ℝ)⁻¹)
    have hnormI := hnormM4.integrable_norm_pow (p := 4) (by norm_num)
    simpa [Real.norm_eq_abs] using hnormI
  exact normalizedTraceCharacteristic_contDiff_of_fourthMoment N (s : ℝ) hfourth

theorem continuous_real_part_positive_on_small_interval
    (f : ℝ → ℂ) (hf : ContinuousAt f 0) (h0 : f 0 = 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Icc 0 T, 0 < (f t).re := by
  have hreal : ContinuousAt (fun t : ℝ => (f t).re) 0 := Complex.continuous_re.continuousAt.comp hf
  have h0r : (f 0).re = 1 := by rw [h0]; rfl
  have h0mem : (fun t : ℝ => (f t).re) 0 ∈ Ioi 0 := by
    change 0 < (f 0).re
    rw [h0]
    exact zero_lt_one
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (f t).re :=
    hreal.eventually (isOpen_Ioi.mem_nhds h0mem)
  obtain ⟨ε, hε, heps⟩ := Metric.eventually_nhds_iff.mp hpos
  refine ⟨ε / 2, by positivity, ?_⟩
  intro t ht
  apply heps
  have hdist : dist t 0 = t := by simp [abs_of_nonneg ht.1]
  rw [hdist]
  nlinarith [hε, ht.2]

/-- Each limiting characteristic function is positive in real part on an
interval to the right of the origin. -/
theorem principalCharacteristic_positive_on_small_interval
    (s : ℕ) (μ : ProbabilityMeasure Configuration) (hs : 2 ≤ s)
    (hμ : IsHuaPickrellPointLaw (s : ℝ) μ)
    (hmeas : Measurable Configuration.principalValue) (hprop : Proposition1_4) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Icc 0 T, 0 < (principalCharacteristic μ t).re := by
  have hC3 := principalCharacteristic_contDiff_of_prop14 s μ hs hμ hmeas hprop
  have hzero : principalCharacteristic μ 0 = 1 := by
    unfold principalCharacteristic
    simp [integral_const, MeasureTheory.Measure.real]
  exact continuous_real_part_positive_on_small_interval
    (principalCharacteristic μ) hC3.continuous.continuousAt hzero

theorem normalizedTraceCharacteristic_zero
    (N : ℕ) (s : ℝ) [IsProbabilityMeasure (huaPickrell N s)] :
    normalizedTraceCharacteristic N s 0 = 1 := by
  unfold normalizedTraceCharacteristic
  simp [integral_const, MeasureTheory.Measure.real]

theorem normalizedTraceCharacteristic_positive_on_small_interval
    (N : ℕ) (s : ℝ) [IsProbabilityMeasure (huaPickrell N s)]
    (hfourth : Integrable (fun x : Row N => |normalizedTrace x| ^ (4 : ℕ))
      (huaPickrell N s)) :
    ∃ T : ℝ, 0 < T ∧
      ∀ t ∈ Icc 0 T, 0 < (normalizedTraceCharacteristic N s t).re := by
  have hC3 := normalizedTraceCharacteristic_contDiff_of_fourthMoment N s hfourth
  exact continuous_real_part_positive_on_small_interval
    (normalizedTraceCharacteristic N s) hC3.continuous.continuousAt
    (normalizedTraceCharacteristic_zero N s)

end

end JointMoments
