import JointMoments.ExteriorFredholmRatio
import JointMoments.ExteriorTraceBound

/-! Every bounded annular test inside the void radius satisfies the
absolute diagonal hypothesis of the signed series after a small scalar
rescaling. This gives the interval of test parameters for the conditional
generating functional. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace JointMoments
noncomputable section

theorem exists_pos_exteriorVoidMark_diagonal_lt_one {s R ε : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hε : 0 < ε) (hεR : ε ≤ R)
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (hfs : ∀ x, ¬ (ε < |x| ∧ |x| ≤ R) → f x = 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      Integrable (fun x : ℝ => |exteriorVoidMark R (fun y => t * f y) x| * huaPickrellKernel s x x) ∧
      (∫ x : ℝ, |exteriorVoidMark R (fun y => t * f y) x| * huaPickrellKernel s x x) < 1 := by
  let D : ℝ → ℝ := fun x => huaPickrellKernel s x x
  let E : Set ℝ := {x | R < |x|}
  let S : Set ℝ := {x | ε < |x|}
  have hEm : MeasurableSet E := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hSm : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hDm : Measurable D := (measurable_huaPickrellKernel s).comp (measurable_id.prodMk measurable_id)
  have hD (x : ℝ) : 0 ≤ D x := by
    by_cases hx : x = 0
    · subst x; simp [D, huaPickrellKernel_zero_left]
    · exact huaPickrellKernel_diagonal_nonneg s hs hx
  have hDnonneg (m : Measure ℝ) : 0 ≤ᵐ[m] D := Eventually.of_forall hD
  have hSE : (∫⁻ x in S, ENNReal.ofReal (D x)) < ∞ := by
    simpa only [S, D, Real.rpow_zero, one_mul, huaPickrellKernel_eq_isde] using
      lintegral_absRpow_huaPickrellBesselKernel_cutoff_lt_top s 0 ε hs le_rfl (by linarith) hε
  have hSI : IntegrableOn D S := (lintegral_ofReal_ne_top_iff_integrable
    hDm.aestronglyMeasurable (hDnonneg (volume.restrict S))).mp hSE.ne
  have hEI : IntegrableOn D E := hSI.mono_set fun _ hx => hεR.trans_lt hx
  let a := ∫ x in E, D x
  have ha : a < 1 := by
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
    rw [ofReal_integral_eq_lintegral_ofReal hEI (hDnonneg (volume.restrict E)), ENNReal.ofReal_one]
    simpa only [E, D, huaPickrellKernel_eq_isde] using htrace
  let F : ℝ → ℝ := fun x => |f x| * D x
  have hF₀ (x : ℝ) : 0 ≤ F x := mul_nonneg (abs_nonneg _) (hD x)
  have hF : Integrable F := by
    refine ((integrable_indicator_iff hSm).mpr hSI).const_mul M |>.mono'
      (((continuous_abs.measurable.comp hf).mul hDm).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hF₀ x)]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (hM x) (hD x)
      · have hz := hfs x (fun h => hx h.1)
        simp [F, hz, hx]
  let b := ∫ x, F x
  have hb : 0 ≤ b := integral_nonneg hF₀
  refine ⟨(1 - a) / (b + 1), by positivity, fun t ht => ?_⟩
  have he : (fun x : ℝ => |exteriorVoidMark R (fun y => t * f y) x| * D x) =
      fun x => E.indicator D x + |t| * F x := by
    funext x
    by_cases hx : R < |x|
    · have hz := hfs x (fun h => (not_le_of_gt hx) h.2)
      simp [exteriorVoidMark, E, hx, F, hz]
    · simp [exteriorVoidMark, E, hx, F, abs_mul, mul_assoc]
  have hEint := (integrable_indicator_iff hEm).mpr hEI
  have hFt := hF.const_mul |t|
  change Integrable (fun x : ℝ => |exteriorVoidMark R (fun y => t * f y) x| * D x) ∧
    (∫ x : ℝ, |exteriorVoidMark R (fun y => t * f y) x| * D x) < 1
  rw [he]
  refine ⟨hEint.add hFt, ?_⟩
  rw [integral_add hEint hFt, integral_indicator hEm, integral_const_mul]
  have hsmall := (lt_div_iff₀ (by positivity : 0 < b + 1)).mp ht
  change a + |t| * b < 1
  nlinarith [abs_nonneg t]

/-- The conditional Fredholm ratio holds for all sufficiently small signed
multiples of each bounded annular test supported inside the radius. -/
theorem IsHuaPickrellPointLaw.conditional_realMarkedProduct_eq_fredholmRatio_small {s R ε : ℝ}
    (hs : -(1 / 2 : ℝ) < s) {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (hε : 0 < ε) (hεR : ε ≤ R) (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (hfs : ∀ x, ¬ (ε < |x| ∧ |x| ≤ R) → f x = 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      (∫ C, C.realMarkedProduct ε hε (fun x => t * f x) ∂(exteriorConditionalLaw μ R hpos).toMeasure) =
        (∑' k, annularFredholmTerm (fun z => huaPickrellKernel s z.1 z.2)
          (exteriorVoidMark R (fun x => t * f x)) k) /
        (∑' k, annularFredholmTerm (fun z => huaPickrellKernel s z.1 z.2) (exteriorVoidMark R 0) k) := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_exteriorVoidMark_diagonal_lt_one hs hε hεR htrace f hf M hM hfs
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨hi, hb⟩ := hsmall t ht
  exact hμ.conditional_realMarkedProduct_eq_fredholmRatio hs hpos htrace ε hε hεR _ (hf.const_mul t)
    (|t| * M) (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t))
    (fun x hx => by simp [hfs x (fun h => hx h.1)]) hi hb

end
end JointMoments
