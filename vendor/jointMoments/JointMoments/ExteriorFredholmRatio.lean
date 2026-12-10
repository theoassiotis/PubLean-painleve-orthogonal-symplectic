import JointMoments.ExteriorFredholmSeries

/-! The actual normalized exterior restriction has a ratio of signed
Fredholm integral series as its generating functional. Identifying this
ratio with the cut projection requires the determinant factorization in
Bufetov's Proposition 2.7. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace JointMoments
noncomputable section

private theorem exteriorVoidMark_zero_abs_mul_eq (s R : ℝ) :
    (fun x => |exteriorVoidMark R 0 x| * huaPickrellKernel s x x) =
      {x : ℝ | R < |x|}.indicator (fun x => huaPickrellKernel s x x) := by
  funext x
  by_cases hx : R < |x| <;> simp [exteriorVoidMark, hx]

/-- The denominator in the conditional generating functional is the
Fredholm series with exterior mark `-1` and interior mark zero. -/
theorem IsHuaPickrellPointLaw.exteriorVoid_probability_eq_fredholmSeries {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hR : 0 < R)
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1) :
    (μ.toMeasure (Configuration.exteriorVoid R)).toReal =
      ∑' k, annularFredholmTerm (fun z => huaPickrellKernel s z.1 z.2) (exteriorVoidMark R 0) k := by
  let E := {x : ℝ | R < |x|}
  let D := fun x => huaPickrellKernel s x x
  have hE : MeasurableSet E := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hD : Measurable D := (measurable_huaPickrellKernel s).comp (measurable_id.prodMk measurable_id)
  have hD₀ (x : ℝ) : 0 ≤ D x := by
    by_cases hx : x = 0
    · subst x; simp [D, huaPickrellKernel_zero_left]
    · exact huaPickrellKernel_diagonal_nonneg s hs hx
  have hF : (∫⁻ x, ENNReal.ofReal (|exteriorVoidMark R 0 x| * huaPickrellKernel s x x)) < 1 := by
    simp_rw [show ∀ x, |exteriorVoidMark R 0 x| * huaPickrellKernel s x x = E.indicator D x from
      congrFun (exteriorVoidMark_zero_abs_mul_eq s R)]
    have heq : (fun x => ENNReal.ofReal (E.indicator D x)) = E.indicator (fun x => ENNReal.ofReal (D x)) := by
      funext x
      by_cases hx : x ∈ E <;> simp [hx]
    rw [heq, lintegral_indicator hE]
    simpa only [D, huaPickrellKernel_eq_isde] using htrace
  have hF₀ : ∀ᵐ x : ℝ ∂volume, 0 ≤ |exteriorVoidMark R 0 x| * huaPickrellKernel s x x :=
    Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (hD₀ x)
  have hFm : Measurable (fun x => |exteriorVoidMark R 0 x| * huaPickrellKernel s x x) := by
    rw [exteriorVoidMark_zero_abs_mul_eq]
    exact hD.indicator hE
  have hI := (lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable hF₀).mp
    (ne_of_lt (hF.trans (by simp)))
  rw [← ofReal_integral_eq_lintegral_ofReal hI hF₀, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hF
  have hSeries := hμ.exteriorVoid_integral_eq_fredholmSeries hs R R hR le_rfl
    (0 : ℝ → ℝ) measurable_const 0 (by simp) (by simp) hI hF
  simpa [Configuration.realMarkedProduct, measureReal_def] using hSeries

/-- The actual conditional marked expectation equals the ratio of the
two signed integral series before the cut-projection factorization. -/
theorem IsHuaPickrellPointLaw.conditional_realMarkedProduct_eq_fredholmRatio {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (ε : ℝ) (hε : 0 < ε) (hεR : ε ≤ R) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ)
    (hM : ∀ x, |q x| ≤ M) (hsupp : ∀ x, ¬ ε < |x| → q x = 0)
    (hI : Integrable (fun x : ℝ => |exteriorVoidMark R q x| * huaPickrellKernel s x x))
    (hsmall : (∫ x : ℝ, |exteriorVoidMark R q x| * huaPickrellKernel s x x) < 1) :
    (∫ C, C.realMarkedProduct ε hε q ∂(exteriorConditionalLaw μ R hpos).toMeasure) =
      (∑' k, annularFredholmTerm (fun z => huaPickrellKernel s z.1 z.2) (exteriorVoidMark R q) k) /
      (∑' k, annularFredholmTerm (fun z => huaPickrellKernel s z.1 z.2) (exteriorVoidMark R 0) k) := by
  rw [← hμ.exteriorVoid_probability_eq_fredholmSeries hs (hε.trans_le hεR) htrace,
    ← hμ.exteriorVoid_integral_eq_fredholmSeries hs ε R hε hεR q hq M hM hsupp hI hsmall]
  apply (eq_div_iff (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).ne').mpr
  rw [mul_comm]
  exact integral_exteriorConditionalLaw μ R hpos (fun C => C.realMarkedProduct ε hε q)

end
end JointMoments
