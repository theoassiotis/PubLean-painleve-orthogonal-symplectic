module

public import SineBetaBKT.FlowParameterTranslation
public import SineBetaBKT.ParameterDerivativeEnvelope

/-! Local dominated differentiation for the source weights follows from one
higher reciprocal-jet moment. The integration uses a compact subinterval of the
tilt parameters with endpoints strictly inside the nonvanishing interval. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.GaussianIBP

open Filter MeasureTheory Set ProbabilityTheory WeightExpression SineBetaBKT.Fourier
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
/-- Any weight expression has an integrable pathwise envelope on the centered
half-radius interval, from smoothness and the uniform reciprocal-jet moments. -/
theorem phaseFlowExpression_envelope
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {F : ℝ → Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hSmooth : ∀ᵐ w ∂P, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => F t w) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, deriv (fun s => F s w) t ≠ 0)
    (hJet : ∀ k, UniformAbsMoments P
      (fun (t : Icc (-1 : ℝ) 1) w => phaseFlowJet F k t.val w))
    (e : WeightExpression) :
    ∃ H : Ω → ℝ, Integrable H P ∧ ∀ᵐ w ∂P, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      ‖e.eval (Z w + t) (fun k => phaseFlowJet F k t w)‖ ≤ H w := by
  let τ : ℝ → ℝ := fun t => max 0 (min t 1) - 1 / 2
  have hτ : Continuous τ := by dsimp [τ]; fun_prop
  have hmem (t : ℝ) : τ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    have h0 : 0 ≤ max (0 : ℝ) (min t 1) := le_max_left _ _
    have h1 : max (0 : ℝ) (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    exact ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
  have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1 : ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hτeq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : τ t = t - 1 / 2 := by
    simp [τ, min_eq_left ht.2, max_eq_right ht.1]
  let i : ℝ → Icc (-1 : ℝ) 1 := fun t => ⟨τ t, Ioo_subset_Icc_self (hsub (hmem t))⟩
  let f : ℝ → Ω → ℝ := fun t w =>
    e.eval (Z w + (t - 1 / 2)) (fun k => phaseFlowJet F k (t - 1 / 2) w)
  let g : ℝ → Ω → ℝ := fun t w =>
    e.derivative.eval (Z w + τ t) (fun k => phaseFlowJet F k (τ t) w)
  have hf := phaseFlowExpression_moments hZ hJet e
  have hg := phaseFlowExpression_moments hZ hJet e.derivative
  have hgm t : AEMeasurable (g t) P := hg.aemeasurable (i t)
  have hgc : ∀ᵐ w ∂P, Continuous (fun t => g t w) := by
    filter_upwards [hSmooth] with w hw
    have hc : ContinuousOn (fun t => e.derivative.eval (Z w + t)
        (fun k => phaseFlowJet F k t w)) (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
      intro t ht
      exact (hasDerivAt_phaseFlowExpression (Z := Z) hw.1
        (hw.2 t (hsub ht)) e.derivative).continuousAt.continuousWithinAt
    exact hc.comp_continuous hτ hmem
  obtain ⟨C, _, hG₁⟩ := hg.bound 1
  have hgi t : Integrable (g t) P := by
    apply (integrable_norm_iff (hgm t).aestronglyMeasurable).mp
    simpa only [g, i, pow_one, Real.norm_eq_abs] using (hG₁ (i t)).1
  have hmean t : (∫ w, ‖g t w‖ ∂P) ≤ C := by
    simpa only [g, i, pow_one, Real.norm_eq_abs] using (hG₁ (i t)).2
  let t₀ : Icc (-1 : ℝ) 1 := ⟨-(1 / 2), by norm_num⟩
  obtain ⟨_, _, hF₁⟩ := hf.bound 1
  have hf0 : Integrable (f 0) P := by
    have hm : AEStronglyMeasurable (f 0) P := by
      simpa only [f, t₀, zero_sub] using (hf.aemeasurable t₀).aestronglyMeasurable
    apply (integrable_norm_iff hm).mp
    simpa only [f, t₀, zero_sub, pow_one, Real.norm_eq_abs] using (hF₁ t₀).1
  have hderiv : ∀ᵐ w ∂P, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => f s w) (g t w) t := by
    filter_upwards [hSmooth] with w hw
    intro t ht
    have hnz := hw.2 (t - 1 / 2) (hsub ((hτeq t ht) ▸ hmem t))
    have h := (hasDerivAt_phaseFlowExpression (Z := Z) hw.1 hnz e).comp t
      ((hasDerivAt_id t).sub_const (1 / 2))
    simpa only [f, g, hτeq t ht, Function.comp_def, id_eq, mul_one] using h
  obtain ⟨H, hH, henv⟩ := ParameterDerivativeEnvelope.exists_integrable_envelope f g
    hgm hgc (fun t _ => hgi t) C (fun t _ => hmean t) hf0 hderiv
  refine ⟨H, hH, henv.mono (fun w hw t ht => ?_)⟩
  have hhalf : t + 1 / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa only [f, add_sub_cancel_right] using hw (t + 1 / 2) hhalf

/-- The two weight expressions in the Fourier derivative have an integrable
local majorant as a consequence of the reciprocal-jet moments. -/
theorem phaseFlow_derivative_envelope
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {F : ℝ → Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hSmooth : ∀ᵐ w ∂P, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => F t w) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, deriv (fun s => F s w) t ≠ 0)
    (hJet : ∀ k, UniformAbsMoments P
      (fun (t : Icc (-1 : ℝ) 1) w => phaseFlowJet F k t.val w))
    (n : ℤ) (j : ℕ) :
    ∃ bound : Ω → ℝ, Integrable bound P ∧ ∀ᵐ w ∂P, ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      ‖(Complex.I * (n : ℂ) * phaseCharacter n (F t w)) * (phaseFlowWeight Z F j t w : ℂ) +
        phaseCharacter n (F t w) * (phaseFlowRatioDeriv Z F j t w : ℂ)‖ ≤ bound w := by
  obtain ⟨H, hH, h⟩ := phaseFlowExpression_envelope hZ hSmooth hJet (sourceWeight j)
  obtain ⟨D, hD, hd⟩ := phaseFlowExpression_envelope hZ hSmooth hJet (sourceRatioExpression j).derivative
  refine ⟨fun w => ‖(n : ℂ)‖ * H w + D w, (hH.const_mul _).add hD, ?_⟩
  filter_upwards [h, hd] with w hw hdw
  intro t ht
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_I, one_mul, norm_phaseCharacter, mul_one, Complex.norm_real]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hw t (Ioo_subset_Icc_self ht)) (norm_nonneg _))
    (hdw t (Ioo_subset_Icc_self ht))

end SineBetaBKT.GaussianIBP
