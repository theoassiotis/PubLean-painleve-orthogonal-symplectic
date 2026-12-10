module

public import PainleveOrthogonalSymplectic.RHUniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FunProp

/-! Morera gluing on the matching circle in the small-time model RHP. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A continuous function holomorphic on either side of a positive-radius
circle is holomorphic across it. Locally the complex exponential maps a
horizontal segment to the circle, with inverse given by a branch of `log`. -/
theorem differentiableOn_of_continuousOn_off_sphere {f : ℂ → E} {U : Set ℂ}
    {R : ℝ} (hR : 0 < R) (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, ‖z‖ ≠ R → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  intro z hz
  by_cases he : ‖z‖ = R
  · have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (he ▸ hR.ne')
    let V : ℂ → ℂ := fun w => z * Complex.exp (Complex.I * w)
    let W : ℂ → ℂ := fun t => -Complex.I * Complex.log (t / z)
    have hV : Differentiable ℂ V := by dsimp [V]; fun_prop
    have hV₀ : V 0 = z := by simp [V]
    have hW₀ : W z = 0 := by simp [W, div_self hz₀]
    have hD : AnalyticAt ℂ (fun t : ℂ => t / z) z := analyticAt_id.div analyticAt_const hz₀
    have hW : AnalyticAt ℂ W z := analyticAt_const.mul (hD.clog (by simp [div_self hz₀]))
    have hOpen : IsOpen (V ⁻¹' U) := hU.preimage hV.continuous
    have h0 : (0 : ℂ) ∈ V ⁻¹' U := by simpa [hV₀] using hz
    have hIn (w : ℂ) (hw : w.im ≠ 0) : ‖V w‖ ≠ R := by
      have h1 : (Complex.I * w).re = -w.im := by simp [Complex.mul_re]
      change ‖z * Complex.exp (Complex.I * w)‖ ≠ R
      rw [norm_mul, Complex.norm_exp, h1, he]
      intro h
      have h' : Real.exp (-w.im) = 1 := mul_left_cancel₀ hR.ne' (h.trans (mul_one R).symm)
      rw [Real.exp_eq_one_iff, neg_eq_zero] at h'
      exact hw h'
    have hFV : DifferentiableOn ℂ (f ∘ V) (V ⁻¹' U) :=
      differentiableOn_of_continuousOn_off_horizontal hOpen
        (hc.comp hV.continuous.continuousOn (fun _ w => w)) 0 (fun w hw hwi =>
          (hd (V w) hw (hIn w hwi)).comp w (hV w))
    have hFVz : DifferentiableAt ℂ (f ∘ V) (W z) := by
      rw [hW₀]
      exact hFV.differentiableAt (hOpen.mem_nhds h0)
    have h' : DifferentiableAt ℂ (fun t => f (V (W t))) z := hFVz.comp z hW.differentiableAt
    apply (h'.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [IsOpen.mem_nhds isOpen_ne hz₀] with t ht
    have hmul (v : ℂ) : Complex.I * (-Complex.I * v) = v := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    change f t = f (V (W t))
    dsimp only [V, W]
    rw [hmul, Complex.exp_log (div_ne_zero ht hz₀), mul_div_cancel₀ _ hz₀]
  · exact (hd z hz he).differentiableWithinAt

/-- Join analytic interior and exterior factors at a circle when their
continuous traces agree. The domain can exclude a ray contour. -/
theorem analyticOnNhd_ite_norm_lt_of_matching {f g : ℂ → E} {U : Set ℂ}
    {R : ℝ} (hR : 0 < R) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f (U ∩ {z | ‖z‖ < R}))
    (hg : AnalyticOnNhd ℂ g (U ∩ {z | R < ‖z‖}))
    (hfc : ContinuousOn f (U ∩ {z | ‖z‖ ≤ R}))
    (hgc : ContinuousOn g (U ∩ {z | R ≤ ‖z‖}))
    (heq : ∀ z ∈ U, ‖z‖ = R → f z = g z) :
    AnalyticOnNhd ℂ (fun z => if ‖z‖ < R then f z else g z) U := by
  have hClosedL : IsClosed {z : ℂ | ‖z‖ ≤ R} := isClosed_le continuous_norm continuous_const
  have hClosedU : IsClosed {z : ℂ | R ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hLow : closure {z : ℂ | ‖z‖ < R} ⊆ {z | ‖z‖ ≤ R} :=
    closure_minimal (fun z h => (show ‖z‖ < R from h).le) hClosedL
  have hHigh : closure {z : ℂ | ¬‖z‖ < R} ⊆ {z | R ≤ ‖z‖} :=
    closure_minimal (fun z h => le_of_not_gt (show ¬‖z‖ < R from h)) hClosedU
  have hc : ContinuousOn (fun z => if ‖z‖ < R then f z else g z) U := by
    apply ContinuousOn.if _ (hfc.mono (inter_subset_inter_right U hLow))
      (hgc.mono (inter_subset_inter_right U hHigh))
    intro z hz
    have hFront : z ∈ closure {w : ℂ | ¬‖w‖ < R} := by
      change z ∈ closure ({w : ℂ | ‖w‖ < R}ᶜ)
      rw [closure_compl]
      exact hz.2.2
    exact heq z hz.1 ((hLow hz.2.1).antisymm (hHigh hFront))
  apply (differentiableOn_of_continuousOn_off_sphere hR hU hc ?_).analyticOnNhd hU
  intro z hz hne
  rcases lt_or_gt_of_ne hne with h | h
  · apply (hf z ⟨hz, h⟩).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
    exact ite_eq_left hw
  · apply (hg z ⟨hz, h⟩).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
    exact ite_eq_right hw.not_gt

end PainleveOrthogonalSymplectic
