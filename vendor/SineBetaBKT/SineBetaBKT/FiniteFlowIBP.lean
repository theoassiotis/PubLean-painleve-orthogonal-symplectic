module

public import SineBetaBKT.GaussianFourierIBP
public import SineBetaBKT.GaussianTilt
public import SineBetaBKT.PhaseGenerator
public import SineBetaBKT.FlowReciprocalJets
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A finite phase flow supplies the pointwise derivative in the Gaussian
integration by parts through reciprocal jets. The remaining regularity input
is a local integrable envelope for that derivative. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.GaussianIBP

open MeasureTheory Filter Set ProbabilityTheory SineBetaBKT.Fourier
open scoped Topology

/-- The finite-flow integration-by-parts step, deriving the differentiation of
the left expectation from pathwise derivatives and an integrable local majorant. -/
theorem fourier_step_of_flow_differentiation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (F L r r' H : ℝ → Ω → ℝ) (n : ℤ)
    (hF : ∀ t, AEStronglyMeasurable (F t) P)
    (hr : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), AEStronglyMeasurable (r t) P)
    (hr₂ : Integrable (fun ω => |r 0 ω| ^ 2) P)
    (hD : ∀ᵐ ω ∂P, ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt (fun s => F s ω) (L t ω) t ∧
      HasDerivAt (fun s => r s ω) (r' t ω) t ∧ L t ω * r t ω = H t ω)
    (hdom : ∃ bound : Ω → ℝ, Integrable bound P ∧ ∀ᵐ ω ∂P, ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      ‖((Complex.I * (n : ℂ) * phaseCharacter n (F t ω)) * (H t ω : ℂ) +
        phaseCharacter n (F t ω) * (r' t ω : ℂ))‖ ≤ bound ω)
    (hshift : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∫ ω, phaseCharacter n (F t ω) * (r t ω : ℂ) ∂P) =
        tiltedExpectation P (fun ω => phaseCharacter n (F 0 ω) * (r 0 ω : ℂ)) Z t)
    (hr'i : Integrable (r' 0) P) (hHi : Integrable (H 0) P) :
    (∫ ω, (Complex.I * (n : ℂ) * phaseCharacter n (F 0 ω)) * (H 0 ω : ℂ) ∂P) =
      ∫ ω, phaseCharacter n (F 0 ω) * ((Z ω * r 0 ω - r' 0 ω : ℝ) : ℂ) ∂P := by
  let A := fun t ω => phaseCharacter n (F t ω)
  let G := fun t ω => A t ω * (r t ω : ℂ)
  let U := fun t ω => (Complex.I * (n : ℂ) * A t ω) * (H t ω : ℂ)
  let V := fun t ω => A t ω * (r' t ω : ℂ)
  have hA t : AEStronglyMeasurable (A t) P :=
    (continuous_phaseCharacter n).comp_aestronglyMeasurable (hF t)
  have hnhds := Ioo_mem_nhds (by norm_num : (-(1 / 2) : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)
  have hG t (ht : t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : AEStronglyMeasurable (G t) P :=
    (hA t).mul (Complex.continuous_ofReal.comp_aestronglyMeasurable (hr t ht))
  have hG0 := hG 0 (mem_of_mem_nhds hnhds)
  have hGnorm t ω : ‖G t ω‖ = |r t ω| := by simp [G, A, Complex.norm_real, Real.norm_eq_abs]
  have hG₂ : Integrable (fun ω => ‖G 0 ω‖ ^ 2) P := by simpa only [hGnorm] using hr₂
  have hTilt : Integrable (tiltEnvelope (G 0) Z) P :=
    integrable_gaussianTilt_derivative_envelope hZ hG0 hG₂
  have hGi : Integrable (G 0) P :=
    hTilt.mono' hG0 (Eventually.of_forall (norm_le_tiltEnvelope (G 0) Z))
  have hUi : Integrable (U 0) P := by
    have h := integrable_unit_phase_weight (hA 0) (fun ω => norm_phaseCharacter n (F 0 ω)) hHi
    simpa only [U, mul_assoc] using h.const_mul (Complex.I * (n : ℂ))
  have hVi : Integrable (V 0) P :=
    integrable_unit_phase_weight (hA 0) (fun ω => norm_phaseCharacter n (F 0 ω)) hr'i
  have hpath : ∀ᵐ ω ∂P, ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt (fun s => G s ω) (U t ω + V t ω) t := by
    filter_upwards [hD] with ω hω
    intro t ht
    obtain ⟨hF', hrD, hId⟩ := hω t ht
    have hChar : HasDerivAt (phaseCharacter n)
        (Complex.I * (n : ℂ) * phaseCharacter n (F t ω)) (F t ω) :=
      hasDerivAt_fourier_character n (F t ω)
    have hprod := (hChar.scomp t hF').mul hrD.ofReal_comp
    have hcancel : ((L t ω : ℝ) : ℂ) * ((r t ω : ℝ) : ℂ) = (H t ω : ℂ) := by
      exact_mod_cast hId
    convert hprod using 1
    · rfl
    · simp only [U, V, A, Function.comp_apply, Complex.real_smul]
      rw [← hcancel]
      ring
  obtain ⟨bound, hbi, hb⟩ := hdom
  have hLeft := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := P) (F := G) (F' := fun t ω => U t ω + V t ω) (bound := bound)
    hnhds (Filter.Eventually.mono hnhds hG) hGi (hUi.add hVi).aestronglyMeasurable hb hbi hpath).2
  rw [integral_add hUi hVi] at hLeft
  have hc := compare_shift_derivative hG0 hZm hTilt hshift hLeft
  have hZi : Integrable (fun ω => A 0 ω * ((Z ω * r 0 ω : ℝ) : ℂ)) P := by
    convert integrable_tilted_derivative_zero hG0 hZm hTilt using 1
    funext ω
    simp only [G, Complex.ofReal_mul]
    ring
  have hconv : (∫ ω, G 0 ω * (Z ω : ℂ) ∂P) =
      ∫ ω, A 0 ω * ((Z ω * r 0 ω : ℝ) : ℂ) ∂P := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by simp only [G, Complex.ofReal_mul]; ring
  rw [hconv] at hc
  change (∫ ω, U 0 ω ∂P) = ∫ ω, A 0 ω * ((Z ω * r 0 ω - r' 0 ω : ℝ) : ℂ) ∂P
  simp_rw [Complex.ofReal_sub, mul_sub]
  rw [integral_sub hZi hVi]
  exact eq_sub_of_add_eq hc

end SineBetaBKT.GaussianIBP
