module

public import SineBetaBKT.GaussianItoMoments
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Finite moments for a bounded term plus two canonical Itô integrals of
bounded coefficients. The bound can depend on a fixed difference step. -/

@[expose] public section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace SineBetaBKT.ExponentialIto

private theorem exp_twice_abs_le (u : ℝ) :
    Real.exp (2 * |u|) ≤ Real.exp (2*u) + Real.exp (-2*u) := by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.exp_pos (-2*u)]
  · rw [abs_of_neg h, show 2 * -u = -2*u by ring]
    linarith [Real.exp_pos (2*u)]

private theorem norm_pow_le_bounded_ito_envelope {z u v A : ℝ}
    (h : ‖z‖ ≤ A + ‖u‖ + ‖v‖) (n : ℕ) :
    ‖z‖ ^ n ≤ (n.factorial : ℝ) * Real.exp A *
      (Real.exp (2*u) + Real.exp (-2*u) + (Real.exp (2*v) + Real.exp (-2*v))) := by
  have hx := Real.pow_div_factorial_le_exp |z| (abs_nonneg z) n
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have hp := (div_le_iff₀ hn).mp hx
  have he : Real.exp ‖z‖ ≤ Real.exp A * Real.exp (|u| + |v|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa only [Real.norm_eq_abs, add_assoc] using h
  have hav := exp_add_le_average 1 |u| |v|
  simp only [one_mul, mul_one] at hav
  have hav' : Real.exp (|u| + |v|) ≤
      Real.exp (2*u) + Real.exp (-2*u) + (Real.exp (2*v) + Real.exp (-2*v)) := by
    linarith [exp_twice_abs_le u, exp_twice_abs_le v, Real.exp_pos (2 * |u|), Real.exp_pos (2 * |v|)]
  calc
    _ ≤ Real.exp ‖z‖ * (n.factorial : ℝ) := by simpa only [Real.norm_eq_abs] using hp
    _ ≤ (Real.exp A * Real.exp (|u| + |v|)) * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right he hn.le
    _ ≤ _ := by
      rw [mul_comm _ (n.factorial : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hav' (by positivity)

/-- A bounded perturbation of the sum of two canonical bounded-integrand
Itô integrals has all finite natural moments. -/
theorem bounded_ito_sum_natural_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) (C : ℝ≥0)
    (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C : ℝ))
    (t : ℝ≥0) (Z : Ω → ℝ) (hZ : AEStronglyMeasurable Z P) (A : ℝ)
    (hdom : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ A +
      ∑ j : Fin 2, ‖continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t ω‖)
    (n : ℕ) :
    Integrable (fun ω => ‖Z ω‖ ^ n) P ∧
      (∫ ω, ‖Z ω‖ ^ n ∂P) ≤
        (n.factorial : ℝ) * Real.exp A * (4 * Real.exp (2 * (C : ℝ)^2 * (t : ℝ))) := by
  let J := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t
  let E := fun j ω => Real.exp (2 * J j ω) + Real.exp (-2 * J j ω)
  let d := (n.factorial : ℝ) * Real.exp A
  let U := fun ω => d * (E 0 ω + E 1 ω)
  have hPlus j := continuousLocalIto_exponential_moment (hB j) ℱ (hBa j) (hind j)
    (K j) (hKa j) (hKc j) C (hKb j) 2 t
  have hMinus j := continuousLocalIto_exponential_moment (hB j) ℱ (hBa j) (hind j)
    (K j) (hKa j) (hKc j) C (hKb j) (-2) t
  have hE (j : Fin 2) : Integrable (E j) P :=
    (hPlus j).1.add (hMinus j).1
  have hUi : Integrable U P := ((hE 0).add (hE 1)).const_mul d
  have hbound : ∀ᵐ ω ∂P, ‖Z ω‖ ^ n ≤ U ω := by
    filter_upwards [hdom] with ω hω
    rw [Fin.sum_univ_two] at hω
    exact norm_pow_le_bounded_ito_envelope (by linarith only [hω]) n
  have hpos (ω : Ω) : 0 ≤ ‖Z ω‖ ^ n := by positivity
  have hZi : Integrable (fun ω => ‖Z ω‖ ^ n) P := by
    apply hUi.mono' (hZ.norm.pow n)
    filter_upwards [hbound] with ω hω
    change ‖‖Z ω‖ ^ n‖ ≤ U ω
    rwa [Real.norm_of_nonneg (hpos ω)]
  refine ⟨hZi, (integral_mono_ae hZi hUi hbound).trans ?_⟩
  have hEbound (j : Fin 2) :
      (∫ ω, E j ω ∂P) ≤ 2 * Real.exp (2 * (C : ℝ)^2 * (t : ℝ)) := by
    dsimp only [E]
    rw [integral_add (hPlus j).1 (hMinus j).1]
    have hpos' := (hPlus j).2
    have hneg' := (hMinus j).2
    have hposExp : (2 : ℝ)^2 * (C : ℝ)^2 * (t : ℝ) / 2 =
        2 * (C : ℝ)^2 * (t : ℝ) := by ring
    have hnegExp : (-2 : ℝ)^2 * (C : ℝ)^2 * (t : ℝ) / 2 =
        2 * (C : ℝ)^2 * (t : ℝ) := by ring
    rw [hposExp] at hpos'
    rw [hnegExp] at hneg'
    linarith only [hpos', hneg']
  dsimp only [U]
  rw [integral_const_mul, integral_add (hE 0) (hE 1)]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [d]; positivity)
  linarith only [hEbound 0, hEbound 1]

end SineBetaBKT.ExponentialIto
