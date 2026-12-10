module

public import SineBetaBKT.FlowWeightMoments
public import SineBetaBKT.OccupationInverseMoments
public import SineBetaBKT.PhaseSmallBall
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The deterministic variation-of-constants comparison and reciprocal-jet
algebra used in the repeated Gaussian integration by parts. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open Filter MeasureTheory Set
open scoped Topology

/-- The variation-of-constants formula for the terminal tilt derivative implies
the occupation comparison whenever the Jacobian and its reciprocal are
bounded by a common positive constant. -/
theorem terminal_derivative_bound_of_variation
    {α J : ℝ → ℝ} {K L : ℝ}
    (hα : ContinuousOn α (Icc (-1 : ℝ) 0))
    (hJ : ContinuousOn J (Icc (-1 : ℝ) 0))
    (hJp : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < J t)
    (hK : 0 < K)
    (hJle : ∀ t ∈ Icc (-1 : ℝ) 0, J t ≤ K)
    (hInv : (J 0)⁻¹ ≤ K)
    (hL : L = -J 0 * ∫ t in (-1 : ℝ)..0, (1 - Real.cos (α t)) / J t) :
    pathOccupation α / K ^ 2 ≤ -L := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by norm_num
  have hnum : ContinuousOn (fun t => 1 - Real.cos (α t)) (Icc (-1 : ℝ) 0) :=
    continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hα)
  have hquot : ContinuousOn (fun t => (1 - Real.cos (α t)) / J t) (Icc (-1 : ℝ) 0) :=
    hnum.div hJ (fun t ht => (hJp t ht).ne')
  have hle : (∫ t in (-1 : ℝ)..0, (1 - Real.cos (α t)) / K) ≤
      ∫ t in (-1 : ℝ)..0, (1 - Real.cos (α t)) / J t := by
    have horder : (-1 : ℝ) ≤ 0 := by norm_num
    refine intervalIntegral.integral_mono_on horder
      ((hnum.div_const K).intervalIntegrable_of_Icc horder)
      (hquot.intervalIntegrable_of_Icc horder) ?_
    intro t ht
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.cos_le_one _)) (hJp t ht) (hJle t ht)
  rw [intervalIntegral.integral_div] at hle
  change pathOccupation α / K ≤ _ at hle
  have hj0 : 1 / K ≤ J 0 := by
    have hj := inv_le_inv₀ hK (inv_pos.mpr (hJp 0 h0)) |>.mpr hInv
    simpa only [inv_inv, one_div] using hj
  have hmul := mul_le_mul hj0 hle
    (div_nonneg (pathOccupation_nonneg _) hK.le) (hJp 0 h0).le
  rw [hL, neg_mul, neg_neg]
  calc
    pathOccupation α / K ^ 2 = (1 / K) * (pathOccupation α / K) := by
      rw [pow_two]
      ring
    _ ≤ _ := hmul

namespace GaussianIBP

open WeightExpression

/-- Reciprocal derivatives are polynomials in the reciprocal itself and the
derivatives of the original function. The distinguished input is 1/L. -/
def reciprocalJetExpression : ℕ → WeightExpression
  | 0 => endpoint
  | j + 1 =>
    derivativeWith (neg (mul (reciprocalDeriv 1) (mul endpoint endpoint)))
      (reciprocalJetExpression j)

/-- Evaluate the reciprocal jets using the derivatives of L. -/
noncomputable def reciprocalJet (L : ℕ → ℝ → ℝ) (j : ℕ) (ell : ℝ) : ℝ :=
  (reciprocalJetExpression j).eval (L 0 ell)⁻¹ (fun k => L k ell)

@[simp] theorem reciprocalJet_zero (L : ℕ → ℝ → ℝ) (ell : ℝ) :
    reciprocalJet L 0 ell = (L 0 ell)⁻¹ := rfl

theorem hasDerivAt_reciprocalJet {L : ℕ → ℝ → ℝ} {ell : ℝ}
    (hnz : L 0 ell ≠ 0) (hL : ∀ k, HasDerivAt (L k) (L (k + 1) ell) ell) (j : ℕ) :
    HasDerivAt (reciprocalJet L j) (reciprocalJet L (j + 1) ell) ell := by
  have hI : HasDerivAt (fun t => (L 0 t)⁻¹) (-(L 1 ell * ((L 0 ell)⁻¹ * (L 0 ell)⁻¹))) ell := by
    convert (hL 0).inv hnz using 1
    simp only [Nat.zero_add, pow_two, mul_inv, div_eq_mul_inv]
    ring
  exact hasDerivAt_eval_of_jets
    (d := neg (mul (reciprocalDeriv 1) (mul endpoint endpoint))) hI hL
    (reciprocalJetExpression j)

/-- All reciprocal jets have uniform moments from the first inverse moments
and the derivative moments of L. The jets do not require a separate estimate. -/
theorem uniformAbsMoments_reciprocalJet
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ → ι → Ω → ℝ} (hInv : UniformAbsMoments P (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments P (L k)) (j : ℕ) :
    UniformAbsMoments P (fun i ω =>
      (reciprocalJetExpression j).eval (L 0 i ω)⁻¹ (fun k => L k i ω)) :=
  uniformAbsMoments_eval hInv hL (reciprocalJetExpression j)

end GaussianIBP

end SineBetaBKT
