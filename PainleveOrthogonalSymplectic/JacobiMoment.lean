module

public import PainleveOrthogonalSymplectic.LaplaceMoment
public import SymplecticOrthogonal.JacobiUniformMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite Jacobi inverse statistic and the absolute integrability required in Lemma 1.6. -/

open MeasureTheory SymplecticOrthogonal

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

def jacobiInverseSum {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  scaledJacobiPowerSum 1 x

def jacobiStatistic {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  1 + jacobiInverseSum x / 2

def jacobiMoment (N : ℕ) (a b : ℝ) (h : ℂ) : ℂ :=
  ∫ x, positiveCpow (jacobiStatistic x) h ∂jacobiLaw N a b

/-- The statistic in (11) written using standard hard-edge coordinates. -/
theorem jacobiStatistic_eq_standardScale {N : ℕ} (x : Fin N → ℝ) :
    jacobiStatistic x = 1 + 2 * finitePowerSum 1
      (fun j => 4 * ((N : ℝ) ^ 2 * x j)) := by
  unfold jacobiStatistic jacobiInverseSum scaledJacobiPowerSum finitePowerSum
  simp only [pow_one, mul_inv_rev, ← Finset.sum_mul, div_eq_mul_inv]
  ring

/-- The integrability of the finite Jacobi factor of Lemma 1.6 throughout the open range. -/
theorem integrable_jacobiStatistic_cpow (N : ℕ) {a b : ℝ} {h : ℂ}
    (ha : -1 < a) (hb : -1 < b) (hh : h.re < a + 1) :
    Integrable (fun x => positiveCpow (jacobiStatistic x) h) (jacobiLaw N a b) := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  let c : ℝ := ((N : ℝ) ^ 2 * 2)⁻¹
  have hc : 0 ≤ c := by positivity
  have hstat (x : Fin N → ℝ) : jacobiStatistic x = 1 + c * finitePowerSum 1 x := by
    simp only [jacobiStatistic, jacobiInverseSum, scaledJacobiPowerSum_eq, Nat.mul_one, c,
      div_eq_mul_inv, mul_inv_rev]
    ring
  have hm : Measurable (fun x : Fin N → ℝ => jacobiStatistic x) := by
    simp only [hstat]
    exact (measurable_finitePowerSum N 1).const_mul c |>.const_add 1
  have hmf : AEStronglyMeasurable (fun x => positiveCpow (jacobiStatistic x) h)
      (jacobiLaw N a b) :=
    ((measurable_positiveCpow h).comp hm).aestronglyMeasurable
  by_cases hr : 0 ≤ h.re
  · have hi := integrable_jacobi_firstPower_rpow N hr hh hb
    refine ((integrable_const (1 : ℝ)).add hi |>.const_mul ((1 + c) ^ h.re)).mono' hmf ?_
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    let p := finitePowerSum 1 x
    have hp : 0 ≤ p := nonneg_finitePowerSum _ _ fun i => (hx.2 i).le
    have hpos : 0 < 1 + c * p := by positivity
    have hbnd : 1 + c * p ≤ (1 + c) * max 1 p := by
      calc
        _ ≤ max 1 p + c * max 1 p :=
          add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)
        _ = _ := by ring
    have hmax : (max 1 p) ^ h.re ≤ 1 + p ^ h.re := by
      rcases le_total p 1 with hp₁ | hp₁
      · rw [max_eq_left hp₁, Real.one_rpow]
        linarith [Real.rpow_nonneg hp h.re]
      · rw [max_eq_right hp₁]
        linarith
    change ‖positiveCpow (jacobiStatistic x) h‖ ≤ (1 + c) ^ h.re * (1 + p ^ h.re)
    rw [hstat, norm_positiveCpow hpos]
    calc
      _ ≤ ((1 + c) * max 1 p) ^ h.re := Real.rpow_le_rpow hpos.le hbnd hr
      _ = (1 + c) ^ h.re * (max 1 p) ^ h.re := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
  · refine (integrable_const (1 : ℝ)).mono' hmf ?_
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    have hp := nonneg_finitePowerSum 1 x fun i => (hx.2 i).le
    have h₁ : 1 ≤ jacobiStatistic x := by
      rw [hstat]
      linarith [mul_nonneg hc hp]
    rw [norm_positiveCpow (zero_lt_one.trans_le h₁)]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le h₁ (le_of_lt (lt_of_not_ge hr))

end

end PainleveOrthogonalSymplectic
