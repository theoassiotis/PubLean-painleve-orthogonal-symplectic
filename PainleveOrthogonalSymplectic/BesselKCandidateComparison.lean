module

public import PainleveOrthogonalSymplectic.BesselKIntegralExpansion
public import PainleveOrthogonalSymplectic.BesselKIdentification
public import PainleveOrthogonalSymplectic.BesselAdjacentExpansion
import Mathlib.Tactic

/-! Exact comparison of the gamma integral with the series-defined K,
conditional only on the growing I jets at positive infinity. -/

open Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- Growing normalization reciprocal to the K prefactor, with product `2x`. -/
def kIntegralGrowingScale (x : ℝ) : ℂ :=
  ((2 * x * Real.sqrt (Real.pi / 2) * kRealPrefactor x : ℝ) : ℂ)

private theorem prefactor_ne_zero {x : ℝ} (hx : 0 < x) : kRealPrefactor x ≠ 0 :=
  mul_ne_zero (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hx _).ne'

/-- The full real-order candidate is the integral of absolute order. Its
Hankel coefficients depend only on the original order squared. -/
theorem kRealBesselKIntegral_eq_modelK_of_I_limits {a : ℝ} (ha : -1 < a)
    (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0)
    (hI : Tendsto (fun x : ℝ => kIntegralGrowingScale x * besselI (a : ℂ) (x : ℂ)) atTop (𝓝 1))
    (hDI : Tendsto (fun x : ℝ => kIntegralGrowingScale x * deriv (besselI (a : ℂ)) (x : ℂ)) atTop (𝓝 1))
    (hIn : Tendsto (fun x : ℝ => kIntegralGrowingScale x * besselI (-(a : ℂ)) (x : ℂ)) atTop (𝓝 1))
    (hDIn : Tendsto (fun x : ℝ => kIntegralGrowingScale x * deriv (besselI (-(a : ℂ))) (x : ℂ)) atTop (𝓝 1))
    {x : ℝ} (hx : 1 < x) :
    (kRealBesselKIntegral |a| x : ℂ) = besselModelK a (x : ℂ) ∧
      ((deriv (kRealBesselKIntegral |a|) x : ℝ) : ℂ) = deriv (besselModelK a) (x : ℂ) := by
  let s := Real.sqrt (Real.pi / 2)
  let q (x : ℝ) : ℂ := (((s * kRealPrefactor x)⁻¹ : ℝ) : ℂ)
  have hs₀ : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi / 2)).ne'
  have hν : -(1 / 2 : ℝ) < |a| := by linarith [abs_nonneg a]
  have hScale : ∀ᶠ y : ℝ in atTop, kIntegralGrowingScale y * q y = 2 * (y : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hP := prefactor_ne_zero hy
    dsimp [kIntegralGrowingScale, q, s]
    push_cast
    field_simp [hP, Real.sqrt_ne_zero'.mpr (by positivity : 0 < Real.pi / 2)]
  have hgReal := (tendsto_kRealBesselKIntegral_div_prefactor hν).div_const s
  have hdgReal := (tendsto_deriv_kRealBesselKIntegral_div_prefactor hν).div_const s
  change Tendsto _ atTop (𝓝 (s / s)) at hgReal
  change Tendsto _ atTop (𝓝 (-s / s)) at hdgReal
  rw [div_self hs₀] at hgReal
  rw [neg_div, div_self hs₀] at hdgReal
  have hg : Tendsto (fun y => q y * (kRealBesselKIntegral |a| y : ℂ)) atTop (𝓝 1) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hgReal
    norm_num only [Complex.ofReal_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    dsimp [q]
    push_cast
    field_simp [prefactor_ne_zero hy, hs₀]
  have hdg : Tendsto (fun y => q y * ((deriv (kRealBesselKIntegral |a|) y : ℝ) : ℂ)) atTop (𝓝 (-1)) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hdgReal
    norm_num only [Complex.ofReal_neg, Complex.ofReal_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    dsimp [q]
    push_cast
    field_simp [prefactor_ne_zero hy, hs₀]
  have hODE (y : ℝ) (hy : y ∈ Ioi (1 : ℝ)) :
      HasDerivAt (fun t => (kRealBesselKIntegral |a| t : ℂ))
        ((deriv (kRealBesselKIntegral |a|) y : ℝ) : ℂ) y ∧
      HasDerivAt (fun t => ((deriv (kRealBesselKIntegral |a|) t : ℝ) : ℂ))
        ((deriv (deriv (kRealBesselKIntegral |a|)) y : ℝ) : ℂ) y ∧
      BesselArgumentODEAt (a : ℂ) y (kRealBesselKIntegral |a| y)
        ((deriv (kRealBesselKIntegral |a|) y : ℝ) : ℂ)
        ((deriv (deriv (kRealBesselKIntegral |a|)) y : ℝ) : ℂ) := by
    have hJ := kRealBesselKIntegral_argumentJets hν hy
    refine ⟨hJ.1.ofReal_comp, hJ.2.ofReal_comp, ?_⟩
    have h := kRealBesselKIntegral_ode hν hy
    rw [sq_abs] at h
    unfold BesselArgumentODEAt
    exact_mod_cast h
  exact eq_besselModelK_of_ode_and_wronskian_limits ha (by norm_num : (0 : ℝ) ≤ 1) hs hODE
    (tendsto_scaledBesselWronskian_of_normalized_jets hScale hI hDI hg hdg)
    (tendsto_scaledBesselWronskian_of_normalized_jets hScale hIn hDIn hg hdg) hx

/-- Exact agreement with the normalized I prefactor used in the matrix expansion. -/
theorem kIntegralGrowingScale_eq {x : ℝ} (hx : 0 < x) :
    kIntegralGrowingScale x = (Real.sqrt Real.pi : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) *
      Complex.exp (-(x : ℂ)) / besselInverseSqrtTwo := by
  have hPow : x * x ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    congr 1
    ring
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hS : 2 * Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_div Real.pi_pos.le 2, div_inv_eq_mul]
    field_simp [hs2]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hR : 2 * x * Real.sqrt (Real.pi / 2) * kRealPrefactor x =
      Real.sqrt Real.pi * x ^ (1 / 2 : ℝ) * Real.exp (-x) / (Real.sqrt 2)⁻¹ := by
    dsimp [kRealPrefactor]
    calc
      _ = (2 * Real.sqrt (Real.pi / 2)) * (x * x ^ (-(1 / 2 : ℝ))) * Real.exp (-x) := by ring
      _ = _ := by rw [hPow, hS]; ring
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hx.le]
  unfold kIntegralGrowingScale besselInverseSqrtTwo
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  exact_mod_cast hR

/-- The entire positive-real noninteger K identification reduces to the
single leading I estimate on the half-line where Poisson's integral applies. -/
theorem kRealBesselKIntegral_eq_modelK_of_I_halfLine
    (h : ∀ a > -(1 / 2 : ℝ), Tendsto (fun w : ℝ => besselNormalizedIArgument a w) atTop (𝓝 1))
    {a : ℝ} (ha : -1 < a) (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0)
    {x : ℝ} (hx : 1 < x) :
    (kRealBesselKIntegral |a| x : ℂ) = besselModelK a (x : ℂ) ∧
      ((deriv (kRealBesselKIntegral |a|) x : ℝ) : ℂ) = deriv (besselModelK a) (x : ℂ) := by
  have hV (a : ℝ) : Tendsto (fun x : ℝ => kIntegralGrowingScale x * besselI (a : ℂ) x) atTop (𝓝 1) := by
    apply (tendsto_besselNormalizedIArgument_of_halfLine h a).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [kIntegralGrowingScale_eq hx]
    rfl
  have hD (a : ℝ) : Tendsto (fun x : ℝ => kIntegralGrowingScale x * deriv (besselI (a : ℂ)) x) atTop (𝓝 1) := by
    apply (tendsto_besselNormalizedIDerivArgument_of_halfLine h a).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [kIntegralGrowingScale_eq hx]
    rfl
  apply kRealBesselKIntegral_eq_modelK_of_I_limits ha hs (hV a) (hD a) ?_ ?_ hx
  · simpa only [Complex.ofReal_neg] using hV (-a)
  · simpa only [Complex.ofReal_neg] using hD (-a)

end PainleveOrthogonalSymplectic
