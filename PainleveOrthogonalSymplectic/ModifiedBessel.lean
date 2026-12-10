module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The regularized `₀F₁` representation of the modified Bessel functions
in (33), using Mathlib's normalization for all orders, including poles of Gamma. -/

open scoped ENNReal Topology
open FormalMultilinearSeries

namespace PainleveOrthogonalSymplectic

@[expose] public noncomputable section

/-- The entire regularized hypergeometric factor with bottom parameter `b`. -/
def besselIRegular (b : ℂ) : ℂ → ℂ := Complex.regularizedHGFun 0 {b}

private def besselICoeff (b : ℂ) (n : ℕ) : ℂ :=
  Complex.regularizedHGFunCoeff 0 {b} n

private theorem besselICoeff_eq (b : ℂ) (n : ℕ) :
    besselICoeff b n = ((n.factorial : ℂ) * Complex.Gamma (b + n))⁻¹ := by
  simp [besselICoeff, Complex.regularizedHGFunCoeff, one_div]

theorem besselIRegular_eq_tsum (b z : ℂ) :
    besselIRegular b z = ∑' n : ℕ, (z ^ n) / (n.factorial * Complex.Gamma (b + n)) := by
  change (Complex.regularizedHGFunSeries 0 {b}).sum z = _
  rw [Complex.regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro n
  change besselICoeff b n * z ^ n = _
  rw [besselICoeff_eq, div_eq_mul_inv, mul_comm]

@[fun_prop]
theorem analyticAt_besselIRegular (b z : ℂ) : AnalyticAt ℂ (besselIRegular b) z :=
  Complex.analyticAt_regularizedHGFun_zero z

@[simp]
theorem besselIRegular_zero (b : ℂ) : besselIRegular b 0 = (Complex.Gamma b)⁻¹ := by
  rw [besselIRegular, Complex.regularizedHGFun_zero]
  change besselICoeff b 0 = _
  simp [besselICoeff_eq]

private theorem besselICoeff_succ (b : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * besselICoeff b (n + 1) = besselICoeff (b + 1) n := by
  simp only [besselICoeff_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show b + ((n : ℂ) + 1) = b + 1 + n by ring]
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  simp only [mul_inv_rev]
  calc
    _ = (((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹) * (Complex.Gamma (b + 1 + n))⁻¹ *
        (n.factorial : ℂ)⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

theorem fderivSeries_apply_one (p : FormalMultilinearSeries ℂ ℂ ℂ) (z : ℂ)
    (n : ℕ) :
    p.derivSeries n (fun _ => z) 1 = (z ^ n) * (((n : ℂ) + 1) * p.coeff (n + 1)) := by
  have h := (p.derivSeries n).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
  have he := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    _root_.smul_apply] at he
  rw [← show p.derivSeries.coeff n 1 = p.derivSeries n (fun _ => 1) 1 from rfl,
    FormalMultilinearSeries.derivSeries_coeff_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at he
  exact he

/-- The derivative of `₀F₁` in regularized normalization shifts its bottom parameter. -/
theorem deriv_besselIRegular (b : ℂ) :
    deriv (besselIRegular b) = besselIRegular (b + 1) := by
  funext z
  let p := Complex.regularizedHGFunSeries 0 {b}
  let q := Complex.regularizedHGFunSeries 0 {b + 1}
  have hr : ‖z‖ₑ < p.radius := by
    simp [p]
  have hdr : ‖z‖ₑ < p.derivSeries.radius := hr.trans_le p.radius_le_radius_derivSeries
  change deriv p.sum z = q.sum z
  rw [← fderiv_apply_one_eq_deriv, FormalMultilinearSeries.fderiv_sum hr]
  change (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) (p.derivSeries.sum z) = q.sum z
  rw [FormalMultilinearSeries.sum, (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).map_tsum
    (p.derivSeries.summable (by simpa only [Metric.mem_eball, edist_zero_right] using hdr)),
    FormalMultilinearSeries.sum]
  apply tsum_congr
  intro n
  change p.derivSeries n (fun _ => z) 1 = q n (fun _ => z)
  rw [fderivSeries_apply_one, show p.coeff (n + 1) = besselICoeff b (n + 1) by
    rw [show p = Complex.regularizedHGFunSeries 0 {b} from rfl,
      Complex.regularizedHGFunSeries_coeff]; rfl,
    besselICoeff_succ]
  change _ = (FormalMultilinearSeries.ofScalars ℂ (besselICoeff (b + 1))) n (fun _ => z)
  rw [FormalMultilinearSeries.ofScalars_apply_eq]
  simp [smul_eq_mul, mul_comm]

theorem hasDerivAt_besselIRegular (b z : ℂ) :
    HasDerivAt (besselIRegular b) (besselIRegular (b + 1) z) z := by
  rw [← deriv_besselIRegular]
  exact (analyticAt_besselIRegular b z).differentiableAt.hasDerivAt

private theorem besselIRegular_eq_coeff_sum (b z : ℂ) :
    besselIRegular b z = ∑' n : ℕ, besselICoeff b n * z ^ n := by
  rw [besselIRegular_eq_tsum]
  exact tsum_congr fun n => by rw [besselICoeff_eq, div_eq_mul_inv, mul_comm]

private theorem summable_besselICoeff (b z : ℂ) :
    Summable (fun n => besselICoeff b n * z ^ n) := by
  let p := Complex.regularizedHGFunSeries 0 {b}
  have hz : z ∈ Metric.eball 0 p.radius := by simp [p]
  have he (n : ℕ) : p n (fun _ => z) = besselICoeff b n * z ^ n := by
    change (FormalMultilinearSeries.ofScalars ℂ (besselICoeff b)) n (fun _ => z) = _
    exact FormalMultilinearSeries.ofScalars_apply_eq _ _ _
  simpa only [he] using p.summable hz

private theorem gamma_inv_add_one (z : ℂ) :
    (Complex.Gamma z)⁻¹ = z * (Complex.Gamma (z + 1))⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, Complex.Gamma_zero]
  rw [Complex.Gamma_add_one z hz, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hz, mul_one]

private theorem besselICoeff_shift (b : ℂ) (n : ℕ) :
    besselICoeff b n = (b + n) * besselICoeff (b + 1) n := by
  simp only [besselICoeff_eq, mul_inv_rev]
  nth_rw 1 [gamma_inv_add_one (b + n)]
  rw [show b + n + 1 = b + 1 + n by ring, mul_assoc]

/-- The contiguous relation of the regularized factor, also at Gamma poles. -/
theorem besselIRegular_contiguous (b z : ℂ) :
    besselIRegular b z = b * besselIRegular (b + 1) z + z * besselIRegular (b + 2) z := by
  let t (c : ℂ) (n : ℕ) := besselICoeff c n * z ^ n
  have hh (c : ℂ) : Summable (t c) := summable_besselICoeff c z
  have hsub : Summable (fun n => t b n - b * t (b + 1) n) := (hh b).sub ((hh _).mul_left b)
  have hterm (n : ℕ) : t b n - b * t (b + 1) n = (n : ℂ) * t (b + 1) n := by
    dsimp only [t]
    rw [besselICoeff_shift]
    ring
  have hs (n : ℕ) : t b (n + 1) - b * t (b + 1) (n + 1) = z * t (b + 2) n := by
    rw [hterm, Nat.cast_add, Nat.cast_one]
    unfold t
    rw [pow_succ, ← mul_assoc, besselICoeff_succ, show b + 1 + 1 = b + 2 by ring]
    ring
  apply sub_eq_iff_eq_add'.mp
  simp only [besselIRegular_eq_coeff_sum]
  change (∑' n, t b n) - b * (∑' n, t (b + 1) n) = z * ∑' n, t (b + 2) n
  rw [← (hh _).tsum_mul_left b, ← (hh b).tsum_sub ((hh _).mul_left b), hsub.tsum_eq_zero_add,
    hterm 0, Nat.cast_zero, zero_mul, zero_add]
  simp_rw [hs]
  exact (hh _).tsum_mul_left z

/-- Differential equation of the entire regularized factor. -/
theorem besselIRegular_ode (b z : ℂ) :
    z * deriv (deriv (besselIRegular b)) z + b * deriv (besselIRegular b) z =
      besselIRegular b z := by
  rw [deriv_besselIRegular b, deriv_besselIRegular (b + 1), show b + 1 + 1 = b + 2 by ring,
    add_comm]
  exact (besselIRegular_contiguous b z).symm

/-- Modified Bessel (I_a) on the principal slit plane. -/
def besselI (a z : ℂ) : ℂ := (z / 2) ^ a * besselIRegular (a + 1) ((z / 2) ^ 2)

/-- Modified Bessel (K_a) through the usual connection formula at noninteger order. -/
def besselKNoninteger (a z : ℂ) : ℂ :=
  (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * a)) *
    (besselI (-a) z - besselI a z)

@[fun_prop]
theorem analyticAt_besselI (a : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (besselI a) z := by
  fun_prop (disch := simpa [Complex.slitPlane] using hz) [besselI]

@[fun_prop]
theorem analyticAt_besselKNoninteger (a : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (besselKNoninteger a) z := by
  unfold besselKNoninteger
  exact analyticAt_const.mul ((analyticAt_besselI (-a) hz).sub (analyticAt_besselI a hz))

/-- The derivative recurrence for the principal modified Bessel function. -/
theorem hasDerivAt_besselI (a : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselI a) (a / z * besselI a z + besselI (a + 1) z) z := by
  have hzd := Complex.slitPlane_ne_zero hz
  have hw : z / 2 ∈ Complex.slitPlane := by
    simpa [Complex.slitPlane, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] using hz
  have hw₀ := Complex.slitPlane_ne_zero hw
  have hHalf : HasDerivAt (fun u : ℂ => u / 2) (1 / 2) z :=
    (hasDerivAt_id z).div_const 2
  have hP : HasDerivAt (fun u : ℂ => (u / 2) ^ a) (a / z * (z / 2) ^ a) z := by
    convert hHalf.cpow_const (c := a) hw using 1
    rw [Complex.cpow_sub _ _ hw₀, Complex.cpow_one]
    field_simp
  have hW : HasDerivAt (fun u : ℂ => (u / 2)^2) (z / 2) z := by
    convert hHalf.fun_pow 2 using 1
    ring
  have hQ := (hasDerivAt_besselIRegular (a + 1) ((z / 2)^2)).comp z hW
  have h := hP.mul hQ
  convert h using 1
  · rfl
  · unfold besselI
    rw [Complex.cpow_add _ _ hw₀, Complex.cpow_one]
    simp only [Function.comp_apply]
    ring

/-- The contiguous order recurrence for the principal modified Bessel function. -/
theorem besselI_contiguous (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselI a z = (2 * (a + 1) / z) * besselI (a + 1) z + besselI (a + 2) z := by
  have hw : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  have h₁ : (z / 2) ^ (a + 1) = (z / 2) ^ a * (z / 2) := by
    rw [Complex.cpow_add _ _ hw, Complex.cpow_one]
  have h₂ : (z / 2) ^ (a + 2) = (z / 2) ^ a * (z / 2) ^ (2 : ℕ) := by
    have htwo := Complex.cpow_natCast (z / 2) (2 : ℕ)
    norm_num only [Nat.cast_ofNat] at htwo
    rw [Complex.cpow_add _ _ hw, htwo]
  simp only [besselI, h₁, h₂]
  rw [besselIRegular_contiguous (a + 1), show a + 1 + 1 = a + 2 by ring,
    show a + 1 + 2 = a + 2 + 1 by ring]
  field_simp

/-- The modified Bessel equation for (I_a) on the principal slit plane. -/
theorem besselI_ode (a : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv (besselI a)) z + z * deriv (besselI a) z -
      (z ^ 2 + a ^ 2) * besselI a z = 0 := by
  have hz₀ := Complex.slitPlane_ne_zero hz
  have hF := hasDerivAt_besselI a hz
  have hG := hasDerivAt_besselI (a + 1) hz
  have hb := ((hasDerivAt_const z a).div (hasDerivAt_id z) hz₀).mul hF
  have hD := hb.add hG
  have hEq : deriv (besselI a) =ᶠ[𝓝 z] (fun u => a / u * besselI a u + besselI (a + 1) u) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with u hu
    exact (hasDerivAt_besselI a hu).deriv
  have hcont := besselI_contiguous a hz₀
  have hcont' : besselI (a + 2) z = besselI a z - 2 * (a + 1) / z * besselI (a + 1) z := by
    rw [hcont]
    ring
  have hD' := hD.deriv
  change deriv (fun u => a / u * besselI a u + besselI (a + 1) u) z = _ at hD'
  simp only [Pi.div_apply, id_eq, zero_mul, mul_one, zero_sub] at hD'
  rw [hEq.deriv_eq, hD', hF.deriv, show a + 1 + 1 = a + 2 by ring, hcont']
  field_simp
  ring

/-- The modified Bessel equation is inherited by the noninteger connection formula for (K_a). -/
theorem besselKNoninteger_ode (a : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv (besselKNoninteger a)) z + z * deriv (besselKNoninteger a) z -
      (z ^ 2 + a ^ 2) * besselKNoninteger a z = 0 := by
  let c := (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * a))
  have he : besselKNoninteger a = fun u => c * (besselI (-a) u - besselI a u) := rfl
  have hD : deriv (besselKNoninteger a) =ᶠ[𝓝 z]
      fun u => c * (deriv (besselI (-a)) u - deriv (besselI a) u) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with u hu
    rw [he, deriv_const_mul_field, deriv_fun_sub
      (analyticAt_besselI (-a) hu).differentiableAt (analyticAt_besselI a hu).differentiableAt]
  rw [hD.deriv_eq, deriv_const_mul_field,
    deriv_fun_sub (analyticAt_besselI (-a) hz).deriv.differentiableAt
      (analyticAt_besselI a hz).deriv.differentiableAt, hD.eq_of_nhds, he]
  linear_combination c * besselI_ode (-a) hz - c * besselI_ode a hz

end
end PainleveOrthogonalSymplectic
