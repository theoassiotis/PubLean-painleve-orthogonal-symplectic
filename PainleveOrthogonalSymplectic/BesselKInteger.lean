module

public import PainleveOrthogonalSymplectic.BesselOrder
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The removable integer-order values of the principal modified Bessel K function.
The construction uses the entire order dependence of I and the simple zeros of sin(πa). -/

open Filter Set
open scoped Topology

namespace PainleveOrthogonalSymplectic

@[expose] public noncomputable section

/-- Integer order reflection for the principal modified Bessel function. -/
theorem besselI_neg_int_order (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    besselI (-(m : ℂ)) z = besselI (m : ℂ) z := by
  cases m with
  | ofNat n => simpa using besselI_neg_nat_order n hz
  | negSucc n =>
      simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_neg] using
        (besselI_neg_nat_order (n + 1) hz).symm

/-- The numerator of the noninteger connection formula as a function of order. -/
def besselKOrderNumerator (z a : ℂ) : ℂ := besselI (-a) z - besselI a z

theorem analyticAt_besselKOrderNumerator {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    AnalyticAt ℂ (besselKOrderNumerator z) a := by
  exact ((analyticAt_besselI_order (-a) hz).comp
    (f := fun c : ℂ => -c) analyticAt_id.neg).fun_sub (analyticAt_besselI_order a hz)

theorem besselKOrderNumerator_int (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    besselKOrderNumerator z (m : ℂ) = 0 := by
  rw [besselKOrderNumerator, besselI_neg_int_order m hz, sub_self]

private theorem sin_pi_int (m : ℤ) : Complex.sin ((Real.pi : ℂ) * (m : ℂ)) = 0 := by
  rw [mul_comm]
  exact Complex.sin_int_mul_pi m

theorem cos_pi_int_eq_neg_one_zpow (m : ℤ) :
    Complex.cos ((Real.pi : ℂ) * (m : ℂ)) = (-1 : ℂ) ^ m := by
  have h := congrArg Complex.ofReal (Real.cos_int_mul_pi m)
  simpa only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one, mul_comm] using h

private theorem cos_pi_int_ne_zero (m : ℤ) : Complex.cos ((Real.pi : ℂ) * (m : ℂ)) ≠ 0 := by
  intro h
  have he := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * (m : ℂ))
  rw [sin_pi_int, h] at he
  norm_num at he

private theorem analyticAt_dslope_self {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (dslope f a) a := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

private theorem deriv_sin_pi (a : ℂ) :
    deriv (fun c : ℂ => Complex.sin ((Real.pi : ℂ) * c)) a =
      (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * a) := by
  have h := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * a)).comp a
    ((hasDerivAt_id a).const_mul (Real.pi : ℂ))
  exact h.deriv.trans (by ring)

/-- The integer value furnished by removal of the order singularity.
This is a derivative in order, with the usual principal branch in the argument. -/
def besselKInteger (m : ℤ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) / 2 * deriv (besselKOrderNumerator z) (m : ℂ) /
    ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (m : ℂ)))

theorem besselKInteger_eq_order_deriv (m : ℤ) (z : ℂ) :
    besselKInteger m z = deriv (besselKOrderNumerator z) (m : ℂ) /
      (2 * Complex.cos ((Real.pi : ℂ) * (m : ℂ))) := by
  unfold besselKInteger
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, cos_pi_int_ne_zero m]

theorem besselKInteger_eq_signed_order_deriv (m : ℤ) (z : ℂ) :
    besselKInteger m z = (-1 : ℂ) ^ m / 2 * deriv (besselKOrderNumerator z) (m : ℂ) := by
  rw [besselKInteger_eq_order_deriv, cos_pi_int_eq_neg_one_zpow]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_zpow, inv_neg, inv_one]
  ring

/-- The derivative of the connection numerator, with its logarithmic part displayed. -/
theorem deriv_besselKOrderNumerator {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    deriv (besselKOrderNumerator z) a =
      -Complex.log (z / 2) * (besselI (-a) z + besselI a z) -
      (z / 2) ^ (-a) * deriv (fun b => besselIRegular b ((z / 2) ^ 2)) (-a + 1) -
      (z / 2) ^ a * deriv (fun b => besselIRegular b ((z / 2) ^ 2)) (a + 1) := by
  have hn := (hasDerivAt_besselI_order (-a) hz).comp a (hasDerivAt_neg' a)
  have hp := hasDerivAt_besselI_order a hz
  have h := (hn.sub hp).deriv
  change deriv (besselKOrderNumerator z) a = _ at h
  rw [h]
  ring

/-- The exact integer-order logarithmic term and the two regularized order derivatives.
It is the scalar logarithmic splitting used in the integer Bessel parametrix. -/
theorem besselKInteger_eq_log_deriv_regular (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    besselKInteger m z =
      -(Complex.log (z / 2) * besselI (m : ℂ) z) /
        Complex.cos ((Real.pi : ℂ) * (m : ℂ)) -
      ((z / 2) ^ (-(m : ℂ)) * deriv (fun b => besselIRegular b ((z / 2) ^ 2)) (-(m : ℂ) + 1) +
        (z / 2) ^ (m : ℂ) * deriv (fun b => besselIRegular b ((z / 2) ^ 2)) ((m : ℂ) + 1)) /
        (2 * Complex.cos ((Real.pi : ℂ) * (m : ℂ))) := by
  rw [besselKInteger_eq_order_deriv, deriv_besselKOrderNumerator hz,
    besselI_neg_int_order m hz]
  ring

/-- The conventional signed logarithmic splitting at integer order. -/
theorem besselKInteger_eq_signed_log_deriv_regular (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    besselKInteger m z =
      -((-1 : ℂ) ^ m) * Complex.log (z / 2) * besselI (m : ℂ) z -
      (-1 : ℂ) ^ m / 2 *
        ((z / 2) ^ (-(m : ℂ)) * deriv (fun b => besselIRegular b ((z / 2) ^ 2)) (-(m : ℂ) + 1) +
          (z / 2) ^ (m : ℂ) * deriv (fun b => besselIRegular b ((z / 2) ^ 2)) ((m : ℂ) + 1)) := by
  rw [besselKInteger_eq_signed_order_deriv, deriv_besselKOrderNumerator hz,
    besselI_neg_int_order m hz]
  ring

/-- The noninteger connection formula with its value at one integer filled in. -/
def besselKOrderExtension (m : ℤ) (z a : ℂ) : ℂ :=
  if a = (m : ℂ) then besselKInteger m z else besselKNoninteger a z

private theorem besselKOrderExtension_eq_dslope (m : ℤ) {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    besselKOrderExtension m z a =
      ((Real.pi : ℂ) / 2) * dslope (besselKOrderNumerator z) (m : ℂ) a /
        dslope (fun c : ℂ => Complex.sin ((Real.pi : ℂ) * c)) (m : ℂ) a := by
  by_cases ha : a = (m : ℂ)
  · subst a
    simp only [besselKOrderExtension, ite_true, dslope_same, deriv_sin_pi, besselKInteger]
  · rw [besselKOrderExtension, ite_eq_right ha, dslope_of_ne _ ha, dslope_of_ne _ ha, slope, slope,
      besselKOrderNumerator_int m hz, sin_pi_int]
    simp only [vsub_eq_sub, sub_zero, smul_eq_mul]
    rw [mul_comm ((a - (m : ℂ))⁻¹), mul_comm ((a - (m : ℂ))⁻¹),
      ← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_assoc,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr ha)]
    unfold besselKNoninteger besselKOrderNumerator
    ring

/-- The order singularity at every integer is removable, without a hypothesis
on the numerator or its limiting value. -/
theorem analyticAt_besselKOrderExtension (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (besselKOrderExtension m z) (m : ℂ) := by
  have hN := analyticAt_dslope_self (analyticAt_besselKOrderNumerator hz (m : ℂ))
  have hSin : AnalyticAt ℂ (fun c : ℂ => Complex.sin ((Real.pi : ℂ) * c)) (m : ℂ) :=
    Complex.analyticAt_sin.comp (f := fun c : ℂ => (Real.pi : ℂ) * c)
      (analyticAt_const.fun_mul analyticAt_id)
  have hD := analyticAt_dslope_self hSin
  have hDne : dslope (fun c : ℂ => Complex.sin ((Real.pi : ℂ) * c)) (m : ℂ) (m : ℂ) ≠ 0 := by
    rw [dslope_same, deriv_sin_pi]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (cos_pi_int_ne_zero m)
  have h := ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (Real.pi : ℂ) / 2) (m : ℂ)).fun_mul hN).div hD hDne
  apply h.congr
  exact Eventually.of_forall fun a => (besselKOrderExtension_eq_dslope m hz a).symm

/-- The principal noninteger connection formula converges to the filled integer value
along every complex order path avoiding the integer itself. -/
theorem tendsto_besselKNoninteger_order_int (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun a : ℂ => besselKNoninteger a z) (𝓝[≠] (m : ℂ)) (𝓝 (besselKInteger m z)) := by
  have h : Tendsto (besselKOrderExtension m z) (𝓝[≠] (m : ℂ))
      (𝓝 (besselKOrderExtension m z (m : ℂ))) :=
    (analyticAt_besselKOrderExtension m hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [show besselKOrderExtension m z (m : ℂ) = besselKInteger m z by simp [besselKOrderExtension]] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact ite_eq_right ha

/-- In particular the ordinary real-order limit at every integer exists at each
fixed positive real argument. -/
theorem tendsto_besselKNoninteger_real_order_int (m : ℤ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a : ℝ => besselKNoninteger (a : ℂ) (x : ℂ))
      (𝓝[≠] (m : ℝ)) (𝓝 (besselKInteger m (x : ℂ))) := by
  have hc : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[≠] (m : ℝ)) (𝓝[≠] (m : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_intCast] using
        (Complex.continuous_ofReal.tendsto (m : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      change (a : ℂ) ≠ (m : ℂ)
      exact_mod_cast ha
  exact (tendsto_besselKNoninteger_order_int m
    (Complex.ofReal_ne_zero.mpr hx.ne')).comp hc

/-- The zero-order logarithm has the conventional negative sign. -/
theorem besselKInteger_zero_eq_log {z : ℂ} (hz : z ≠ 0) :
    besselKInteger 0 z = -Complex.log (z / 2) * besselI 0 z -
      deriv (fun b => besselIRegular b ((z / 2) ^ 2)) 1 := by
  rw [besselKInteger_eq_signed_log_deriv_regular 0 hz]
  norm_num
  ring

end
end PainleveOrthogonalSymplectic
