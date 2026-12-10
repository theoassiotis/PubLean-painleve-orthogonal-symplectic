module

public import PainleveOrthogonalSymplectic.RHOriginModelCoefficient
public import PainleveOrthogonalSymplectic.RHModelAtInfinityZero
public import PainleveOrthogonalSymplectic.RHModelRealSymmetry
import all PainleveOrthogonalSymplectic.RHOriginZero
import all PainleveOrthogonalSymplectic.RHOriginParameter
import all PainleveOrthogonalSymplectic.RHOriginMatchingExpansion
import all PainleveOrthogonalSymplectic.RHOriginMomentLeading
import all PainleveOrthogonalSymplectic.RHOriginMassExpansion
import all PainleveOrthogonalSymplectic.RHLocalMatching
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The exact regular gauge and scalar leading expansion at negative shape. -/

open Complex Filter MeasureTheory Metric Set
open scoped Topology Real Matrix Matrix.Norms.Operator

open private hasDerivAt_cpow_origin from PainleveOrthogonalSymplectic.RHOriginZero
open private expNegSubOne integrableOn_compensatedMellin from
  PainleveOrthogonalSymplectic.RHOriginMomentLeading
open private originIntegral_Ioi_split from PainleveOrthogonalSymplectic.RHOriginMassExpansion
open private rhDiagonal_mul_upper from PainleveOrthogonalSymplectic.RHLocalMatching

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private def originK : ℂ := -(1 / (2 * (π : ℂ) * Complex.I))

private theorem originK_eq : originK = Complex.I / (2 * (π : ℂ)) := by
  unfold originK
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  simp [Complex.I_sq]

private theorem originRemainder_zero_negative {a : ℝ} (ha : -1 < a) (ha₀ : a < 0) :
    rhOriginAnalyticRemainder a 0 0 =
      originK * (((Real.Gamma (a+1) / a - 1 / a : ℝ)) : ℂ) := by
  let p (v : ℝ) := v ^ (a - 1)
  let w (v : ℝ) := p v * (Real.exp (-v) - 1)
  have hW : IntegrableOn w (Ioi 0) := integrableOn_compensatedMellin ha ha₀
  have hWL := hW.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  have hWH := hW.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
  have hP : IntegrableOn p (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hLow : (∫ v : ℝ in Ioc 0 1,
      (rhOriginCutoffDensity a 0 v : ℂ) * expNegDividedDifference ((v : ℂ) + 0)) =
      ((∫ v : ℝ in Ioc 0 1, w v : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    have hv₀ : 0 < v := hv.1
    change (rhOriginCutoffDensity a 0 v : ℂ) * expNegDividedDifference ((v : ℂ) + 0) = (w v : ℂ)
    rw [add_zero, expNegDividedDifference_eq (ofReal_ne_zero.mpr hv₀.ne'),
      rhOriginCutoffDensity_zero_time]
    simp only [w, p, Real.rpow_sub hv₀, Real.rpow_one, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hHigh : (∫ v : ℝ in Ioi 1, (rhOriginPositiveDensity a 0 v : ℂ) / ((v : ℂ) + 0)) =
      ((∫ v : ℝ in Ioi 1, w v + p v : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv₀ : 0 < v := zero_lt_one.trans hv
    simp only [w, p, rhOriginPositiveDensity, mul_zero, zero_div, sub_zero, add_zero,
      Real.rpow_sub hv₀, Real.rpow_one, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hIntP : (∫ v : ℝ in Ioi 1, p v) = -(1 / a) := by
    rw [show (∫ v : ℝ in Ioi 1, p v) = ∫ v : ℝ in Ioi 1, v ^ (a - 1) from rfl,
      integral_Ioi_rpow_of_lt (by linarith : a - 1 < -1) zero_lt_one, Real.one_rpow]
    rw [show a-1+1 = a by ring, neg_div]
  have hIntW : (∫ v : ℝ in Ioi 0, w v) = Real.Gamma (a+1) / a :=
    integral_compensatedMellin_eq_Gamma_div ha ha₀
  unfold rhOriginAnalyticRemainder
  simp only [neg_zero, Complex.exp_zero, one_mul, hLow, hHigh]
  rw [integral_add hWH hP, ← Complex.ofReal_add, ← add_assoc,
    ← originIntegral_Ioi_split zero_le_one hWL hWH, hIntW, hIntP, ← sub_eq_add_neg]
  rfl

private theorem tendsto_positiveReal_to_complexZero :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto (s := Ioi (0 : ℝ)) (x := 0))

private theorem positiveReal_mem_origin_slit {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ ball 0 1 ∩ slitPlane :=
  ⟨by simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht.1] using ht.2, Complex.ofReal_mem_slitPlane.mpr ht.1⟩

/-- Exact regular part of the zero-time Cauchy factor at the origin for `−1<a<0`. -/
theorem rhOriginCauchy_zero_negative_regular_value {a : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    {F : ℂ → ℂ} {c : ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (he : ∀ z ∈ ball (0 : ℂ) 1 ∩ slitPlane,
      rhOriginCauchy a 0 z = F z + c * z ^ (a : ℂ)) :
    F 0 = (Complex.I / (2 * (π : ℂ))) * ((Real.Gamma (a+1) / a : ℝ) : ℂ) := by
  let J := rhOriginSingularIntegral a 0
  let R := rhOriginAnalyticRemainder a 0
  let G := F - R
  have hR := analyticOnNhd_rhOriginAnalyticRemainder ha (x := 0) le_rfl
  have hG := hF.sub hR
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 ∩ slitPlane) :
      originK * J z = G z + c * z ^ (a : ℂ) := by
    have h := rhOriginCauchy_eq_singular_add_analyticRemainder ha le_rfl hz.2
    rw [he z hz] at h
    change F z + c * z ^ (a : ℂ) = originK * J z + R z at h
    change originK * J z = F z - R z + c * z ^ (a : ℂ)
    linear_combination -h
  have hEuler (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 ∩ slitPlane) :
      z * deriv G z = (a : ℂ) * G z - originK / (1 + z) := by
    have hJ : HasDerivAt J (deriv J z) z :=
      (hasDerivAt_rhOriginSingularIntegral ha le_rfl hz.2).differentiableAt.hasDerivAt
    have hEq : (fun u => G u + c * u ^ (a : ℂ)) =ᶠ[𝓝 z] fun u => originK * J u := by
      filter_upwards [(isOpen_ball.inter Complex.isOpen_slitPlane).mem_nhds hz] with u hu
      exact (hd u hu).symm
    have hDeriv := ((hG z hz.1).differentiableAt.hasDerivAt.add
      ((hasDerivAt_cpow_origin (a := a) hz.2).const_mul c)).congr_of_eventuallyEq hEq.symm
    have hh : deriv G z + c * ((a : ℂ) * z ^ (a : ℂ) / z) = originK * deriv J z :=
      hDeriv.unique (hJ.const_mul originK)
    have hE := rhOriginSingularIntegral_zero_time_euler ha hz.2
    change z * deriv J z = (a : ℂ) * J z - 1 / (1 + z) at hE
    have hp : z * (c * ((a : ℂ) * z ^ (a : ℂ) / z)) = c * (a : ℂ) * z ^ (a : ℂ) := by
      field_simp [Complex.slitPlane_ne_zero hz.2]
    linear_combination z * hh + originK * hE + (a : ℂ) * hd z hz - hp
  have hG₀ := hG 0 (mem_ball_self zero_lt_one)
  have hL : Tendsto (fun t : ℝ => (t : ℂ) * deriv G (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply, G, R] using tendsto_positiveReal_to_complexZero.mul
      (hG₀.deriv.continuousAt.tendsto.comp tendsto_positiveReal_to_complexZero)
  have hRight : Tendsto (fun t : ℝ => (a : ℂ) * G (t : ℂ) - originK / (1 + (t : ℂ)))
      (𝓝[>] 0) (𝓝 ((a : ℂ) * G 0 - originK)) := by
    have hD := (tendsto_const_nhds (x := originK)).div
      (tendsto_const_nhds.add tendsto_positiveReal_to_complexZero) (by norm_num : (1 : ℂ) + 0 ≠ 0)
    simpa only [add_zero, div_one, Function.comp_apply, Pi.div_apply, G, R] using
      ((hG₀.continuousAt.tendsto.comp tendsto_positiveReal_to_complexZero).const_mul (a : ℂ)).sub hD
  have hLim : 0 = (a : ℂ) * G 0 - originK := by
    apply tendsto_nhds_unique_of_eventuallyEq hL hRight
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hEuler _ (positiveReal_mem_origin_slit ht)
  have hAne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₀.ne
  have hVal : G 0 = originK / (a : ℂ) := by
    apply (eq_div_iff hAne).2
    linear_combination -hLim
  change F 0 - R 0 = _ at hVal
  rw [show F 0 = R 0 + originK / (a : ℂ) by linear_combination hVal,
    show R 0 = _ from originRemainder_zero_negative ha ha₀, originK_eq]
  push_cast
  ring

private theorem negativeShape_noninteger {a : ℝ} (ha₀ : a < 0) :
    ¬ isNonnegativeInteger a := by
  rintro ⟨n, rfl⟩
  exact ha₀.not_ge (Nat.cast_nonneg n)

private theorem negativeShape_sin_neg {a : ℝ} (ha : -1 < a) (ha₀ : a < 0) :
    Real.sin (π * a) < 0 := by
  apply Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos ha₀)
  nlinarith only [mul_lt_mul_of_pos_left ha Real.pi_pos]

private theorem negativeShape_sin_ne {a : ℝ} (ha : -1 < a) (ha₀ : a < 0) :
    Complex.sin ((π : ℂ) * (a : ℂ)) ≠ 0 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
  exact ofReal_ne_zero.mpr (negativeShape_sin_neg ha ha₀).ne

private theorem besselThetaRegular_zero_top (a : ℝ) :
    besselThetaRegular a 0 0 0 = (Real.sqrt π : ℂ) * (2 : ℂ) ^ (-(a : ℂ)) /
      Complex.Gamma ((a : ℂ) + 1) ∧
    besselThetaRegular a 0 0 1 = (Real.sqrt π : ℂ) * besselMatchingCoeff (a : ℂ) *
      (2 : ℂ) ^ (a : ℂ) / Complex.Gamma (1 - (a : ℂ)) := by
  constructor <;> simp [besselThetaRegular, besselThetaLeft, besselMatchingRegular,
    Matrix.mul_apply, Fin.sum_univ_two, besselIRegular_zero, rhLower, rhDiagonal,
    div_eq_mul_inv] <;> ring

/-- The upper row combinations needed in the first matching residue for actual
zero-time prefactors in the range `-1 < a < 0`. -/
theorem rhLocalTheta_negativeShape_prefactor_top_at_zero {a : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    {A : ℂ → RHMatrix} (hA : AnalyticOnNhd ℂ A (ball 0 1))
    (hMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane)) :
    let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
    A 0 0 0 = (q : ℂ) ∧
      A 0 0 0 * A 0 0 1 = Complex.I / (2 * (a : ℂ)) -
        (q : ℂ) ^ 2 * (Complex.I / (2 * (π : ℂ))) * ((Real.Gamma (a + 1) / a : ℝ) : ℂ) := by
  let q := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
  have hSin := negativeShape_sin_ne ha ha₀
  obtain ⟨F, hF, he⟩ := exists_rhOriginCauchy_zero_noninteger ha hSin
  have he' : ∀ z ∈ ball (0 : ℂ) 1 ∩ slitPlane,
      rhOriginCauchy a 0 z = F z + (-besselMatchingCoeff (a : ℂ)) * z ^ (a : ℂ) := by
    intro z hz
    rw [he z hz]
    simp only [besselMatchingCoeff, besselMatchingSine, neg_mul, sub_eq_add_neg]
  have hF₀ := rhOriginCauchy_zero_negative_regular_value ha ha₀ hF he'
  let M (z : ℂ) := besselThetaRegular a z * rhUpper (-F z)
  have hM : AnalyticAt ℂ M 0 := (analyticAt_besselThetaRegular a 0).mul
    (analyticAt_rhUpper_comp (hF 0 (mem_ball_self zero_lt_one)).neg)
  have hAgree (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 ∩ slitPlane) : A z = M z := by
    have hn := Complex.slitPlane_ne_zero hz.2
    let p := z ^ ((a : ℂ) / 2)
    have hp : p ^ 2 = z ^ (a : ℂ) := by
      rw [show (a : ℂ) = (a : ℂ) / 2 + (a : ℂ) / 2 by ring, Complex.cpow_add _ _ hn, pow_two]
    have hInv : z ^ (-(a : ℂ) / 2) = p⁻¹ := by
      rw [show -(a : ℂ) / 2 = -((a : ℂ) / 2) by ring, Complex.cpow_neg]
    have hShear : p ^ 2 * (-besselMatchingCoeff (a : ℂ)) = -F z + rhOriginCauchy a 0 z := by
      rw [he z hz, hp]
      unfold besselMatchingCoeff besselMatchingSine
      ring
    have hOne : rhDiagonal (1 : ℂ) 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
    have hEq : M z * rhOriginFactor a 0 z = A z * rhOriginFactor a 0 z := by
      change rhLocalTheta M a 0 z = rhLocalTheta A a 0 z
      rw [← hMatch hz, besselThetaModel, dite_eq_right (negativeShape_noninteger ha₀),
        besselThetaNoninteger_eq_regular_mul a hn hSin, hInv]
      rw [rhLocalTheta, rhOriginFactor, hInv]
      simp only [Complex.ofReal_zero, zero_div, neg_zero, Complex.exp_zero, hOne, Matrix.mul_one]
      change _ = besselThetaRegular a z * rhDiagonal p p⁻¹ * rhUpper (-besselMatchingCoeff (a : ℂ)) *
        rhSectorFactor a z
      rw [Matrix.mul_assoc (besselThetaRegular a z) (rhDiagonal p p⁻¹), rhDiagonal_mul_upper,
        hShear, rhUpper_add]
      simp only [M, p, Matrix.mul_assoc]
    have h := congrArg (fun N : RHMatrix => N * (rhOriginFactor a 0 z).adjugate) hEq
    simpa only [Matrix.mul_assoc, Matrix.mul_adjugate, det_rhOriginFactor a 0 hn,
      one_smul, Matrix.mul_one] using h.symm
  have hSame : A 0 = M 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hA 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto.comp tendsto_positiveReal_to_complexZero)
      (hM.continuousAt.tendsto.comp tendsto_positiveReal_to_complexZero)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hAgree (t : ℂ) (positiveReal_mem_origin_slit ht)
  obtain ⟨h00, h01⟩ := besselThetaRegular_zero_top a
  have hq : besselThetaRegular a 0 0 0 = (q : ℂ) := by
    rw [h00]
    simp only [q, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      ← Complex.Gamma_ofReal, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat, Complex.ofReal_neg]
  have hProd : besselThetaRegular a 0 0 0 * besselThetaRegular a 0 0 1 =
      Complex.I / (2 * (a : ℂ)) := by
    rw [h00, h01]
    have hπ : ((π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₀.ne
    have hΓ : Complex.Gamma ((a : ℂ) + 1) * Complex.Gamma (1 - (a : ℂ)) =
        (a : ℂ) * ((π : ℂ) / besselMatchingSine (a : ℂ)) := by
      rw [Complex.Gamma_add_one _ haC, mul_assoc, Complex.Gamma_mul_Gamma_one_sub, besselMatchingSine]
    have hSquare : (Real.sqrt π : ℂ) ^ 2 = (π : ℂ) := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    have hTwo : (2 : ℂ) ^ (a : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    calc
      _ = (Real.sqrt π : ℂ) ^ 2 * besselMatchingCoeff (a : ℂ) /
          (Complex.Gamma ((a : ℂ) + 1) * Complex.Gamma (1 - (a : ℂ))) := by
        rw [Complex.cpow_neg, div_mul_div_comm]
        congr 1
        calc
          _ = (Real.sqrt π : ℂ) ^ 2 * besselMatchingCoeff (a : ℂ) *
              (((2 : ℂ) ^ (a : ℂ))⁻¹ * (2 : ℂ) ^ (a : ℂ)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hTwo, mul_one]
      _ = _ := by
        rw [hSquare, hΓ, besselMatchingCoeff, besselMatchingSine]
        field_simp [hπ, haC, hSin]
  change A 0 0 0 = (q : ℂ) ∧ _
  rw [hSame]
  have hM₀ : M 0 0 0 = (q : ℂ) := by
    simpa only [M, Matrix.mul_apply, Fin.sum_univ_two, rhUpper, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] using hq
  refine ⟨hM₀, ?_⟩
  change M 0 0 0 * (besselThetaRegular a 0 * rhUpper (-F 0)) 0 1 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, rhUpper, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_neg]
  rw [hM₀, ← hq, mul_add, hProd, hF₀, hq]
  ring

private theorem negativeShape_residue_upper_eq {a : ℝ} (ha₀ : a < 0) {A : RHMatrix}
    {q : ℝ} (h00 : A 0 0 = (q : ℂ))
    (hProd : A 0 0 * A 0 1 = Complex.I / (2 * (a : ℂ)) -
        (q : ℂ) ^ 2 * (Complex.I / (2 * (π : ℂ))) * ((Real.Gamma (a + 1) / a : ℝ) : ℂ))
    (x d : ℝ) :
    ((A * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * A.adjugate) 0 1).im =
      -x / a + q ^ 2 / (2 * π) * (d + 2 * x * (Real.Gamma (a + 1) / a)) := by
  have he :
      (A * ((x : ℂ) • rhSigma3 -
        ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * A.adjugate) 0 1 =
      -2 * (x : ℂ) * (A 0 0 * A 0 1) - (d : ℂ) / (2 * (π : ℂ) * Complex.I) * A 0 0 ^ 2 := by
    rw [Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, rhSigma3, rhDiagonal, Matrix.sub_apply]
    ring
  rw [he, hProd, h00]
  have h : -2 * (x : ℂ) * (Complex.I / (2 * (a : ℂ)) -
      (q : ℂ) ^ 2 * (Complex.I / (2 * (π : ℂ))) * ((Real.Gamma (a + 1) / a : ℝ) : ℂ)) -
      (d : ℂ) / (2 * (π : ℂ) * Complex.I) * (q : ℂ) ^ 2 =
      Complex.I * ((-x / a + q ^ 2 / (2 * π) * (d + 2 * x * (Real.Gamma (a + 1) / a)) : ℝ) : ℂ) := by
    have hI : (d : ℂ) / (2 * (π : ℂ) * Complex.I) = -Complex.I * ((d : ℂ) / (2 * (π : ℂ))) := by
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
      simp [Complex.I_sq]
    rw [hI]
    push_cast
    field_simp [ofReal_ne_zero.mpr ha₀.ne, ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  rw [h]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]

private theorem negativeShape_fractional_factor {a x : ℝ}
    (ha : -1 < a) (ha₀ : a < 0) (hx : 0 < x) :
    let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
    q^2 / (4 * π) * ((2 * x) ^ (a + 1) * Real.Gamma (-a - 1)) =
        (π / Real.sin (π * a)) * x ^ (a + 1) * (2 : ℝ) ^ (-a - 1) /
          (Real.Gamma (1 + a) ^ 2 * Real.Gamma (2 + a)) := by
  have hΓ : Real.Gamma (-a - 1) * Real.Gamma (2 + a) = π / Real.sin (π * a) := by
    have h := Real.Gamma_mul_Gamma_one_sub (-a - 1)
    rw [show 1 - (-a-1) = 2+a by ring,
      show π * (-a-1) = -(π * a + π) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg] at h
    exact h
  have hΓ₀ : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ₂ : Real.Gamma (2 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hP : ((2 : ℝ) ^ (-a)) ^ 2 * (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (-a - 1) * 4 := by
    rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -a + -a + (a + 1) = (-a - 1) + 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
    norm_num
  have hΓ' : Real.Gamma (-a - 1) = (π / Real.sin (π * a)) / Real.Gamma (2 + a) :=
    (eq_div_iff hΓ₂).2 hΓ
  dsimp only
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.mul_rpow zero_le_two hx.le,
    hΓ', show 1 + a = a + 1 by ring]
  calc
    _ = (((2 : ℝ) ^ (-a)) ^ 2 * (2 : ℝ) ^ (a + 1)) *
      ((π / Real.sin (π * a)) * x ^ (a + 1) / (4 * (Real.Gamma (a+1) ^ 2 * Real.Gamma (2+a)))) := by
      field_simp [hΓ₀, hΓ₂, Real.pi_ne_zero]
    _ = _ := by rw [hP]; ring

private theorem sigmaLeading_negative_eq_residue {a : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    {A : RHMatrix}
    (hA : let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
      A 0 0 = (q : ℂ) ∧ A 0 0 * A 0 1 = Complex.I / (2 * (a : ℂ)) -
        (q : ℂ) ^ 2 * (Complex.I / (2 * (π : ℂ))) * ((Real.Gamma (a + 1) / a : ℝ) : ℂ))
    {x : ℝ} (hx : 0 < x) :
    let d := rhOriginNegativeShapeMassDifferenceApprox a x
    let Q := A * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * A.adjugate
    sigmaLeading a x = (Q 0 1).im / 2 - x := by
  dsimp only at hA ⊢
  rw [negativeShape_residue_upper_eq ha₀ hA.1 hA.2]
  have h := negativeShape_fractional_factor ha ha₀ hx
  dsimp only at h
  simp only [sigmaLeading, ite_eq_right ha₀.ne, ite_eq_right (negativeShape_noninteger ha₀),
    rhOriginNegativeShapeMassDifferenceApprox, sub_add_cancel]
  have hLin : x * (-(1 + 2 * a) / (2 * a)) = (-x / a) / 2 - x := by
    field_simp [ha₀.ne]
    ring
  rw [hLin]
  linear_combination -h

open private exists_integral_rhOriginTimeDensityDifference_le_rate from
  PainleveOrthogonalSymplectic.RHOriginParameter
open private abs_rhOriginMassDifference_eq_density_difference from
  PainleveOrthogonalSymplectic.RHOriginMatchingExpansion

private theorem exists_negativeShape_residueError_le {a K B : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    (hK : 0 < K) (hB : 0 < B) :
    ∃ M > (0 : ℝ), ∀ x ∈ Ioc (0 : ℝ) 1,
      K * matchingRate a x ^ 2 +
        B * (x ^ 2 + x * |rhOriginMassDifference a x| +
          |rhOriginMassDifference a x - rhOriginNegativeShapeMassDifferenceApprox a x|) ≤
        M * sigmaLeadingError a x := by
  obtain ⟨D, hD, hRate⟩ := exists_integral_rhOriginTimeDensityDifference_le_rate ha
  let J := (1 / (a + 1) + 1 / (-a)) * (2 : ℝ) ^ (a + 2)
  have hJ : 0 ≤ J := by
    have ha₁ : 0 < a + 1 := by linarith
    have ha₂ : 0 < -a := by linarith
    dsimp only [J]
    positivity
  refine ⟨K + B * (1 + D + J), by positivity, fun x hx => ?_⟩
  let d := rhOriginNegativeShapeMassDifferenceApprox a x
  have hDiff : |rhOriginMassDifference a x| ≤ D * x ^ (a + 1) := by
    rw [abs_rhOriginMassDifference_eq_density_difference ha hx.1.le]
    simpa only [ite_eq_right ha₀.ne, min_eq_right (show a + 1 ≤ 1 by linarith)] using hRate x hx
  have hAbs : |rhOriginMassDifference a x - d| ≤ J * x ^ (a + 2) := by
    have h := abs_rhOriginMass_sub_negativeShapeLeading_le ha ha₀ hx.1
    change |rhOriginMass a x - (Real.Gamma (a + 1) + (2 * x) ^ (a + 1) * Real.Gamma (-a - 1) -
      (2 * x) * (Real.Gamma (a + 1) / a))| ≤ _ at h
    have hKpow : (1 / (a + 1) + 1 / (-a)) * (2 * x) ^ (a + 2) = J * x ^ (a + 2) := by
      rw [Real.mul_rpow zero_le_two hx.1.le, ← mul_assoc]
    rw [hKpow] at h
    rw [rhOriginMassDifference, rhOriginMass_zero ha]
    have he : rhOriginMass a x - Real.Gamma (a + 1) - d =
        rhOriginMass a x - (Real.Gamma (a + 1) + (2 * x) ^ (a + 1) * Real.Gamma (-a - 1) -
          (2 * x) * (Real.Gamma (a + 1) / a)) := by
      dsimp only [d, rhOriginNegativeShapeMassDifferenceApprox]
      ring
    rwa [he]
  have hxSq : x ^ (2 : ℕ) ≤ x ^ (2 * a + 2) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
  have hRateSq : matchingRate a x ^ 2 = x ^ (2 * a + 2) := by
    rw [matchingRate, ite_eq_right ha₀.ne, min_eq_right (show a + 1 ≤ 1 by linarith),
      pow_two, ← Real.rpow_add hx.1, show (a + 1) + (a + 1) = 2 * a + 2 by ring]
  have hP : x ^ (a + 2) ≤ x ^ (2 * a + 2) :=
    Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
  have hxD : x * |rhOriginMassDifference a x| ≤ D * x ^ (2 * a + 2) := by
    have h' := mul_le_mul_of_nonneg_left hDiff hx.1.le
    have he : x * (D * x ^ (a + 1)) = D * x ^ (a + 2) := by
      rw [show x * (D * x ^ (a + 1)) = D * (x ^ (a + 1) * x) by ring,
        ← Real.rpow_add_one hx.1.ne', show (a+1)+1 = a+2 by ring]
    rw [he] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left hP hD.le)
  simp only [sigmaLeadingError, ite_eq_right ha₀.ne, ite_eq_right (negativeShape_noninteger ha₀),
    hRateSq]
  have hTerms := add_le_add (add_le_add hxSq hxD) (hAbs.trans (mul_le_mul_of_nonneg_left hP hJ))
  calc
    _ ≤ K * x ^ (2 * a + 2) + B * (x ^ (2 * a + 2) + D * x ^ (2 * a + 2) + J * x ^ (2 * a + 2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hTerms hB.le)
    _ = (K + B * (1 + D + J)) * x ^ (2 * a + 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- Proposition 1.10 throughout the negative-shape range, for any family of
actual model coefficients. -/
theorem modelRH_proposition1_10_negativeShape {a : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ M > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |rhModelSigmaValue a x (C x) - sigmaLeading a x| ≤ M * sigmaLeadingError a x := by
  obtain ⟨A, hA, _, hMatch, K, hK, B, hB, hEst⟩ :=
    exists_rhOriginModelCoefficient_sub_residue_le (R := 1/2)
      ha (by norm_num) (by norm_num) (besselZeroModel_modelRH ha)
  have hAvals := rhLocalTheta_negativeShape_prefactor_top_at_zero ha ha₀ hA hMatch
  obtain ⟨M, hM, hErr⟩ := exists_negativeShape_residueError_le ha ha₀ hK hB
  have hEv : ∀ᶠ x : ℝ in 𝓝[>] 0,
      |rhModelSigmaValue a x (C x) - sigmaLeading a x| ≤ M * sigmaLeadingError a x := by
    filter_upwards [hEst, Ioc_mem_nhdsGT zero_lt_one] with x hEst hx
    let d := rhOriginNegativeShapeMassDifferenceApprox a x
    let Q := A 0 * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * (A 0).adjugate
    let E := C x - besselZeroFirstCoefficient a - Q
    have hQ : sigmaLeading a x = (Q 0 1).im / 2 - x :=
      sigmaLeading_negative_eq_residue ha ha₀ hAvals hx.1
    have hC₀ : (besselZeroFirstCoefficient a 0 1).im / 2 + (1 - 4 * a ^ 2) / 16 = 0 := by
      have h := congrArg Complex.re (rhModelV_besselZeroFirstCoefficient a)
      simp only [rhModelV, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, Complex.ofReal_re] at h
      linarith only [h]
    have hE : rhModelSigmaValue a x (C x) - sigmaLeading a x = (E 0 1).im / 2 := by
      rw [hQ, rhModelSigmaValue, rhModelV]
      simp only [E, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.sub_im, Matrix.sub_apply, zero_sub, neg_neg]
      linarith only [hC₀]
    rw [hE, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ |(E 0 1).im| := div_le_self (abs_nonneg _) (by norm_num)
      _ ≤ ‖E‖ := (Complex.abs_im_le_norm _).trans (norm_rhEntry_le E 0 1)
      _ ≤ K * matchingRate a x ^ 2 +
          B * (x ^ 2 + x * |rhOriginMassDifference a x| + |rhOriginMassDifference a x - d|) :=
        hEst (Ψ x) (C x) (hModel x hx.1) d
      _ ≤ _ := hErr x hx
  obtain ⟨δ, hδ, hBδ⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp hEv
  refine ⟨min δ (1/2), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    M, hM, fun x hx => hBδ (Ioc_subset_Ioc_right (min_le_left _ _) hx)⟩

end PainleveOrthogonalSymplectic
