module

public import PainleveOrthogonalSymplectic.RHOriginModelCoefficient
public import PainleveOrthogonalSymplectic.RHModelAtInfinityZero
public import PainleveOrthogonalSymplectic.RHModelRealSymmetry
import all PainleveOrthogonalSymplectic.RHOriginParameter
import all PainleveOrthogonalSymplectic.RHOriginMatchingExpansion
import all PainleveOrthogonalSymplectic.RHLocalMatching
import all PainleveOrthogonalSymplectic.RHMatchingIntegerCircle
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Right endpoint value of the zero-time Cauchy factor when the shape is positive. -/

open Complex Filter MeasureTheory Metric Set
open scoped Topology Real Matrix Matrix.Norms.Operator

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private theorem tendsto_positiveReal_to_complexZero :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto (s := Ioi (0 : ℝ)) (x := 0))

private theorem positiveReal_mem_origin_slit {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ ball 0 1 ∩ slitPlane :=
  ⟨by simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht.1] using ht.2, Complex.ofReal_mem_slitPlane.mpr ht.1⟩

/-- At positive shape, the zero-time origin transform has its actual
right limit at zero, with the factor in (30). -/
theorem tendsto_rhOriginCauchy_zero_positiveShape_right {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => rhOriginCauchy a 0 (t : ℂ)) (𝓝[>] 0)
      (𝓝 ((Complex.I / (2 * (π : ℂ))) * (Real.Gamma a : ℂ))) := by
  let W (v : ℝ) := v ^ (a - 1) * Real.exp (-v)
  let J (t v : ℝ) := rhOriginPositiveDensity a 0 v / (v + t)
  let M (t : ℝ) := ∫ v : ℝ in Ioi 0, J t v
  have hW : IntegrableOn W (Ioi 0) := by
    simpa only [W, mul_comm (Real.exp _)] using Real.GammaIntegral_convergent ha
  have hCont : ContinuousOn M (Ici 0) := by
    apply continuousOn_of_dominated (bound := W)
    · intro t _
      exact ((measurable_rhOriginPositiveDensity a 0).div (measurable_id.add_const t)).aestronglyMeasurable
    · intro t ht
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      have hv₀ : 0 < v := hv
      have ht₀ : 0 ≤ t := ht
      simp only [J, rhOriginPositiveDensity, mul_zero, zero_div, sub_zero]
      have hNum : 0 ≤ v ^ a * Real.exp (-v) := by positivity
      have hDen : 0 < v + t := by positivity
      rw [Real.norm_of_nonneg (div_nonneg hNum hDen.le)]
      calc
        _ ≤ (v ^ a * Real.exp (-v)) / v := div_le_div_of_nonneg_left hNum hv₀ (by linarith)
        _ = W v := by rw [show W v = v ^ (a - 1) * Real.exp (-v) from rfl, Real.rpow_sub hv₀,
          Real.rpow_one]; ring
    · exact hW
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      exact continuousOn_const.div (continuous_const.add continuous_id).continuousOn fun t ht =>
        (add_pos_of_pos_of_nonneg (show 0 < v from hv) (show 0 ≤ t from ht)).ne'
  have hM₀ : M 0 = Real.Gamma a := by
    rw [Real.Gamma_eq_integral ha]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv₀ : 0 < v := hv
    simp only [J, rhOriginPositiveDensity, mul_zero, zero_div, sub_zero, add_zero,
      Real.rpow_sub hv₀, Real.rpow_one]
    ring
  have hLim : Tendsto M (𝓝[>] 0) (𝓝 (Real.Gamma a)) := by
    rw [← hM₀]
    exact ((hCont 0 (mem_Ici.mpr le_rfl)).tendsto).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hEq (t : ℝ) : rhOriginPositiveIntegral a 0 (t : ℂ) = (M t : ℂ) := by
    rw [rhOriginPositiveIntegral, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v _
    simp only [J, Complex.ofReal_div, Complex.ofReal_add]
  have hCo := (Complex.continuous_ofReal.tendsto (Real.Gamma a)).comp hLim
  have hE : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, Complex.exp_zero] using
      ((Complex.continuous_exp.tendsto (-0 : ℂ)).comp tendsto_positiveReal_to_complexZero.neg)
  have hK (t : ℝ) : -(Complex.exp (-(t : ℂ)) / (2 * (π : ℂ) * Complex.I)) =
      (Complex.I / (2 * (π : ℂ))) * Complex.exp (-(t : ℂ)) := by
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    simp [Complex.I_sq]
  simp_rw [rhOriginCauchy_eq_positiveIntegral, hEq, hK, mul_assoc]
  simpa only [Function.comp_apply, one_mul] using
    (hE.mul hCo).const_mul (Complex.I / (2 * (π : ℂ)))

/-- The regular part at positive noninteger shape shares the limit of the
actual transform, as the principal power vanishes. -/
theorem rhOriginCauchy_zero_positiveShape_regular_value {a : ℝ} (ha : 0 < a)
    {F : ℂ → ℂ} {c : ℂ} (hF : AnalyticAt ℂ F 0)
    (he : ∀ z ∈ ball (0 : ℂ) 1 ∩ slitPlane,
      rhOriginCauchy a 0 z = F z + c * z ^ (a : ℂ)) :
    F 0 = (Complex.I / (2 * (π : ℂ))) * (Real.Gamma a : ℂ) := by
  have hP : Tendsto (fun t : ℝ => (t : ℂ) ^ (a : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto ((0 : ℝ) ^ a)).comp
      ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    rw [Real.zero_rpow ha.ne', Complex.ofReal_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_cpow (show 0 < t from ht).le a
  have hLim : Tendsto (fun t : ℝ => F (t : ℂ) + c * (t : ℂ) ^ (a : ℂ)) (𝓝[>] 0) (𝓝 (F 0)) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      (hF.continuousAt.tendsto.comp tendsto_positiveReal_to_complexZero).add (hP.const_mul c)
  apply tendsto_nhds_unique_of_eventuallyEq hLim (tendsto_rhOriginCauchy_zero_positiveShape_right ha)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact (he _ (positiveReal_mem_origin_slit ht)).symm

/-- The positive-integer logarithmic shear also vanishes at zero. -/
theorem rhOriginCauchy_zero_positiveInteger_regular_value {m : ℕ} (hm : 0 < m)
    {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (he : ∀ z ∈ ball (0 : ℂ) 1 ∩ slitPlane,
      rhOriginCauchy m 0 z = F z - Complex.I / (2 * (π : ℂ)) * (-z) ^ m * Complex.log z) :
    F 0 = (Complex.I / (2 * (π : ℂ))) * (Real.Gamma (m : ℝ) : ℂ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLog : Tendsto (fun t : ℝ => (-(t : ℂ)) ^ m * Complex.log (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_log_mul_rpow_nhdsGT_zero hmR)
    have h' : Tendsto (fun t : ℝ => (-1 : ℂ) ^ m * ((Real.log t * t ^ (m : ℝ) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using h.const_mul ((-1 : ℂ) ^ m)
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    rw [Real.rpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_log ht₀.le,
      ← neg_one_mul (t : ℂ), mul_pow]
    ring
  have hScaled : Tendsto (fun t : ℝ => Complex.I / (2 * (π : ℂ)) * (-(t : ℂ)) ^ m *
      Complex.log (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using hLog.const_mul (Complex.I / (2 * (π : ℂ)))
  have hLim : Tendsto (fun t : ℝ => F (t : ℂ) - Complex.I / (2 * (π : ℂ)) *
      (-(t : ℂ)) ^ m * Complex.log (t : ℂ)) (𝓝[>] 0) (𝓝 (F 0)) := by
    simpa only [Function.comp_apply, sub_zero] using
      (hF.continuousAt.tendsto.comp tendsto_positiveReal_to_complexZero).sub hScaled
  apply tendsto_nhds_unique_of_eventuallyEq hLim (tendsto_rhOriginCauchy_zero_positiveShape_right hmR)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact (he _ (positiveReal_mem_origin_slit ht)).symm

open private rhDiagonal_mul_upper from PainleveOrthogonalSymplectic.RHLocalMatching
open private sine_ne_zero_of_not_integer from PainleveOrthogonalSymplectic.RHMatchingIntegerCircle

private theorem eq_at_origin_of_eqOn_localTheta {a : ℝ} {A B : ℂ → RHMatrix}
    (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0)
    (hEq : EqOn (rhLocalTheta A a 0) (rhLocalTheta B a 0) (ball 0 1 ∩ slitPlane)) : A 0 = B 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (hA.continuousAt.tendsto.comp tendsto_positiveReal_to_complexZero)
    (hB.continuousAt.tendsto.comp tendsto_positiveReal_to_complexZero)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hz := positiveReal_mem_origin_slit ht
  have hm := congrArg (fun U : RHMatrix => U * (rhOriginFactor a 0 (t : ℂ)).adjugate) (hEq hz)
  simpa only [Function.comp_apply, rhLocalTheta, Matrix.mul_assoc, Matrix.mul_adjugate,
    det_rhOriginFactor a 0 (Complex.slitPlane_ne_zero hz.2), one_smul, Matrix.mul_one] using hm

private theorem originGauge_eq_of_shear {a : ℝ} {z : ℂ} (hn : z ≠ 0)
    (R : RHMatrix) (S f : ℂ)
    (hS : z ^ (a : ℂ) * S = -f + rhOriginCauchy a 0 z) :
    R * rhDiagonal (z ^ ((a : ℂ) / 2)) (z ^ (-(a : ℂ) / 2)) * rhUpper S * rhSectorFactor a z =
      (R * rhUpper (-f)) * rhOriginFactor a 0 z := by
  let p := z ^ ((a : ℂ) / 2)
  have hp : p ^ 2 = z ^ (a : ℂ) := by
    rw [show (a : ℂ) = (a : ℂ) / 2 + (a : ℂ) / 2 by ring, Complex.cpow_add _ _ hn, pow_two]
  have hInv : z ^ (-(a : ℂ) / 2) = p⁻¹ := by
    rw [show -(a : ℂ) / 2 = -((a : ℂ) / 2) by ring, Complex.cpow_neg]
  have hOne : rhDiagonal (1 : ℂ) 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  rw [Matrix.mul_assoc R, rhOriginFactor, hInv, rhDiagonal_mul_upper, hp, hS, rhUpper_add]
  simp only [Complex.ofReal_zero, zero_div, neg_zero, Complex.exp_zero, hOne, Matrix.mul_one,
    Matrix.mul_assoc, p]

/-- The exact origin prefactor for positive noninteger order. -/
theorem rhLocalTheta_positiveNoninteger_prefactor_at_zero {a : ℝ} (ha : 0 < a)
    (hna : ¬ isNonnegativeInteger a) {A : ℂ → RHMatrix} (hA : AnalyticAt ℂ A 0)
    (hMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane)) :
    A 0 = besselThetaRegular a 0 * rhUpper (-(Complex.I / (2 * (π : ℂ)) * (Real.Gamma a : ℂ))) := by
  have ha₁ : -1 < a := by linarith
  have hSin := sine_ne_zero_of_not_integer ha₁ hna
  obtain ⟨F, hF, hFmatch⟩ := exists_rhOriginCauchy_zero_noninteger ha₁ hSin
  have hF₀ := hF 0 (mem_ball_self zero_lt_one)
  have he : ∀ z ∈ ball (0 : ℂ) 1 ∩ slitPlane,
      rhOriginCauchy a 0 z = F z + (-besselMatchingCoeff (a : ℂ)) * z ^ (a : ℂ) := by
    intro z hz
    rw [hFmatch z hz]
    simp only [besselMatchingCoeff, besselMatchingSine, neg_mul, sub_eq_add_neg]
  let B (z : ℂ) := besselThetaRegular a z * rhUpper (-F z)
  have hB : AnalyticAt ℂ B 0 := (analyticAt_besselThetaRegular a 0).mul (analyticAt_rhUpper_comp hF₀.neg)
  have hBmatch : EqOn (besselThetaModel a) (rhLocalTheta B a 0) (ball 0 1 ∩ slitPlane) := by
    intro z hz
    have hn := Complex.slitPlane_ne_zero hz.2
    rw [besselThetaModel, dite_eq_right hna, besselThetaNoninteger_eq_regular_mul a hn hSin]
    exact originGauge_eq_of_shear hn _ _ _ (by rw [he z hz]; ring)
  have h := eq_at_origin_of_eqOn_localTheta hA hB (hMatch.symm.trans hBmatch)
  simpa only [B, rhOriginCauchy_zero_positiveShape_regular_value ha hF₀ he] using h

/-- The exact origin prefactor for positive integer order. -/
theorem rhLocalTheta_positiveInteger_prefactor_at_zero {m : ℕ} (hm : 0 < m)
    {A : ℂ → RHMatrix} (hA : AnalyticAt ℂ A 0)
    (hMatch : EqOn (besselThetaModel (m : ℝ)) (rhLocalTheta A (m : ℝ) 0) (ball 0 1 ∩ slitPlane)) :
    A 0 = besselThetaIntegerRegular m 0 *
      rhUpper (-(Complex.I / (2 * (π : ℂ)) * (Real.Gamma (m : ℝ) : ℂ))) := by
  obtain ⟨F, hF, he⟩ := exists_rhOriginCauchy_zero_integer m
  have hF₀ := hF 0 (mem_ball_self zero_lt_one)
  let B (z : ℂ) := besselThetaIntegerRegular m z * rhUpper (-F z)
  have hB : AnalyticAt ℂ B 0 :=
    (analyticAt_besselThetaIntegerRegular m 0).mul (analyticAt_rhUpper_comp hF₀.neg)
  have hBmatch : EqOn (besselThetaModel (m : ℝ)) (rhLocalTheta B (m : ℝ) 0) (ball 0 1 ∩ slitPlane) := by
    intro z hz
    have hn := Complex.slitPlane_ne_zero hz.2
    rw [besselThetaModel_natCast, besselThetaInteger_eq_regular_mul m hn]
    have hS : z ^ (((m : ℝ) : ℂ)) * besselIntegerSpectralShear m z = -F z + rhOriginCauchy m 0 z := by
      rw [he z hz, besselIntegerSpectralShear, besselIntegerLogCoeff, Complex.ofReal_natCast,
        Complex.cpow_natCast, pow_succ, ← neg_one_mul z, mul_pow]
      ring
    simpa only [Complex.ofReal_natCast, B, rhLocalTheta] using originGauge_eq_of_shear hn _ _ _ hS
  have h := eq_at_origin_of_eqOn_localTheta hA hB (hMatch.symm.trans hBmatch)
  simpa only [B, rhOriginCauchy_zero_positiveInteger_regular_value hm hF₀ he] using h

private theorem regularCore_topProduct {a : ℝ} (ha : 0 < a) {V : RHMatrix}
    (h00 : V 0 0 = besselIRegular ((a : ℂ) + 1) 0)
    (h10 : V 1 0 = Complex.I * (π : ℂ) * (a : ℂ) * V 0 0)
    (h11 : V 1 1 = -(Complex.I * (π : ℂ) * (a : ℂ) * V 0 1))
    (hDet : V.det = 1) :
    let R := besselThetaLeft a * V * rhDiagonal ((2 : ℂ) ^ (-(a : ℂ))) ((2 : ℂ) ^ (a : ℂ))
    let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
    R 0 0 = (q : ℂ) ∧ R 0 0 * R 0 1 = Complex.I / (2 * (a : ℂ)) := by
  let R := besselThetaLeft a * V * rhDiagonal ((2 : ℂ) ^ (-(a : ℂ))) ((2 : ℂ) ^ (a : ℂ))
  have hR00 : R 0 0 = (Real.sqrt π : ℂ) * V 0 0 * (2 : ℂ) ^ (-(a : ℂ)) := by
    simp only [R, besselThetaLeft, rhLower, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      mul_zero, add_zero]
  have hR01 : R 0 1 = (Real.sqrt π : ℂ) * V 0 1 * (2 : ℂ) ^ (a : ℂ) := by
    simp only [R, besselThetaLeft, rhLower, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      mul_zero, add_zero, zero_add]
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hTwo : (2 : ℂ) ^ (a : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hSq : (Real.sqrt π : ℂ) ^ 2 = (π : ℂ) := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  change R 0 0 = _ ∧ R 0 0 * R 0 1 = _
  constructor
  · rw [hR00, h00, besselIRegular_zero]
    push_cast [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ← Complex.Gamma_ofReal]
    ring
  · rw [Matrix.det_fin_two, h10, h11] at hDet
    rw [hR00, hR01, Complex.cpow_neg]
    calc
      _ = (Real.sqrt π : ℂ) ^ 2 * (V 0 0 * V 0 1) *
          (((2 : ℂ) ^ (a : ℂ))⁻¹ * (2 : ℂ) ^ (a : ℂ)) := by ring
      _ = _ := by
        rw [inv_mul_cancel₀ hTwo, mul_one, hSq]
        have hAux : 2 * (a : ℂ) * (π : ℂ) * (V 0 0 * V 0 1) = Complex.I := by
          calc
            _ = -(Complex.I ^ 2) * (2 * (a : ℂ) * (π : ℂ) * (V 0 0 * V 0 1)) := by
              rw [Complex.I_sq, neg_neg, one_mul]
            _ = Complex.I * (V 0 0 * -(Complex.I * (π : ℂ) * (a : ℂ) * V 0 1) -
                V 0 1 * (Complex.I * (π : ℂ) * (a : ℂ) * V 0 0)) := by ring
            _ = _ := by rw [hDet, mul_one]
        field_simp [haC]
        linear_combination hAux

private theorem originGauge_topProduct {a q : ℝ} {A R : RHMatrix}
    (hA : A = R * rhUpper (-(Complex.I / (2 * (π : ℂ)) * (Real.Gamma a : ℂ))))
    (hR : R 0 0 = (q : ℂ)) (hProd : R 0 0 * R 0 1 = Complex.I / (2 * (a : ℂ))) :
    A 0 0 = (q : ℂ) ∧ A 0 0 * A 0 1 = Complex.I / (2 * (a : ℂ)) -
      (q : ℂ) ^ 2 * (Complex.I / (2 * (π : ℂ))) * (Real.Gamma a : ℂ) := by
  have he : A 0 0 = (q : ℂ) := by simpa [hA, Matrix.mul_apply, Fin.sum_univ_two, rhUpper] using hR
  refine ⟨he, ?_⟩
  have h01 : A 0 1 = R 0 0 * (-(Complex.I / (2 * (π : ℂ)) * (Real.Gamma a : ℂ))) + R 0 1 := by
    simp [hA, Matrix.mul_apply, Fin.sum_univ_two, rhUpper]
  rw [he, h01, ← hR, mul_add, hProd, hR]
  ring

/-- Exact two upper-entry combinations for the positive-shape matching residue,
including every positive integer. -/
theorem rhLocalTheta_positiveShape_prefactor_top_at_zero {a : ℝ} (ha : 0 < a)
    {A : ℂ → RHMatrix} (hA : AnalyticAt ℂ A 0)
    (hMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane)) :
    let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
    A 0 0 0 = (q : ℂ) ∧ A 0 0 0 * A 0 0 1 = Complex.I / (2 * (a : ℂ)) -
      (q : ℂ) ^ 2 * (Complex.I / (2 * (π : ℂ))) * (Real.Gamma a : ℂ) := by
  by_cases hna : isNonnegativeInteger a
  · obtain ⟨m, rfl⟩ := hna
    have hm : 0 < m := Nat.cast_pos.mp ha
    obtain ⟨hr, hProd⟩ := regularCore_topProduct ha (V := besselIntegerRegular m 0)
      (by simp [besselIntegerRegular]) (by simp [besselIntegerRegular, besselMatchingJet, mul_assoc])
      (by simp [besselIntegerRegular, zero_pow hm.ne']; ring) (det_besselIntegerRegular m 0)
    have hOne : rhUpper 0 = (1 : RHMatrix) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rhUpper]
    have he : besselThetaIntegerRegular m 0 = besselThetaLeft (m : ℝ) * besselIntegerRegular m 0 *
        rhDiagonal ((2 : ℂ) ^ (-((m : ℝ) : ℂ))) ((2 : ℂ) ^ ((m : ℝ) : ℂ)) := by
      simp only [besselThetaIntegerRegular, zero_div, zero_pow hm.ne', mul_zero, hOne,
        Matrix.mul_one, Complex.ofReal_natCast]
    exact originGauge_topProduct (rhLocalTheta_positiveInteger_prefactor_at_zero hm hA hMatch)
      (by rwa [he]) (by rwa [he])
  · have hSin := sine_ne_zero_of_not_integer (by linarith : -1 < a) hna
    obtain ⟨hr, hProd⟩ := regularCore_topProduct ha (V := besselMatchingRegular (a : ℂ) 0)
      (by simp [besselMatchingRegular]) (by simp [besselMatchingRegular, besselMatchingJet, mul_assoc])
      (by simp [besselMatchingRegular, besselMatchingJet]; ring) (det_besselMatchingRegular _ _ hSin)
    have he : besselThetaRegular a 0 = besselThetaLeft a * besselMatchingRegular (a : ℂ) 0 *
        rhDiagonal ((2 : ℂ) ^ (-(a : ℂ))) ((2 : ℂ) ^ (a : ℂ)) := by
      simp only [besselThetaRegular, zero_div]
    exact originGauge_topProduct (rhLocalTheta_positiveNoninteger_prefactor_at_zero ha hna hA hMatch)
      (by rwa [he]) (by rwa [he])

/-- The positive-shape scalar residue for any approximating mass difference.
The mass derivative's linear term cancels the analytic Cauchy contribution. -/
theorem rhLocalTheta_positiveShape_scalar_matching_residue {a : ℝ} (ha : 0 < a)
    {A : ℂ → RHMatrix} (hA : AnalyticAt ℂ A 0)
    (hMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane)) (x d : ℝ) :
    let Q := A 0 * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * (A 0).adjugate
    let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
    (Q 0 1).im / 2 - x = x * (-(1 + 2 * a) / (2 * a)) +
      q ^ 2 / (4 * π) * (d + 2 * x * Real.Gamma a) := by
  obtain ⟨h00, hProd⟩ := rhLocalTheta_positiveShape_prefactor_top_at_zero ha hA hMatch
  let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
  have he :
      (A 0 * ((x : ℂ) • rhSigma3 -
        ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) *
          (A 0).adjugate) 0 1 =
      -2 * (x : ℂ) * (A 0 0 0 * A 0 0 1) - (d : ℂ) / (2 * (π : ℂ) * Complex.I) * A 0 0 0 ^ 2 := by
    rw [Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, rhSigma3, rhDiagonal, Matrix.sub_apply]
    ring
  have h : -2 * (x : ℂ) * (Complex.I / (2 * (a : ℂ)) -
      (q : ℂ) ^ 2 * (Complex.I / (2 * (π : ℂ))) * (Real.Gamma a : ℂ)) -
      (d : ℂ) / (2 * (π : ℂ) * Complex.I) * (q : ℂ) ^ 2 =
      Complex.I * ((-x / a + q ^ 2 / (2 * π) * (d + 2 * x * Real.Gamma a) : ℝ) : ℂ) := by
    have hI : (d : ℂ) / (2 * (π : ℂ) * Complex.I) = -Complex.I * ((d : ℂ) / (2 * (π : ℂ))) := by
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
      simp [Complex.I_sq]
    rw [hI]
    push_cast
    field_simp [ofReal_ne_zero.mpr ha.ne', ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  change _ = x * (-(1 + 2 * a) / (2 * a)) + q ^ 2 / (4 * π) * (d + 2 * x * Real.Gamma a)
  rw [he, hProd, h00, h]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
  field_simp [ha.ne', Real.pi_ne_zero]
  ring

open private exists_integral_rhOriginTimeDensityDifference_le_rate from
  PainleveOrthogonalSymplectic.RHOriginParameter
open private abs_rhOriginMassDifference_eq_density_difference from
  PainleveOrthogonalSymplectic.RHOriginMatchingExpansion

/-- At positive shape, the scalar mass asymptotic suffices for Proposition 1.10.
The matching and projection errors are both of order `x²`. -/
theorem modelRH_proposition1_10_positiveShape_of_mass {a : ℝ} (ha : 0 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x))
    (hMass : let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
      ∃ D > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ),
        |x * (-(1 + 2 * a) / (2 * a)) +
          q ^ 2 / (4 * π) * (rhOriginMassDifference a x + 2 * x * Real.Gamma a) -
          sigmaLeading a x| ≤ D * x ^ 2) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ M > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |rhModelSigmaValue a x (C x) - sigmaLeading a x| ≤ M * sigmaLeadingError a x := by
  have ha₁ : -1 < a := by linarith
  have hRate (x : ℝ) : matchingRate a x = x := by
    simp only [matchingRate, ite_eq_right ha.ne', min_eq_left (show 1 ≤ a+1 by linarith), Real.rpow_one]
  obtain ⟨D, hD, hMass⟩ := hMass
  obtain ⟨L, hL, hMassSize⟩ := exists_integral_rhOriginTimeDensityDifference_le_rate ha₁
  obtain ⟨A, hA, _, hMatch, K, hK, B, hB, hEst⟩ :=
    exists_rhOriginModelCoefficient_sub_residue_le (R := 1/2)
      ha₁ (by norm_num) (by norm_num) (besselZeroModel_modelRH ha₁)
  let M := K + B * (1 + L) + D
  have hM : 0 < M := by dsimp only [M]; positivity
  have hErr : ∀ᶠ x : ℝ in 𝓝[>] 0,
      |rhModelSigmaValue a x (C x) - sigmaLeading a x| ≤ M * sigmaLeadingError a x := by
    filter_upwards [hEst, hMass, Ioc_mem_nhdsGT zero_lt_one] with x hEst hMass hx
    let d := rhOriginMassDifference a x
    let Q := A 0 * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * (A 0).adjugate
    let E := C x - besselZeroFirstCoefficient a - Q
    have hQ := rhLocalTheta_positiveShape_scalar_matching_residue ha
      (hA 0 (mem_ball_self zero_lt_one)) hMatch x d
    have hσ : |(Q 0 1).im / 2 - x - sigmaLeading a x| ≤ D * x ^ 2 := by simpa only [Q, hQ] using hMass
    have hC₀ : (besselZeroFirstCoefficient a 0 1).im / 2 + (1 - 4 * a ^ 2) / 16 = 0 := by
      have h := congrArg Complex.re (rhModelV_besselZeroFirstCoefficient a)
      simp only [rhModelV, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, Complex.ofReal_re] at h
      linarith only [h]
    have hE : rhModelSigmaValue a x (C x) - ((Q 0 1).im / 2 - x) = (E 0 1).im / 2 := by
      simp only [rhModelSigmaValue, rhModelV, E, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.sub_im, Matrix.sub_apply, zero_sub, neg_neg]
      linarith only [hC₀]
    have hBound : |(E 0 1).im / 2| ≤ (K + B * (1 + L)) * x ^ 2 := by
      have hd : |d| ≤ L * x := by
        change |rhOriginMassDifference a x| ≤ _
        rw [abs_rhOriginMassDifference_eq_density_difference ha₁ hx.1.le]
        simpa only [ite_eq_right ha.ne', min_eq_left (show 1 ≤ a+1 by linarith), Real.rpow_one]
          using hMassSize x hx
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        _ ≤ |(E 0 1).im| := div_le_self (abs_nonneg _) (by norm_num)
        _ ≤ ‖E‖ := (Complex.abs_im_le_norm _).trans (norm_rhEntry_le E 0 1)
        _ ≤ K * x ^ 2 + B * (x ^ 2 + x * |d|) := by
          simpa only [hRate, d, sub_self, abs_zero, add_zero] using hEst (Ψ x) (C x) (hModel x hx.1) d
        _ ≤ K * x ^ 2 + B * (x ^ 2 + x * (L * x)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hd hx.1.le)) hB.le)
        _ = _ := by ring
    have hRateErr : x ^ (2 : ℕ) ≤ sigmaLeadingError a x := by
      rw [sigmaLeadingError, ite_eq_right ha.ne']
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    have hDec : rhModelSigmaValue a x (C x) - sigmaLeading a x =
        (E 0 1).im / 2 + ((Q 0 1).im / 2 - x - sigmaLeading a x) := by linarith only [hE]
    rw [hDec]
    calc
      _ ≤ |(E 0 1).im / 2| + |(Q 0 1).im / 2 - x - sigmaLeading a x| := abs_add_le _ _
      _ ≤ (K + B * (1 + L)) * x ^ 2 + D * x ^ 2 := add_le_add hBound hσ
      _ = M * x ^ 2 := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRateErr hM.le
  obtain ⟨δ, hδ, hBδ⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp hErr
  refine ⟨min δ (1/2), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    M, hM, fun x hx => hBδ (Ioc_subset_Ioc_right (min_le_left _ _) hx)⟩

end PainleveOrthogonalSymplectic
