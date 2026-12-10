module

public import PainleveOrthogonalSymplectic.RHOriginModelCoefficient
public import PainleveOrthogonalSymplectic.RHModelAtInfinityZero
public import PainleveOrthogonalSymplectic.RHModelRealSymmetry
import all PainleveOrthogonalSymplectic.RHOriginMassExpansion
import all PainleveOrthogonalSymplectic.RHOriginMatchingExpansion
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Exact leading scalar expansion of the model at shape zero. -/

open Complex Filter MeasureTheory Metric Set
open scoped Topology Real Matrix Matrix.Norms.Operator

open private originLogHigh originLogLow integral_originLogHigh_eq abs_integral_originLogLow_le
  from PainleveOrthogonalSymplectic.RHOriginMassExpansion

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private theorem originCauchy_zero_positiveReal (t : ℝ) :
    rhOriginCauchy 0 0 (t : ℂ) = (Complex.I / (2 * (π : ℂ))) *
      (((∫ v : ℝ in Ioi t, originLogHigh v) : ℝ) : ℂ) := by
  have hShift : (∫ v : ℝ in Ioi 0, originLogHigh (v + t)) =
      ∫ v : ℝ in Ioi t, originLogHigh v := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
      (Homeomorph.addRight t).measurableEmbedding originLogHigh (Ioi t)
    simpa only [show (fun v : ℝ => v + t) ⁻¹' Ioi t = Ioi 0 by ext v; simp] using h
  have hJ : Complex.exp (-(t : ℂ)) * rhOriginPositiveIntegral 0 0 (t : ℂ) =
      (((∫ v : ℝ in Ioi t, originLogHigh v) : ℝ) : ℂ) := by
    rw [rhOriginPositiveIntegral, ← integral_const_mul]
    rw [← hShift, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v _
    simp only [rhOriginPositiveDensity, Real.rpow_zero, one_mul]
    unfold originLogHigh
    push_cast
    rw [mul_zero, zero_div, sub_zero, div_eq_mul_inv, ← mul_assoc, ← Complex.exp_add,
      show -(t : ℂ) + -(v : ℂ) = -((v : ℂ) + (t : ℂ)) by ring]
    exact mul_comm _ _
  rw [rhOriginCauchy_eq_positiveIntegral]
  calc
    _ = (Complex.I / (2 * (π : ℂ))) *
        (Complex.exp (-(t : ℂ)) * rhOriginPositiveIntegral 0 0 (t : ℂ)) := by
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
      simp [Complex.I_sq]
    _ = _ := by rw [hJ]

private theorem tendsto_originTail_add_log :
    Tendsto (fun t : ℝ => (∫ v : ℝ in Ioi t, originLogHigh v) + Real.log t)
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  let f (t : ℝ) := ∫ v : ℝ in Ioc 0 t, originLogLow v
  have hF : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ continuousWithinAt_id.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [f, Real.norm_eq_abs, id_eq] using abs_integral_originLogLow_le ht
  have h := tendsto_const_nhds.sub hF (f := fun _ => -Real.eulerMascheroniConstant)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  rw [integral_originLogHigh_eq ht.1 ht.2]
  dsimp only [f]
  ring

private theorem zeroShape_origin_regular_value {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0)
    (hDec : ∀ z ∈ ball (0 : ℂ) 1 ∩ slitPlane,
      rhOriginCauchy 0 0 z = F z - Complex.I / (2 * (π : ℂ)) * Complex.log z) :
    F 0 = -(Complex.I / (2 * (π : ℂ))) * (Real.eulerMascheroniConstant : ℂ) := by
  have hCo := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
  have hFc : ContinuousAt (fun t : ℝ => F (t : ℂ)) 0 :=
    ContinuousAt.comp' (f := Complex.ofReal) (by simpa using hF.continuousAt) hCo
  have hC : Tendsto (fun t : ℝ => F (t : ℂ)) (𝓝[>] 0) (𝓝 (F 0)) := by
    simpa only [Complex.ofReal_zero] using hFc.continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
  have hL := ((Complex.continuous_ofReal.tendsto _).comp tendsto_originTail_add_log).const_mul
    (Complex.I / (2 * (π : ℂ)))
  have hLim : Tendsto (fun t : ℝ => (Complex.I / (2 * (π : ℂ))) *
      (((∫ v : ℝ in Ioi t, originLogHigh v) + Real.log t : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-(Complex.I / (2 * (π : ℂ))) * (Real.eulerMascheroniConstant : ℂ))) := by
    simpa only [Function.comp_apply, Complex.ofReal_neg, mul_neg, neg_mul] using hL
  apply tendsto_nhds_unique_of_eventuallyEq hC hLim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hz : (t : ℂ) ∈ ball 0 1 ∩ slitPlane :=
    ⟨by simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2,
      Complex.ofReal_mem_slitPlane.mpr ht.1⟩
  have hDec' := hDec (t : ℂ) hz
  rw [originCauchy_zero_positiveReal, ← Complex.ofReal_log ht.1.le] at hDec'
  rw [Complex.ofReal_add]
  exact sub_eq_iff_eq_add.mp hDec'.symm |>.trans (mul_add _ _ _).symm

private theorem deriv_complexGamma_one :
    deriv Complex.Gamma 1 = -(Real.eulerMascheroniConstant : ℂ) := by
  rw [Complex.deriv_Gamma_one_eq_integral_log, Real.eulerMascheroniConstant_eq_neg_integral_log,
    Complex.ofReal_neg, neg_neg, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  push_cast
  rfl

private theorem besselIntegerOrderDerivative_one_zero :
    besselIntegerOrderDerivative 1 0 = (Real.eulerMascheroniConstant : ℂ) := by
  have h := Complex.differentiableAt_Gamma_one.hasDerivAt.inv (by simp [Complex.Gamma_one])
  have he : (fun c => besselIRegular c 0) = fun c => (Complex.Gamma c)⁻¹ :=
    funext besselIRegular_zero
  rw [besselIntegerOrderDerivative, he]
  change deriv (Complex.Gamma⁻¹) 1 = _
  rw [h.deriv, Complex.Gamma_one, deriv_complexGamma_one]
  simp

private theorem besselThetaIntegerRegular_zero_top :
    besselThetaIntegerRegular 0 0 0 0 = (Real.sqrt π : ℂ) ∧
    besselThetaIntegerRegular 0 0 0 1 =
      (Real.sqrt π : ℂ) * (Complex.I / (π : ℂ)) * (Complex.log 2 - (Real.eulerMascheroniConstant : ℂ)) := by
  constructor
  · simp [besselThetaIntegerRegular, besselThetaLeft, besselIntegerRegular,
      besselIRegular_zero, Complex.Gamma_one, rhDiagonal, rhUpper, rhLower,
      Matrix.mul_apply, Fin.sum_univ_two]
  · simp [besselThetaIntegerRegular, besselThetaLeft, besselIntegerRegular,
      besselIRegular_zero, Complex.Gamma_one, rhDiagonal, rhUpper, rhLower,
      Matrix.mul_apply, Fin.sum_univ_two, besselIntegerRegular12, besselIntegerLogCoeff,
      besselIntegerOrderDerivative_one_zero]
    ring

/-- The first row of the actual zero-order analytic matching prefactor at
the origin, in the normalization of the paper's model RHP. -/
theorem rhLocalTheta_zeroShape_prefactor_top_at_zero {A : ℂ → RHMatrix}
    (hA : AnalyticOnNhd ℂ A (ball 0 1))
    (hMatch : EqOn (besselThetaModel 0) (rhLocalTheta A 0 0) (ball 0 1 ∩ slitPlane)) :
    A 0 0 0 = (Real.sqrt π : ℂ) ∧
    A 0 0 1 = (Real.sqrt π : ℂ) * (Complex.I / (π : ℂ)) *
      (Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) / 2) := by
  obtain ⟨F, hF, he⟩ := exists_rhOriginCauchy_zero_integer 0
  have hDec (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 ∩ slitPlane) :
      rhOriginCauchy 0 0 z = F z - Complex.I / (2 * (π : ℂ)) * Complex.log z := by
    simpa only [Nat.cast_zero, pow_zero, mul_one] using he z hz
  have hF₀ := zeroShape_origin_regular_value (hF 0 (mem_ball_self zero_lt_one)) hDec
  let M (z : ℂ) := besselThetaIntegerRegular 0 z * rhUpper (-F z)
  have hM : AnalyticAt ℂ M 0 := (analyticAt_besselThetaIntegerRegular 0 0).mul
    (analyticAt_rhUpper_comp (hF 0 (mem_ball_self zero_lt_one)).neg)
  have hAgree (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 ∩ slitPlane) : A z = M z := by
    have hn := Complex.slitPlane_ne_zero hz.2
    have hInteger : besselThetaModel 0 = besselThetaInteger 0 := by
      simpa only [Nat.cast_zero] using besselThetaModel_natCast 0
    have hdiag : rhDiagonal 1 1 = (1 : RHMatrix) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
    have hs : besselIntegerSpectralShear 0 z = -F z + rhOriginCauchy 0 0 z := by
      rw [hDec z hz]
      simp only [besselIntegerSpectralShear, besselIntegerLogCoeff, Nat.zero_add, pow_one]
      ring
    have hEq : M z * rhOriginFactor 0 0 z = A z * rhOriginFactor 0 0 z := by
      change M z * rhOriginFactor 0 0 z = rhLocalTheta A 0 0 z
      rw [← hMatch hz, hInteger, besselThetaInteger_eq_regular_mul 0 hn]
      simp only [Nat.cast_zero, zero_div, neg_zero, Complex.cpow_zero, hdiag, Matrix.mul_one]
      dsimp only [M]
      rw [rhOriginFactor]
      simp only [Complex.ofReal_zero, zero_div, neg_zero, Complex.exp_zero, Complex.cpow_zero,
        hdiag, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (rhUpper _) (rhUpper _), ← rhUpper_add, ← hs]
    have h := congrArg (fun N : RHMatrix => N * (rhOriginFactor 0 0 z).adjugate) hEq
    simpa only [Matrix.mul_assoc, Matrix.mul_adjugate, det_rhOriginFactor 0 0 hn,
      one_smul, Matrix.mul_one] using h.symm
  have hCo : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto (s := Ioi (0 : ℝ)) (x := 0))
  have hSame : A 0 = M 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hA 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto.comp hCo)
      (hM.continuousAt.tendsto.comp hCo)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hAgree (t : ℂ)
      ⟨by simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1] using ht.2, Complex.ofReal_mem_slitPlane.mpr ht.1⟩
  rw [hSame]
  obtain ⟨h00, h01⟩ := besselThetaIntegerRegular_zero_top
  constructor
  · simpa only [M, Matrix.mul_apply, Fin.sum_univ_two, rhUpper, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] using h00
  · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, rhUpper, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg]
    rw [h00, h01, hF₀]
    ring

private theorem zeroShape_residue_upper_eq {A : RHMatrix}
    (h00 : A 0 0 = (Real.sqrt π : ℂ))
    (h01 : A 0 1 = (Real.sqrt π : ℂ) * (Complex.I / (π : ℂ)) *
      (Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) / 2)) (x d : ℝ) :
    ((A * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * A.adjugate) 0 1).im =
      d / 2 - 2 * x * (Real.log 2 - Real.eulerMascheroniConstant / 2) := by
  have hs : ((Real.sqrt π : ℝ) : ℂ) ^ 2 = (π : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hlog₂ : Complex.log 2 = (Real.log 2 : ℂ) := by
    exact (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  have he :
      (A * ((x : ℂ) • rhSigma3 -
        ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * A.adjugate) 0 1 =
      -2 * (x : ℂ) * A 0 0 * A 0 1 - (d : ℂ) / (2 * (π : ℂ) * Complex.I) * A 0 0 ^ 2 := by
    rw [Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, rhSigma3, rhDiagonal, Matrix.sub_apply]
    ring
  rw [he, h00, h01, hlog₂]
  have h' : -2 * (x : ℂ) * (Real.sqrt π : ℂ) *
      ((Real.sqrt π : ℂ) * (Complex.I / (π : ℂ)) *
        ((Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2)) -
      (d : ℂ) / (2 * (π : ℂ) * Complex.I) * (Real.sqrt π : ℂ) ^ 2 =
      Complex.I * ((d / 2 - 2 * x * (Real.log 2 - Real.eulerMascheroniConstant / 2) : ℝ) : ℂ) := by
    calc
      _ = -2 * (x : ℂ) * (Real.sqrt π : ℂ) ^ 2 * (Complex.I / (π : ℂ)) *
          ((Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2) -
          (d : ℂ) / (2 * (π : ℂ) * Complex.I) * (Real.sqrt π : ℂ) ^ 2 := by ring
      _ = _ := by
        rw [hs]
        push_cast
        field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
        simp [Complex.I_sq]
  rw [h']
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]

private theorem sigmaLeading_zero_eq_residue {A : RHMatrix}
    (h00 : A 0 0 = (Real.sqrt π : ℂ))
    (h01 : A 0 1 = (Real.sqrt π : ℂ) * (Complex.I / (π : ℂ)) *
      (Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) / 2)) {x : ℝ} (hx : 0 < x) :
    let d := rhOriginZeroMassApprox x - 1
    let Q := A * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * A.adjugate
    sigmaLeading 0 x = (Q 0 1).im / 2 - x := by
  dsimp only
  rw [zeroShape_residue_upper_eq h00 h01]
  simp only [sigmaLeading, ite_true, rhOriginZeroMassApprox, Real.log_div hx.ne' two_ne_zero,
    Real.log_mul two_ne_zero hx.ne']
  ring

open private abs_rhOriginMassDifference_zero_le from PainleveOrthogonalSymplectic.RHOriginMatchingExpansion

private theorem zeroShape_residueError_le {K B x : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hx : 0 < x) (h₂ : 2 * x ≤ 1) (h₁ : x ≤ Real.exp (-1)) :
    K * matchingRate 0 x ^ 2 +
        B * (x ^ 2 + x * |rhOriginMassDifference 0 x| +
          |rhOriginMassDifference 0 x - (rhOriginZeroMassApprox x - 1)|) ≤
      (4 * K + B * (15 + 2 * (9 + 2 * |2 * Real.eulerMascheroniConstant - 1|))) *
        (x ^ 2 * |Real.log x| ^ 2) := by
  let L := |Real.log x|
  let M := 9 + 2 * |2 * Real.eulerMascheroniConstant - 1|
  let S := x ^ 2 * L ^ 2
  have hx₁ : x ≤ 1 := by linarith
  have hLogₓ : Real.log x ≤ 0 := Real.log_nonpos hx.le hx₁
  have hLog₂ : Real.log (2*x) ≤ 0 := Real.log_nonpos (by positivity) h₂
  have hL₁ : 1 ≤ L := by
    rw [show L = -Real.log x from abs_of_nonpos hLogₓ]
    have hL := Real.strictMonoOn_log.monotoneOn hx (Real.exp_pos _) h₁
    rw [Real.log_exp] at hL
    linarith
  have hL₂ : |Real.log (2*x)| ≤ L := by
    rw [abs_of_nonpos hLog₂, show L = -Real.log x from abs_of_nonpos hLogₓ,
      Real.log_mul two_ne_zero hx.ne']
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hLL : L ≤ L ^ 2 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ L - 1) (by linarith : 0 ≤ L)]
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hX₂ : x ^ 2 ≤ S := by
    apply le_mul_of_one_le_right (sq_nonneg _)
    linarith only [hL₁, hLL]
  have hXL : x ^ 2 * (1 + |Real.log (2*x)|) ≤ 2 * S := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hL₁, hL₂, hLL] :
      1 + |Real.log (2*x)| ≤ 2 * L^2) (sq_nonneg x)
    dsimp only [S]
    linarith only [h]
  have hRate : matchingRate 0 x ^ 2 ≤ 4 * S := by
    have hP : (1 + L) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [L]; positivity) (by linarith only [hL₁]) 2
    have h := mul_le_mul_of_nonneg_left hP (sq_nonneg x)
    simp only [matchingRate, ite_true, mul_pow, ← show L = |Real.log x| from rfl]
    dsimp only [S]
    nlinarith only [h]
  have hD : x * |rhOriginMassDifference 0 x| ≤ (2 * M) * S := by
    have hD := mul_le_mul_of_nonneg_left (abs_rhOriginMassDifference_zero_le hx h₂) hx.le
    change _ ≤ x * (M * (x * (1 + |Real.log (2*x)|))) at hD
    exact hD.trans (by
      have h := mul_le_mul_of_nonneg_left hXL hM
      linarith only [h])
  have hA : |rhOriginMassDifference 0 x - (rhOriginZeroMassApprox x - 1)| ≤ 14 * S := by
    have hΓ : rhOriginMass 0 0 = 1 := by
      simpa only [zero_add, Real.Gamma_one] using rhOriginMass_zero (a := 0) (by norm_num)
    rw [rhOriginMassDifference, hΓ, sub_sub_sub_cancel_right]
    apply (abs_rhOriginMass_zeroShape_sub_approx_le hx h₂).trans
    have h := mul_le_mul_of_nonneg_left hXL (show (0 : ℝ) ≤ 7 by norm_num)
    rw [abs_of_nonpos hLog₂] at h
    nlinarith only [h, mul_nonneg (sq_nonneg x) (neg_nonneg.mpr hLog₂)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hRate hK)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hX₂ hD) hA) hB)).trans_eq (by ring)


 
theorem modelRH_proposition1_10_zeroShape {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH 0 x (Ψ x) (C x)) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |rhModelSigmaValue 0 x (C x) - sigmaLeading 0 x| ≤ K * sigmaLeadingError 0 x := by
  have hZero := besselZeroModel_modelRH (a := 0) (by norm_num)
  obtain ⟨A, hA, _, hMatch, K, hK, B, hB, hEst⟩ :=
    exists_rhOriginModelCoefficient_sub_residue_le (a := 0) (R := 1/2)
      (by norm_num) (by norm_num) (by norm_num) hZero
  have hAvals := rhLocalTheta_zeroShape_prefactor_top_at_zero hA hMatch
  let M := 4 * K + B * (15 + 2 * (9 + 2 * |2 * Real.eulerMascheroniConstant - 1|))
  have hM : 0 < M := by dsimp only [M]; positivity
  have hEv : ∀ᶠ x : ℝ in 𝓝[>] 0,
      |rhModelSigmaValue 0 x (C x) - sigmaLeading 0 x| ≤ M * sigmaLeadingError 0 x := by
    filter_upwards [hEst, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2),
      Ioc_mem_nhdsGT (Real.exp_pos (-1))] with x hEst hx hExp
    let d := rhOriginZeroMassApprox x - 1
    let Q := A 0 * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (π : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * (A 0).adjugate
    let E := C x - besselZeroFirstCoefficient 0 - Q
    have hQ : sigmaLeading 0 x = (Q 0 1).im / 2 - x :=
      sigmaLeading_zero_eq_residue hAvals.1 hAvals.2 hx.1
    have hC₀ : (besselZeroFirstCoefficient 0 0 1).im / 2 + 1/16 = (0 : ℝ) := by
      norm_num [besselZeroFirstCoefficient, Matrix.smul_apply, smul_eq_mul, Complex.mul_im]
    have hE : rhModelSigmaValue 0 x (C x) - sigmaLeading 0 x = (E 0 1).im / 2 := by
      rw [hQ, rhModelSigmaValue, rhModelV]
      simp only [E, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.sub_im, Matrix.sub_apply, zero_sub, neg_neg]
      linarith only [hC₀]
    rw [hE, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [sigmaLeadingError]
    calc
      _ ≤ |(E 0 1).im| := div_le_self (abs_nonneg _) (by norm_num)
      _ ≤ ‖E‖ := (Complex.abs_im_le_norm _).trans (norm_rhEntry_le E 0 1)
      _ ≤ K * matchingRate 0 x ^ 2 +
          B * (x ^ 2 + x * |rhOriginMassDifference 0 x| + |rhOriginMassDifference 0 x - d|) :=
        hEst (Ψ x) (C x) (hModel x hx.1) d
      _ ≤ _ := zeroShape_residueError_le hK.le hB.le hx.1 (by linarith [hx.2]) hExp.2
  obtain ⟨δ, hδ, hBδ⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp hEv
  refine ⟨min δ (1/2), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    M, hM, fun x hx => hBδ (Ioc_subset_Ioc_right (min_le_left _ _) hx)⟩

end PainleveOrthogonalSymplectic
