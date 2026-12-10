import ExchangeableArrays.LargeRankFourierDerivatives
import DistinguishedPainleve.Section2LaguerreCompatibility
import DistinguishedPainleve.Section2IntegerCharacteristic

/-! The finite and limiting characteristic functions in §1.5 and their
Painlevé equations, in the half-scale and Section 4 time conventions. -/

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace ExchangeableArrays

noncomputable section

/-- The logarithm is the real logarithm of the positive characteristic
function on the real axis. -/
def fourierLogDerivative (F : ℝ → ℂ) (t : ℝ) : ℝ :=
  t * deriv (fun u => Real.log (F u).re) t

/-- The finite `τ_N` in §1.5 has half the Fourier time used in (15). -/
def sectionFourFiniteTau (N : ℕ) (s : ℝ) : ℝ → ℝ :=
  fourierLogDerivative (fun t => Proposal.finitePhi N (s : ℂ) (t / 2))

/-- The limiting `τ` in §1.5 has half the Fourier time used in (16). -/
def sectionFourLimitTau (s : ℝ) (hs : 0 ≤ s) : ℝ → ℝ :=
  fourierLogDerivative (fun t => Proposal.limitPhi s hs (t / 2))

theorem proposal_Y_one_eq_neg_q_one (C : JointMoments.Configuration) :
    Proposal.Y 1 C = -Proposal.q 1 C := by
  rw [proposal_Y_eq_configurationNewton, show (1 : ℕ) = 0 + 1 from rfl, newtonY_succ]
  simp [proposal_q_eq_configurationQ]

/-- The `Y₁` characteristic function printed in §1.5 is exactly the limit
of the Section 4 trace transform at half time. -/
theorem proposal_limitPhi_half_eq_Y_one (s : ℝ) (hs : 0 ≤ s) (t : ℝ) :
    Proposal.limitPhi s hs (t / 2) =
      ∫ C, Complex.exp (Complex.I * (t : ℂ) * (Proposal.Y 1 C : ℂ) / 2)
        ∂(Proposal.pointLaw s hs).toMeasure := by
  unfold Proposal.limitPhi Proposal.fourierPhase
  apply integral_congr_ae
  refine ae_of_all _ fun C => ?_
  dsimp only []
  rw [proposal_Y_one_eq_neg_q_one]
  congr 1
  push_cast
  ring

theorem sectionFourFiniteTau_eq_finiteTau (N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : -(1/2 : ℝ) < s) :
    sectionFourFiniteTau N s = DistinguishedPainleve.finiteTau N s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have h : (fun t => Proposal.finitePhi (n+1) (s : ℂ) (t / 2)) =
      JointMoments.normalizedTraceCharacteristic (n+1) s := by
    funext t
    simp only [proposal_finitePhi_eq_traceCharacteristic n s hs, show -2*(t/2) = -t by ring]
    exact DistinguishedPainleve.finitePhi_even s hs n t
  unfold sectionFourFiniteTau
  rw [h]
  rfl

theorem proposal_limitPhi_half_eq_phi (s : ℝ) (hs : 0 ≤ s) :
    (fun t => Proposal.limitPhi s hs (t / 2)) = DistinguishedPainleve.phi s (by linarith) := by
  funext t
  simp only [proposal_limitPhi_eq_distinguishedPhi s hs, show -2*(t/2) = -t by ring]
  exact DistinguishedPainleve.phi_even s (by linarith) t

theorem sectionFourLimitTau_eq_tau (s : ℝ) (hs : 0 ≤ s) :
    sectionFourLimitTau s hs = DistinguishedPainleve.tau s (by linarith) := by
  unfold sectionFourLimitTau
  rw [proposal_limitPhi_half_eq_phi]
  rfl

theorem proposal_finitePhi_real_pos (N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (t : ℝ) :
    (Proposal.finitePhi N (s : ℂ) t).im = 0 ∧ 0 < (Proposal.finitePhi N (s : ℂ) t).re := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [proposal_finitePhi_eq_traceCharacteristic n s hs]
  exact ⟨DistinguishedPainleve.finitePhi_im_eq_zero s hs n _,
    (DistinguishedPainleve.finitePhi_phi_re_pos DistinguishedPainleve.finiteIntegralRepresentation
      DistinguishedPainleve.proposition2_4 s hs).1 n _⟩

theorem proposal_limitPhi_real_pos (s : ℝ) (hs : 0 ≤ s) (t : ℝ) :
    (Proposal.limitPhi s hs t).im = 0 ∧ 0 < (Proposal.limitPhi s hs t).re := by
  rw [proposal_limitPhi_eq_distinguishedPhi s hs]
  exact (DistinguishedPainleve.theorem1_2 s (by linarith)).1 _

/-- The finite equation as displayed in §1.5, at positive rank and real
parameter, on both sides of the time origin. -/
theorem sectionFourFiniteTau_painleveV (N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : -(1/2 : ℝ) < s) {t : ℝ} (ht : t ≠ 0) :
    JointMoments.scaledSigmaPainleveV s (N : ℝ)⁻¹ (sectionFourFiniteTau N s) t := by
  rw [sectionFourFiniteTau_eq_finiteTau N hN s hs]
  exact DistinguishedPainleve.proposition2_1 N s t hN hs ht

/-- Equation (13) away from zero and the two separate endpoint properties
in (14). -/
theorem sectionFourLimitTau_painleveIII (s : ℝ) (hs : 0 ≤ s) :
    (∀ t : ℝ, t ≠ 0 → AnalyticAt ℝ (sectionFourLimitTau s hs) t ∧
      JointMoments.SigmaPainleveIII s (sectionFourLimitTau s hs) t) ∧
      (0 < s → ContinuousAt (sectionFourLimitTau s hs) 0 ∧ sectionFourLimitTau s hs 0 = 0) ∧
      (1/2 < s → HasDerivAt (sectionFourLimitTau s hs) 0 0) := by
  rw [sectionFourLimitTau_eq_tau s hs]
  exact (DistinguishedPainleve.theorem1_2 s (by linarith)).2

private theorem fourierLogDerivative_comp_mul (F : ℝ → ℂ) (a t : ℝ) :
    fourierLogDerivative (fun u => F (a * u)) t = fourierLogDerivative F (a * t) := by
  unfold fourierLogDerivative
  rw [deriv_comp_mul_left a (fun u => Real.log (F u).re) t, smul_eq_mul]
  ring

/-- The logarithmic derivative of the transform in (15) uses `-2*t` in
the pinned finite convention. -/
theorem proposal_finitePhi_logDerivative_eq_finiteTau (N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (t : ℝ) :
    fourierLogDerivative (Proposal.finitePhi N (s : ℂ)) t =
      DistinguishedPainleve.finiteTau N s (-2*t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [proposal_finitePhi_eq_traceCharacteristic n s hs, fourierLogDerivative_comp_mul]
  rfl

/-- The logarithmic derivative of the transform in (16) uses `-2*t` in
the pinned limiting convention. -/
theorem proposal_limitPhi_logDerivative_eq_tau (s : ℝ) (hs : 0 ≤ s) (t : ℝ) :
    fourierLogDerivative (Proposal.limitPhi s hs) t =
      DistinguishedPainleve.tau s (by linarith) (-2*t) := by
  rw [proposal_limitPhi_eq_distinguishedPhi s hs, fourierLogDerivative_comp_mul]
  rfl

/-- The exact finite deformed Laguerre representation using the full
Fourier time, including both signs and zero. -/
theorem proposal_finitePhi_eq_laguerrePhi (N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (t : ℝ) :
    Proposal.finitePhi N (s : ℂ) t =
      DistinguishedPainleve.laguerrePhi N s ((2 * |t| : ℝ) : ℂ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp only [proposal_finitePhi_eq_traceCharacteristic n s hs]
  have hAbs : |-2*t| = 2*|t| := by rw [abs_mul]; norm_num
  have hEven : JointMoments.normalizedTraceCharacteristic (n+1) s |-2*t| =
      JointMoments.normalizedTraceCharacteristic (n+1) s (-2*t) := by
    by_cases h : 0 ≤ -2*t
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      exact DistinguishedPainleve.finitePhi_even s hs n _
  rw [← hEven, hAbs]
  exact DistinguishedPainleve.finiteIntegralRepresentation (n+1) s _ (Nat.succ_pos n) hs
    (by positivity)

/-- The two sigma equations in the full Fourier time of (15) and (16).
Use the reciprocal rank for the finite equation and zero for the limit. -/
def sigmaPainleveFourierTime (s r : ℝ) (g : ℝ → ℝ) (t : ℝ) : Prop :=
  (t * deriv (deriv g) t)^2 =
    -4*t*(deriv g t)^3 + (4*s^2 + 4*g t + 4*r^2*t^2)*(deriv g t)^2 +
      4*t*(1 + 2*r*s - 2*r^2*g t)*deriv g t - 4*(1 + 2*r*s - r^2*g t)*g t

private theorem sigmaPainleveFourierTime_of_scaledSigmaPainleveV (s r : ℝ)
    (g : ℝ → ℝ) (t : ℝ) (h : JointMoments.scaledSigmaPainleveV s r g (-2*t)) :
    sigmaPainleveFourierTime s r (fun u => g (-2*u)) t := by
  have hFirst (v : ℝ) : deriv (fun u => g (-2*u)) v = -2 * deriv g (-2*v) := by
    simpa only [smul_eq_mul] using deriv_comp_mul_left (-2) g v
  have hSecond : deriv (deriv (fun u => g (-2*u))) t = 4 * deriv (deriv g) (-2*t) := by
    rw [funext hFirst, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
    ring
  unfold sigmaPainleveFourierTime
  rw [hFirst, hSecond]
  unfold JointMoments.scaledSigmaPainleveV at h
  linear_combination 4*h

/-- The full-time logarithmic derivative of the finite characteristic
function satisfies the rescaled finite equation for real admissible parameters. -/
theorem proposal_finitePhi_painleveV (N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : -(1/2 : ℝ) < s) {t : ℝ} (ht : t ≠ 0) :
    sigmaPainleveFourierTime s (N : ℝ)⁻¹ (fourierLogDerivative (Proposal.finitePhi N (s : ℂ))) t := by
  rw [funext (proposal_finitePhi_logDerivative_eq_finiteTau N hN s hs)]
  apply sigmaPainleveFourierTime_of_scaledSigmaPainleveV
  exact DistinguishedPainleve.proposition2_1 N s _ hN hs (mul_ne_zero (by norm_num) ht)

/-- The full-time logarithmic derivative of the limiting characteristic
function satisfies the rescaled limiting equation. -/
theorem proposal_limitPhi_painleveIII (s : ℝ) (hs : 0 ≤ s) {t : ℝ} (ht : t ≠ 0) :
    sigmaPainleveFourierTime s 0 (fourierLogDerivative (Proposal.limitPhi s hs)) t := by
  rw [funext (proposal_limitPhi_logDerivative_eq_tau s hs)]
  apply sigmaPainleveFourierTime_of_scaledSigmaPainleveV
  have h := ((DistinguishedPainleve.theorem1_2 s (by linarith)).2.1 (-2*t)
    (mul_ne_zero (by norm_num) ht)).2
  simpa [JointMoments.scaledSigmaPainleveV, JointMoments.SigmaPainleveIII] using h

/-- The exponential of the integrated logarithmic derivative recovers the
normalized characteristic function. The positive parameter gives the first
absolute trace moment used for differentiation through the time origin. -/
theorem proposal_limitPhi_half_eq_exp_integral (s : ℝ) (hs : 0 ≤ s) (hpos : 0 < s) (t : ℝ) :
    Proposal.limitPhi s hs (t/2) =
      (Real.exp (∫ u in (0 : ℝ)..t, sectionFourLimitTau s hs u / u) : ℂ) := by
  have hsa : -(1/2 : ℝ) < s := by linarith
  let Φ := DistinguishedPainleve.phi s hsa
  let L (u : ℝ) := Real.log (Φ u).re
  have hPhi (u : ℝ) : Proposal.limitPhi s hs (u/2) = Φ u :=
    congrFun (proposal_limitPhi_half_eq_phi s hs) u
  have hΦpos (u : ℝ) : 0 < (Φ u).re := (DistinguishedPainleve.phi_real_pos s hsa u).2
  have hΦreal (u : ℝ) : (Φ u).im = 0 := (DistinguishedPainleve.phi_real_pos s hsa u).1
  have hΦdiff : ContDiff ℝ 1 Φ := DistinguishedPainleve.contDiff_phi_of_moment s hsa 1 (by decide)
    (by norm_num; linarith)
  have hL : ContDiff ℝ 1 L :=
    (Complex.reCLM.contDiff.comp hΦdiff).log (fun u => (hΦpos u).ne')
  have hTau (u : ℝ) (hu : u ≠ 0) : sectionFourLimitTau s hs u / u = deriv L u := by
    rw [sectionFourLimitTau_eq_tau]
    change u * deriv L u / u = deriv L u
    rw [mul_comm, mul_div_cancel_right₀ _ hu]
  have hIntegral : (∫ u in (0 : ℝ)..t, sectionFourLimitTau s hs u / u) = L t - L 0 := by
    calc
      _ = ∫ u in (0 : ℝ)..t, deriv L u := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu _
        exact hTau u hu
      _ = _ := intervalIntegral.integral_deriv_eq_sub
        (fun _ _ => (hL.differentiable (by decide)).differentiableAt)
        (hL.continuous_deriv_one.intervalIntegrable _ _)
  have hZero : L 0 = 0 := by
    change Real.log (DistinguishedPainleve.phi s hsa 0).re = 0
    rw [DistinguishedPainleve.phi_zero]
    simp
  rw [hPhi, hIntegral, hZero, sub_zero]
  apply Complex.ext
  · rw [Complex.ofReal_re, Real.exp_log (hΦpos t)]
  · rw [hΦreal, Complex.ofReal_im]

/-- The even moments following (14), with precisely the strict moment
condition required to differentiate the half-scale characteristic at zero. -/
theorem sectionFourLimitTau_even_moment (s : ℝ) (hs : 0 ≤ s) (h : ℕ)
    (hMoment : ((2*h : ℕ) : ℝ) < 2*s+1) :
    ((∫ C, (Proposal.Y 1 C)^(2*h) ∂(Proposal.pointLaw s hs).toMeasure : ℝ) : ℂ) =
      (2 : ℂ)^(2*h) * (-1 : ℂ)^h * iteratedDeriv (2*h)
        (fun t => (Real.exp (∫ u in (0 : ℝ)..t, sectionFourLimitTau s hs u / u) : ℂ)) 0 := by
  by_cases hh : h = 0
  · subst h
    simp
  have hsa : -(1/2 : ℝ) < s := by linarith
  have hpos : 0 < s := by
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero hh)
    push_cast at hMoment
    linarith
  let m := 2*h
  let μ := (DistinguishedPainleve.xLaw s hsa).toMeasure
  have hm : m ≠ 0 := by simp [m, hh]
  have hMem : MemLp (id : ℝ → ℝ) (m : ℝ≥0∞) μ := by
    apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
      (by exact_mod_cast hm) (by simp)).mp
    simpa [Real.norm_eq_abs, Real.rpow_natCast] using
      DistinguishedPainleve.integrable_xLaw_abs_pow s hsa m hMoment
  have hChar : DistinguishedPainleve.phi s hsa = fun t => charFun μ ((1 / 2 : ℝ)*t) := by
    funext t
    rw [DistinguishedPainleve.phi_eq_charFun, show (1 / 2 : ℝ)*t = t/2 by ring]
  have hExp : (fun t => (Real.exp (∫ u in (0 : ℝ)..t, sectionFourLimitTau s hs u / u) : ℂ)) =
      DistinguishedPainleve.phi s hsa := by
    funext t
    rw [← proposal_limitPhi_half_eq_exp_integral s hs hpos t]
    exact congrFun (proposal_limitPhi_half_eq_phi s hs) t
  have hY : (∫ x : ℝ, x^m ∂μ) = ∫ C, (Proposal.Y 1 C)^m ∂(Proposal.pointLaw s hs).toMeasure := by
    change (∫ x : ℝ, x^m ∂(DistinguishedPainleve.xLaw s hsa).toMeasure) = _
    rw [DistinguishedPainleve.xLaw, ProbabilityMeasure.toMeasure_map,
      integral_map JointMoments.Configuration.measurable_principalValue.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    refine ae_of_all _ fun C => ?_
    simp only [m, proposal_Y_one_eq_neg_q_one, pow_mul, neg_sq]
    rfl
  change _ = (2 : ℂ)^m * (-1 : ℂ)^h * iteratedDeriv m _ _
  rw [hExp, hChar, iteratedDeriv_comp_const_smul (contDiff_charFun hMem)]
  dsimp only []
  rw [mul_zero, iteratedDeriv_charFun_zero hMem, hY, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hI : Complex.I^m = (-1 : ℂ)^h := by
    change Complex.I^(2*h) = _
    rw [pow_mul, Complex.I_sq]
  have hScale : (2 : ℂ)^m * (1/2 : ℂ)^m = 1 := by rw [← mul_pow]; norm_num
  have hSign : (-1 : ℂ)^h * (-1 : ℂ)^h = 1 := by rw [← mul_pow]; norm_num
  rw [hI]
  calc
    _ = ((2 : ℂ)^m * (1/2 : ℂ)^m) * ((-1 : ℂ)^h * (-1 : ℂ)^h) *
        ((∫ C, (Proposal.Y 1 C)^m ∂(Proposal.pointLaw s hs).toMeasure : ℝ) : ℂ) := by
      rw [hScale, hSign, one_mul, one_mul]
    _ = _ := by ring

/-- Equation (19) in the form with the row and column powers cancelled.
This version includes the normalized value at zero. -/
theorem proposal_limitPhi_integer_besselSeries (s : ℕ) (hs : 0 < s) (t : ℝ) :
    Proposal.limitPhi (s : ℝ) (Nat.cast_nonneg s) t =
      (((-1 : ℝ) ^ (s * (s - 1) / 2) * Real.exp (-|t|) /
        JointMoments.barnesConstant (s : ℝ)) *
        (Matrix.of (fun j k : Fin s => DistinguishedPainleve.modifiedBesselSeries
          (j.val + k.val + 1) (2 * |t|))).det : ℝ) := by
  simp only [proposal_limitPhi_eq_distinguishedPhi]
  have h := DistinguishedPainleve.proposition2_6 s hs (-2*t)
  rw [show |-2*t| = 2*|t| by rw [abs_mul]; norm_num,
    show -(2*|t|)/2 = -|t| by ring] at h
  exact h

end

end ExchangeableArrays
