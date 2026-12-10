module

public import PainleveOrthogonalSymplectic.BesselKContinuation
import all PainleveOrthogonalSymplectic.BesselKContinuation
import all PainleveOrthogonalSymplectic.BesselKRotation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! Continuity in the real order of the positive-axis K integral. -/

open Filter Set MeasureTheory
open scoped Topology
open private besselModelK_eq_noninteger from PainleveOrthogonalSymplectic.BesselKContinuation
open private sine_ne_zero_rotation from PainleveOrthogonalSymplectic.BesselKRotation

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- Dominated convergence in the real order of the gamma integral, including
the fixed offset of the powers produced by argument differentiation. -/
theorem continuousAt_kRealGammaIntegral_order_shift {b x : ℝ} (hb : -1 < b) (hx : 1 ≤ x)
    (δ : ℝ) : ContinuousAt (fun c => kRealGammaIntegral c (c + δ) x) b := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ε := (b + 1) / 2
  let F (s t : ℝ) := Real.exp (-t) * t ^ s * (1 + t / (2 * x)) ^ (s + δ)
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlo : -1 < b - ε := by dsimp [ε]; linarith
  have hhi : -1 < b + ε := by linarith
  have hS : ∀ᶠ s in 𝓝 b, s ∈ Ioo (b - ε) (b + ε) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hM : ∀ᶠ s in 𝓝 b, AEStronglyMeasurable (F s) μ := by
    filter_upwards [hS] with s hs
    exact (integrable_gamma_scaled_power (hlo.trans hs.1) (s + δ) hx).aestronglyMeasurable
  have hD : ∀ᶠ s in 𝓝 b, ∀ᵐ t ∂μ, ‖F s t‖ ≤ F (b - ε) t + F (b + ε) t := by
    filter_upwards [hS] with s hs
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hq : 0 < 1 + t / (2 * x) := by positivity
    let u := t * (1 + t / (2 * x))
    have hu : 0 < u := mul_pos ht₀ hq
    have hf (y : ℝ) : F y t = (Real.exp (-t) * (1 + t / (2 * x)) ^ δ) * u ^ y := by
      unfold F u
      rw [Real.mul_rpow ht₀.le hq.le, Real.rpow_add hq]
      ring
    rw [hf, hf, hf, Real.norm_of_nonneg (by positivity)]
    by_cases hu₁ : u ≤ 1
    · have h := Real.rpow_le_rpow_of_exponent_ge hu hu₁ hs.1.le
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu₁) hs.2.le
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  have hL : ∀ᵐ t ∂μ, Tendsto (fun s => F s t) (𝓝 b) (𝓝 (F b t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hq : 0 < 1 + t / (2 * x) := by positivity
    have h₁ := (Real.continuousAt_const_rpow (a := t) (b := b) ht₀.ne').tendsto
    have hArg : Tendsto (fun s : ℝ => s + δ) (𝓝 b) (𝓝 (b + δ)) :=
      (continuousAt_id.add continuousAt_const).tendsto
    have h₂ := (Real.continuousAt_const_rpow (a := 1 + t / (2 * x)) (b := b + δ) hq.ne').tendsto.comp hArg
    exact ((h₁.const_mul (Real.exp (-t))).mul h₂)
  exact tendsto_integral_filter_of_dominated_convergence _ hM hD
    ((integrable_gamma_scaled_power hlo (b - ε + δ) hx).add
      (integrable_gamma_scaled_power hhi (b + ε + δ) hx)) hL

/-- Continuity in the common order of the two powers. -/
theorem continuousAt_kRealGammaIntegral_order {b x : ℝ} (hb : -1 < b) (hx : 1 ≤ x) :
    ContinuousAt (fun c => kRealGammaIntegral c c x) b := by
  simpa only [add_zero] using continuousAt_kRealGammaIntegral_order_shift hb hx 0

private theorem continuousAt_kRealBesselKIntegral_gammaFactor {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) :
    ContinuousAt (fun b : ℝ => Real.sqrt (Real.pi / 2) / Real.Gamma (b + 1 / 2)) ν := by
  have hG₀ : 0 < ν + 1 / 2 := by linarith
  have hG : ContinuousAt Real.Gamma (ν + 1 / 2) :=
    (Real.differentiableAt_Gamma (fun n hn => by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt
  have hArg : ContinuousAt (fun y : ℝ => y + 1 / 2) ν := continuousAt_id.add continuousAt_const
  exact continuousAt_const.div (hG.comp_of_eq hArg rfl) (Real.Gamma_pos_of_pos hG₀).ne'

theorem continuousAt_kRealBesselKIntegral_order {ν x : ℝ} (hν : -(1 / 2 : ℝ) < ν) (hx : 1 ≤ x) :
    ContinuousAt (fun b => kRealBesselKIntegral b x) ν := by
  have hArg' : ContinuousAt (fun y : ℝ => y - 1 / 2) ν := continuousAt_id.sub continuousAt_const
  have hF : ContinuousAt (fun b => kRealGammaIntegral (b - 1 / 2) (b - 1 / 2) x) ν :=
    (continuousAt_kRealGammaIntegral_order (b := ν - 1 / 2) (by linarith) hx).comp_of_eq hArg' rfl
  exact (continuousAt_kRealBesselKIntegral_gammaFactor hν).mul (continuousAt_const.mul hF)

/-- At fixed positive argument the actual derivative of the integral is also
continuous in its real order. -/
theorem continuousAt_deriv_kRealBesselKIntegral_order {ν x : ℝ}
    (hν : -(1 / 2 : ℝ) < ν) (hx : 1 < x) :
    ContinuousAt (fun b => deriv (kRealBesselKIntegral b) x) ν := by
  let F (b : ℝ) := kRealGammaIntegral (b - 1 / 2) (b - 1 / 2) x
  let G (b : ℝ) := kRealGammaIntegral (b - 1 / 2 + 1) (b - 1 / 2 - 1) x
  have hF : ContinuousAt F ν := by
    have hArg : ContinuousAt (fun y : ℝ => y - 1 / 2) ν := continuousAt_id.sub continuousAt_const
    exact (continuousAt_kRealGammaIntegral_order (b := ν - 1 / 2) (by linarith) hx.le).comp_of_eq hArg rfl
  have hG : ContinuousAt G ν := by
    have hArg : ContinuousAt (fun y : ℝ => y - 1 / 2 + 1) ν :=
      (continuousAt_id.sub continuousAt_const).add continuousAt_const
    have h := (continuousAt_kRealGammaIntegral_order_shift (b := ν - 1 / 2 + 1)
      (by linarith) hx.le (-2)).comp_of_eq hArg rfl
    have he (y : ℝ) : y - 1 / 2 + 1 + -2 = y - 1 / 2 - 1 := by ring
    simpa only [Function.comp_def, he, G] using h
  have hCoef : ContinuousAt (fun y : ℝ => -((y - 1 / 2) / (2 * x ^ 2))) ν := by fun_prop
  let H (b : ℝ) := (Real.sqrt (Real.pi / 2) / Real.Gamma (b + 1 / 2)) * kRealPrefactor x *
    ((-1 - 1 / (2 * x)) * F b + (-((b - 1 / 2) / (2 * x ^ 2))) * G b)
  have h : ContinuousAt H ν := ((continuousAt_kRealBesselKIntegral_gammaFactor hν).mul
    continuousAt_const).mul ((continuousAt_const.mul hF).add (hCoef.mul hG))
  have heq : (fun b => deriv (kRealBesselKIntegral b) x) =ᶠ[𝓝 ν]
      fun b => (Real.sqrt (Real.pi / 2) / Real.Gamma (b + 1 / 2)) * kRealPrefactor x *
        ((-1 - 1 / (2 * x)) * F b + (-((b - 1 / 2) / (2 * x ^ 2))) * G b) := by
    filter_upwards [Ioi_mem_nhds hν] with b hb
    have hb' : -(1 / 2 : ℝ) < b := hb
    rw [(hasDerivAt_kRealBesselKIntegral hb' hx).deriv,
      (hasDerivAt_kRealGammaIntegral (b := b - 1 / 2) (by linarith) (b - 1 / 2) hx).deriv]
  exact h.congr_of_eventuallyEq heq

private theorem eventually_Ioo_natCast (m : ℕ) :
    ∀ᶠ a : ℝ in 𝓝[>] (m : ℝ), a ∈ Ioo (m : ℝ) (m + 1) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (m : ℝ) < m + 1 by linarith))] with a ha ha'
  exact ⟨ha, ha'⟩

private theorem sine_ne_zero_of_mem_Ioo_natCast {m : ℕ} {a : ℝ}
    (ha : a ∈ Ioo (m : ℝ) (m + 1)) : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0 := by
  have hP : 0 < Real.pi * (a - m) := mul_pos Real.pi_pos (sub_pos.mpr ha.1)
  have hP' : Real.pi * (a - m) < Real.pi := by
    have hh : a - (m : ℝ) < 1 := by linarith [ha.2]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh Real.pi_pos
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
  rw [show Real.pi * a = Real.pi * (a - m) + m * Real.pi by ring, Real.sin_add_nat_mul_pi]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.sin_pos_of_pos_of_lt_pi hP hP').ne'

/-- The actual removable integer-order value agrees with the same K integral.
The noninteger identification extends by continuity in the order on the positive real axis. -/
theorem kRealBesselKIntegral_eq_modelK_natCast (m : ℕ) {x : ℝ} (hx : 1 < x) :
    (kRealBesselKIntegral (m : ℝ) x : ℂ) = besselModelK (m : ℝ) (x : ℂ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hK := (tendsto_besselKNoninteger_real_order_int (m : ℤ) (zero_lt_one.trans hx)).mono_left
    (nhdsGT_le_nhdsNE (m : ℝ))
  have hK' : Tendsto (fun a : ℝ => besselKNoninteger (a : ℂ) (x : ℂ))
      (𝓝[>] (m : ℝ)) (𝓝 (besselModelK (m : ℝ) (x : ℂ))) := by
    simpa only [Int.cast_natCast, besselModelK_natCast_rotation] using hK
  have hC := (continuousAt_kRealBesselKIntegral_order (ν := (m : ℝ)) (by linarith) hx.le).tendsto
  have hC' : Tendsto (fun a : ℝ => (kRealBesselKIntegral a x : ℂ))
      (𝓝[>] (m : ℝ)) (𝓝 (kRealBesselKIntegral (m : ℝ) x : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hC).mono_left nhdsWithin_le_nhds
  have hEq : (fun a : ℝ => (kRealBesselKIntegral a x : ℂ)) =ᶠ[𝓝[>] (m : ℝ)]
      fun a => besselKNoninteger (a : ℂ) (x : ℂ) := by
    filter_upwards [eventually_Ioo_natCast m] with a ha
    have ha₀ : 0 < a := hm.trans_lt ha.1
    have hS := sine_ne_zero_of_mem_Ioo_natCast ha
    have h := (kRealBesselKIntegral_eq_modelK (by linarith : -1 < a) hS hx).1
    rw [abs_of_pos ha₀, besselModelK_eq_noninteger hS] at h
    exact h
  exact tendsto_nhds_unique (hC'.congr' hEq) hK'

/-- Differentiating the positive-axis equality identifies the integer-order
argument derivative as well. -/
theorem deriv_kRealBesselKIntegral_eq_modelK_natCast (m : ℕ) {x : ℝ} (hx : 1 < x) :
    ((deriv (kRealBesselKIntegral (m : ℝ)) x : ℝ) : ℂ) =
      deriv (besselModelK (m : ℝ)) (x : ℂ) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hM := ((analyticAt_besselModelK (m : ℝ) (w := (x : ℂ))
    (Or.inl (by simpa using hx₀))).differentiableAt.hasDerivAt).comp_ofReal
  have hν : -(1 / 2 : ℝ) < m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hF := (kRealBesselKIntegral_argumentJets hν hx).1.ofReal_comp
  have hE : (fun y : ℝ => (kRealBesselKIntegral (m : ℝ) y : ℂ)) =ᶠ[𝓝 x]
      (fun y : ℝ => besselModelK (m : ℝ) (y : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact kRealBesselKIntegral_eq_modelK_natCast m hy
  exact ((hF.congr_of_eventuallyEq hE.symm).deriv).symm.trans hM.deriv

private theorem deriv_besselModelK_order_succ_natCast_real (m : ℕ) {x : ℝ} (hx : 1 < x) :
    deriv (besselModelK (m : ℝ)) (x : ℂ) =
      (m : ℂ) / (x : ℂ) * besselModelK (m : ℝ) (x : ℂ) -
        besselModelK ((m + 1 : ℕ) : ℝ) (x : ℂ) := by
  let K (b : ℝ) : ℂ := kRealBesselKIntegral b x
  let D (b : ℝ) : ℂ := ((deriv (kRealBesselKIntegral b) x : ℝ) : ℂ)
  let E (b : ℝ) : ℂ := (b : ℂ) / (x : ℂ) * K b - K (b + 1)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD : ContinuousAt D (m : ℝ) := Complex.continuous_ofReal.continuousAt.comp
    (continuousAt_deriv_kRealBesselKIntegral_order (by linarith) hx)
  have hK {b : ℝ} (hb : 0 ≤ b) : ContinuousAt K b := Complex.continuous_ofReal.continuousAt.comp
    (continuousAt_kRealBesselKIntegral_order (by linarith) hx.le)
  have hNext : ContinuousAt (fun b : ℝ => K (b + 1)) (m : ℝ) := by
    have hArg : ContinuousAt (fun b : ℝ => b + 1) (m : ℝ) := continuousAt_id.add continuousAt_const
    exact (hK (by positivity : 0 ≤ (m : ℝ) + 1)).comp_of_eq hArg rfl
  have hCoef : ContinuousAt (fun b : ℝ => (b : ℂ) / (x : ℂ)) (m : ℝ) := by fun_prop
  have hE : ContinuousAt E (m : ℝ) := (hCoef.mul (hK hm)).sub hNext
  have heq : D =ᶠ[𝓝[>] (m : ℝ)] E := by
    filter_upwards [eventually_Ioo_natCast m] with a ha
    have ha₀ : 0 < a := hm.trans_lt ha.1
    have hs := sine_ne_zero_of_mem_Ioo_natCast ha
    have ha₁ : a + 1 ∈ Ioo ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h₀ := kRealBesselKIntegral_eq_modelK (by linarith : -1 < a) hs hx
    have h₁ := kRealBesselKIntegral_eq_modelK (by linarith : -1 < a + 1)
      (sine_ne_zero_of_mem_Ioo_natCast ha₁) hx
    rw [abs_of_pos ha₀] at h₀
    rw [abs_of_pos (by linarith : 0 < a + 1)] at h₁
    exact (show D a = E a by
      unfold D E K
      rw [h₀.2, h₀.1, h₁.1]
      exact deriv_besselModelK_order_succ_noninteger hs (Or.inl (by simpa using zero_lt_one.trans hx)))
  have he := tendsto_nhds_unique ((hD.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    (hE.tendsto.mono_left nhdsWithin_le_nhds)
  unfold D E K at he
  rwa [deriv_kRealBesselKIntegral_eq_modelK_natCast m hx,
    kRealBesselKIntegral_eq_modelK_natCast m hx, Complex.ofReal_natCast,
    ← Nat.cast_succ, kRealBesselKIntegral_eq_modelK_natCast (m + 1) hx] at he

/-- The adjacent-order argument derivative formula extends through the
removable integer orders, on the entire open Hankel sector. -/
theorem deriv_besselModelK_order_succ_natCast (m : ℕ) {z : ℂ} (hz : z ∈ kHankelDomain) :
    deriv (besselModelK (m : ℝ)) z =
      (m : ℂ) / z * besselModelK (m : ℝ) z - besselModelK ((m + 1 : ℕ) : ℝ) z := by
  refine eqOn_kHankelDomain_of_positive_tail (f := deriv (besselModelK (m : ℝ)))
    (g := fun w => (m : ℂ) / w * besselModelK (m : ℝ) w - besselModelK ((m + 1 : ℕ) : ℝ) w) ?_ ?_
    (fun _ hx => deriv_besselModelK_order_succ_natCast_real m hx) hz
  · intro w hw
    exact (analyticAt_besselModelK _ (kHankelDomain_subset_slitPlane hw)).deriv
  · intro w hw
    have hs := kHankelDomain_subset_slitPlane hw
    have hm : AnalyticAt ℂ (fun w : ℂ => (m : ℂ) / w) w :=
      analyticAt_const.div analyticAt_id (Complex.slitPlane_ne_zero hs)
    exact (hm.mul (analyticAt_besselModelK _ hs)).sub (analyticAt_besselModelK _ hs)

/-- The exact normalized K value remainder also holds at every admissible integer order. -/
theorem besselNormalizedKArgument_remainder_natCast (m : ℕ) :
    ∃ C > 0, ∀ z ∈ kHankelDomain,
      ‖besselNormalizedKArgument (m : ℝ) z - besselHankelPolynomial (m : ℝ) z⁻¹‖ ≤ C * ‖z⁻¹‖ ^ 5 :=
  besselNormalizedKArgument_remainder_of_positiveIdentification (fun _ hx => by
    rw [abs_of_nonneg (Nat.cast_nonneg m)]
    exact (kRealBesselKIntegral_eq_modelK_natCast m hx).symm)

/-- The uniform complex-sector derivative remainder at all integer orders. -/
theorem besselNormalizedNegKDerivArgument_remainder_natCast (m : ℕ) :
    ∃ C > 0, ∀ z ∈ kHankelDomain,
      ‖besselNormalizedNegKDerivArgument (m : ℝ) z - besselHankelDerivativePolynomial (m : ℝ) z⁻¹‖ ≤
        C * ‖z⁻¹‖ ^ 5 := by
  refine besselNormalizedNegKDerivArgument_remainder_of_adjacent ?_
    (besselNormalizedKArgument_remainder_natCast m) ?_
  · intro z hz
    unfold besselNormalizedNegKDerivArgument besselNormalizedKArgument
    rw [deriv_besselModelK_order_succ_natCast m hz, Nat.cast_succ, Complex.ofReal_natCast]
    ring
  · simpa only [Nat.cast_succ] using besselNormalizedKArgument_remainder_natCast (m + 1)

/-- The uniform negative argument derivative remainder is the sole scalar
input still needed for (34) at an integer order. -/
theorem besselZeroUniformExpansion_natCast_of_derivative (m : ℕ)
    (hDeriv : ∃ C > 0, ∀ z ∈ kHankelDomain,
      ‖besselNormalizedNegKDerivArgument (m : ℝ) z - besselHankelDerivativePolynomial (m : ℝ) z⁻¹‖ ≤
        C * ‖z⁻¹‖ ^ 5) : BesselZeroUniformExpansion (m : ℝ) := by
  have ha : -1 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨R₁, C₁, _, hC₁, h₁⟩ := exists_besselNormalizedIArgument_central_bound_all ha
  obtain ⟨R₂, C₂, _, _, h₂⟩ := exists_besselNormalizedIDerivArgument_central_bound ha
  obtain ⟨C₃, _, h₃⟩ := besselNormalizedKArgument_remainder_natCast m
  obtain ⟨C₄, _, h₄⟩ := hDeriv
  let R := max 2 (max R₁ R₂)
  let C := max (max C₁ C₂) (max C₃ C₄)
  have hR : 0 < R := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hC : 0 < C := hC₁.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine besselZeroUniformExpansion_of_scalar (besselScalarUniformExpansion_of_sector_bounds ha hR hC ?_ ?_ ?_ ?_)
  · intro z hRz hz
    have h : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    exact (h₁ z hz (h.trans hRz)).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · intro z hRz hz
    have h : R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    exact (h₂ z hz (h.trans hRz)).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  · intro z hRz hz
    have hzD : z ∈ kHankelDomain := ⟨(by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left _ _).trans hRz), hz⟩
    exact (h₃ z hzD).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · intro z hRz hz
    have hzD : z ∈ kHankelDomain := ⟨(by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left _ _).trans hRz), hz⟩
    exact (h₄ z hzD).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

/-- The full normalization (34) for every admissible real order. -/
theorem besselZeroUniformExpansion_all {a : ℝ} (ha : -1 < a) : BesselZeroUniformExpansion a := by
  by_cases h : isNonnegativeInteger a
  · obtain ⟨m, rfl⟩ := h
    exact besselZeroUniformExpansion_natCast_of_derivative m
      (besselNormalizedNegKDerivArgument_remainder_natCast m)
  · exact besselZeroUniformExpansion_noninteger ha (sine_ne_zero_rotation ha h)

end PainleveOrthogonalSymplectic
