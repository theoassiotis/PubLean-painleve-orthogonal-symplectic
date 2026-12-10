module

public import SineBetaBKT.EntranceWeights
public import SineBetaBKT.FourierSeries
public import SineBetaBKT.PhasePalmPrimitive
public import SineBetaBKT.QuValkoAdapters
public import Mathlib.Analysis.Fourier.AddCircle

/-! Pointwise and expectation Fourier identities for the normalized angular
Palm weight. These do not identify this weight with the Palm law. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal SineBetaBKT.PhaseRestartScalarUniqueness
open scoped NNReal ENNReal Topology BigOperators ComplexConjugate

namespace SineBetaBKT.PhasePalmFourier
open SineBetaBKT.Fourier

/-- Continuity of the actual source angular kernel on the whole positive real
parameter range, including the cusps at its zeros. -/
theorem continuous_real_kernel {a : ℝ} (ha : 0 < a) :
    Continuous (entranceWeightKernel (a:ℂ)) := by
  have h : Continuous (fun y => ((entranceWeightBase y^(2*a):ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_entranceWeightBase.rpow_const (fun _ => Or.inr (by positivity)))
  exact h.congr fun y => (entranceWeightKernel_ofReal ha y).symm

theorem continuous_real_fourier_kernel {a : ℝ} (ha : 0 < a) (n : ℤ) :
    Continuous (entranceFourierKernel (a:ℂ) n) := by
  change Continuous (fun y => entranceWeightKernel (a:ℂ) y*Complex.exp (-Complex.I*(n:ℂ)*(y:ℂ)))
  exact (continuous_real_kernel ha).mul (by fun_prop)

/-- The actual integral coefficients satisfy the recurrence for every a>0. -/
theorem real_coefficient_recurrence {a : ℝ} (ha : 0 < a) (n : ℤ) :
    ((n:ℂ)+(a:ℂ)+1)*entranceFourierWeight (a:ℂ) (n+1) =
      ((n:ℂ)-(a:ℂ))*entranceFourierWeight (a:ℂ) n := by
  have hπ : 0 < 2*Real.pi := by positivity
  let H : ℝ → ℂ := fun y => (1-Complex.exp (-Complex.I*(y:ℂ)))*entranceFourierKernel (a:ℂ) n y
  have hcontH : Continuous H := (by fun_prop : Continuous (fun y : ℝ => 1-Complex.exp (-Complex.I*(y:ℂ)))).mul
    (continuous_real_fourier_kernel ha n)
  have hcontD : Continuous (fun y : ℝ => Complex.I*
      (((a:ℂ)-(n:ℂ))*entranceFourierKernel (a:ℂ) n y+
        ((a:ℂ)+(n:ℂ)+1)*entranceFourierKernel (a:ℂ) (n+1) y)) :=
    continuous_const.mul ((continuous_const.mul (continuous_real_fourier_kernel ha n)).add
      (continuous_const.mul (continuous_real_fourier_kernel ha (n+1))))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hπ.le hcontH.continuousOn
    (fun y hy => hasDerivAt_entrance_recurrence_primitive (a:ℂ) n hy)
    (hcontD.intervalIntegrable 0 (2*Real.pi))
  have hH0 : H 0 = 0 := by simp [H, entranceFourierKernel, entranceWeightKernel_zero]
  have hH2 : H (2*Real.pi) = 0 := by simp [H, entranceFourierKernel, entranceWeightKernel_two_pi]
  rw [hH2,hH0,sub_self] at hFTC
  have hin := (continuous_real_fourier_kernel ha n).intervalIntegrable (μ := volume) 0 (2*Real.pi)
  have hin1 := (continuous_real_fourier_kernel ha (n+1)).intervalIntegrable (μ := volume) 0 (2*Real.pi)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hin.const_mul _) (hin1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
  have hrel := (mul_eq_zero.mp hFTC).resolve_left Complex.I_ne_zero
  simp only [entranceFourierWeight, ← intervalIntegral.integral_of_le hπ.le]
  linear_combination (((2*Real.pi:ℝ):ℂ)⁻¹)*hrel

/-- Identification with the Pochhammer-product weights uses no Gamma integral. -/
theorem coefficient_nat {a : ℝ} (ha : 0 < a) (n : ℕ) :
    entranceFourierWeight (a:ℂ) (n:ℤ) = entranceFourierWeight (a:ℂ) 0*(fourierWeight a n:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := real_coefficient_recurrence ha (n:ℤ)
    have hn : (n:ℂ)+(a:ℂ)+1 ≠ 0 := by
      have hp : (0:ℝ) < (n:ℝ)+a+1 := by positivity
      exact_mod_cast hp.ne'
    rw [Nat.cast_add, Nat.cast_one, fourierWeight_succ]
    rw [ih] at hr
    push_cast at hr ⊢
    rw [show (n:ℂ)+1+(a:ℂ) = (n:ℂ)+(a:ℂ)+1 by ring]
    field_simp [hn]
    linear_combination hr

theorem coefficient_neg {a : ℝ} (ha : 0 < a) (n : ℤ) :
    entranceFourierWeight (a:ℂ) (-n) = conj (entranceFourierWeight (a:ℂ) n) := by
  simp only [entranceFourierWeight, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    simp only [entranceFourierKernel, entranceWeightKernel_ofReal ha, map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, map_intCast]
    congr 2
    push_cast
    ring

theorem summable_coefficient {a : ℝ} (ha : 0 < a) : Summable (entranceFourierWeight (a:ℂ)) := by
  apply Summable.of_norm
  apply summable_int_iff_summable_nat_and_neg.2
  have hpos : Summable (fun n : ℕ => ‖entranceFourierWeight (a:ℂ) (n:ℤ)‖) := by
    simpa only [coefficient_nat ha, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      (summable_abs_fourierWeight ha).mul_left ‖entranceFourierWeight (a:ℂ) 0‖
  exact ⟨hpos, by simpa only [coefficient_neg ha, Complex.norm_conj] using hpos⟩

theorem kernel_periodic (a : ℂ) : Function.Periodic (entranceWeightKernel a) (2*Real.pi) := by
  intro y
  have hb : entranceWeightBase (y+2*Real.pi) = entranceWeightBase y := by
    change |Real.sin ((y+2*Real.pi)/2)| = |Real.sin (y/2)|
    rw [show (y+2*Real.pi)/2 = y/2+Real.pi by ring, Real.sin_add_pi, abs_neg]
  simp only [entranceWeightKernel, hb]

local instance period_pos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def circleKernel (a : ℝ) (ha : 0 < a) : C(AddCircle (2*Real.pi), ℂ) :=
  ⟨(kernel_periodic (a:ℂ)).lift, (continuous_real_kernel ha).quotient_lift _⟩

theorem circleKernel_coe (a : ℝ) (ha : 0 < a) (y : ℝ) :
    circleKernel a ha (y : AddCircle (2*Real.pi)) = entranceWeightKernel (a:ℂ) y :=
  show (kernel_periodic (a:ℂ)).lift (y:AddCircle (2*Real.pi)) = _ from
    Function.Periodic.lift_coe _ y

theorem fourier_coe_eq_character (n : ℤ) (y : ℝ) :
    fourier (T := 2*Real.pi) n (y : AddCircle (2*Real.pi)) = phaseCharacter n y := by
  rw [fourier_coe_apply]
  unfold phaseCharacter
  congr 1
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

theorem circle_coefficient {a : ℝ} (ha : 0 < a) (n : ℤ) :
    fourierCoeff (circleKernel a ha) n = entranceFourierWeight (a:ℂ) n := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0]
  simp only [zero_add, circleKernel_coe, fourier_coe_eq_character, smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  change ((1/(2*Real.pi):ℝ):ℂ)*(∫ y in Ioc 0 (2*Real.pi), phaseCharacter (-n) y*entranceWeightKernel (a:ℂ) y) = _
  simp only [entranceFourierWeight, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    have hp : phaseCharacter (-n) y = Complex.exp (-Complex.I*(n:ℂ)*(y:ℂ)) := by
      unfold phaseCharacter
      push_cast
      congr 1
      ring
    change phaseCharacter (-n) y*entranceWeightKernel (a:ℂ) y =
      entranceWeightKernel (a:ℂ) y*Complex.exp (-Complex.I*(n:ℂ)*(y:ℂ))
    rw [hp]
    exact mul_comm _ _

/-- Absolute Fourier reconstruction of the actual angular entrance kernel. -/
theorem kernel_hasSum {a : ℝ} (ha : 0 < a) (y : ℝ) :
    HasSum (fun n : ℤ => entranceFourierWeight (a:ℂ) n*phaseCharacter n y)
      (entranceWeightKernel (a:ℂ) y) := by
  have hc : Summable (fourierCoeff (circleKernel a ha)) :=
    (summable_coefficient ha).congr fun n => (circle_coefficient ha n).symm
  simpa only [circle_coefficient ha, fourier_coe_eq_character, smul_eq_mul, circleKernel_coe] using
    has_pointwise_sum_fourier_series_of_summable hc (y : AddCircle (2*Real.pi))

def angularMean (a : ℝ) : ℝ := (entranceFourierWeight (a:ℂ) 0).re

theorem angularMean_pos {a : ℝ} (ha : 0 < a) : 0 < angularMean a :=
  entranceFourierWeight_zero_re_pos ha

theorem coefficient_zero_eq {a : ℝ} (ha : 0 < a) :
    entranceFourierWeight (a:ℂ) 0 = (angularMean a:ℂ) := by
  unfold angularMean
  rw [entranceFourierWeight_zero_ofReal_eq ha]
  rfl

theorem phaseCharacter_neg (n : ℤ) (y : ℝ) : phaseCharacter (-n) y = conj (phaseCharacter n y) := by
  simp only [phaseCharacter, Int.cast_neg, ← Complex.exp_conj, map_mul,
    Complex.conj_I, map_intCast, Complex.conj_ofReal]
  congr 1
  ring

/-- The real angular kernel splits into the exact positive-mode series with
factor two. -/
theorem kernel_eq_fourierSeries {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (entranceWeightKernel (a:ℂ) y).re =
      angularMean a*(1+fourierSeries a (fun n => phaseCharacter n y)) := by
  let f := fun n : ℤ => (entranceFourierWeight (a:ℂ) n*phaseCharacter n y).re
  have hs : HasSum f (entranceWeightKernel (a:ℂ) y).re := Complex.reCLM.hasSum (kernel_hasSum ha y)
  have heven : f.Even := fun n => by
    change (entranceFourierWeight (a:ℂ) (-n)*phaseCharacter (-n) y).re = _
    rw [coefficient_neg ha, phaseCharacter_neg, ← map_mul, Complex.conj_re]
  have hsum := tsum_int_eq_zero_add_two_mul_tsum_pnat heven hs.summable
  rw [hs.tsum_eq] at hsum
  have hp := tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n:ℤ))
  rw [hp] at hsum
  simp only [nsmul_eq_mul] at hsum
  have hnat (n : ℕ) : f (n:ℤ) = angularMean a*fourierWeight a n*(phaseCharacter (n:ℤ) y).re := by
    change (entranceFourierWeight (a:ℂ) (n:ℤ)*phaseCharacter (n:ℤ) y).re = _
    rw [coefficient_nat ha, coefficient_zero_eq ha]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
  have hz : f 0 = angularMean a := by simpa using hnat 0
  rw [hz] at hsum
  simp_rw [hnat] at hsum
  rw [show (fun n : ℕ => angularMean a*fourierWeight a (n+1)*(phaseCharacter (↑(n+1):ℤ) y).re) =
      (fun n : ℕ => angularMean a*(fourierWeight a (n+1)*(phaseCharacter (↑(n+1):ℤ) y).re)) by funext n; ring,
    tsum_mul_left] at hsum
  change _ = angularMean a*(1+2*∑' n : ℕ, fourierWeight a (n+1)*(phaseCharacter (↑(n+1):ℤ) y).re)
  rw [hsum]
  push_cast
  ring

/-- The cosine weight differs from the sine-base weight by the constant 2^a. -/
theorem cosine_weight_eq {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (1-Real.cos y)^a = (2:ℝ)^a*(entranceWeightKernel (a:ℂ) y).re := by
  rw [entranceWeightKernel_ofReal ha, Complex.ofReal_re]
  have hb : 1-Real.cos y = 2*(entranceWeightBase y)^2 := by
    have h := Real.cos_two_mul' (y/2)
    rw [show 2*(y/2) = y by ring] at h
    dsimp [entranceWeightBase]
    rw [sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (y/2)]
  rw [hb, Real.mul_rpow (by norm_num) (sq_nonneg _)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (entranceWeightBase_nonneg y)]
  norm_num

/-- The exact mean over one period of the unnormalized cosine weight. -/
def cosineMean (a : ℝ) : ℝ := (2*Real.pi)⁻¹*∫ y in Ioc 0 (2*Real.pi), (1-Real.cos y)^a

theorem cosineMean_eq {a : ℝ} (ha : 0 < a) : cosineMean a = (2:ℝ)^a*angularMean a := by
  unfold cosineMean angularMean
  rw [entranceFourierWeight_zero_ofReal_eq ha, Complex.ofReal_re]
  simp_rw [cosine_weight_eq ha, entranceWeightKernel_ofReal ha, Complex.ofReal_re]
  rw [integral_const_mul]
  ring

theorem cosineMean_pos {a : ℝ} (ha : 0 < a) : 0 < cosineMean a := by
  rw [cosineMean_eq ha]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (angularMean_pos ha)

/-- Pointwise Fourier identity with the source's real factor-two convention. -/
theorem normalized_weight_eq {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (1-Real.cos y)^a/cosineMean a = 1+fourierSeries a (fun n => phaseCharacter n y) := by
  rw [cosine_weight_eq ha, cosineMean_eq ha, kernel_eq_fourierSeries ha]
  have h2 : (2:ℝ)^a ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hm := (angularMean_pos ha).ne'
  field_simp

/-- Absolute coefficient summability justifies exchanging the real source
Fourier series and expectation under any measurable angular random variable. -/
theorem integral_fourierSeries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) (Z : Ω → ℝ) (hZ : Measurable Z) :
    (∫ w, fourierSeries a (fun n => phaseCharacter n (Z w)) ∂μ) =
      fourierSeries a (fun n => ∫ w, phaseCharacter n (Z w) ∂μ) := by
  let F := fun (n : ℕ) w => fourierWeight a (n+1)*(phaseCharacter (↑(n+1):ℤ) (Z w)).re
  have hm n : AEStronglyMeasurable (F n) μ := by
    change AEStronglyMeasurable (fun w => fourierWeight a (n+1)*(phaseCharacter (↑(n+1):ℤ) (Z w)).re) μ
    exact (measurable_const.mul (Complex.measurable_re.comp
      ((continuous_phaseCharacter (↑(n+1):ℤ)).measurable.comp hZ))).aestronglyMeasurable
  have hb n w : ‖F n w‖ ≤ |fourierWeight a (n+1)| := by
    change ‖fourierWeight a (n+1)*(phaseCharacter (↑(n+1):ℤ) (Z w)).re‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (fourierWeight a (n+1))]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq (norm_phaseCharacter _ _)) (abs_nonneg _)).trans_eq (mul_one _)
  have hi n : Integrable (F n) μ := (integrable_const |fourierWeight a (n+1)|).mono' (hm n) (ae_of_all _ fun w => hb n w)
  have hsum : Summable (fun n => ∫ w, ‖F n w‖ ∂μ) :=
    (summable_abs_fourierWeight_succ ha).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => by simpa using integral_mono (hi n).norm (integrable_const |fourierWeight a (n+1)|) (fun w => hb n w))
  have hx := integral_tsum_of_summable_integral_norm hi hsum
  have hchar n : Integrable (fun w => phaseCharacter n (Z w)) μ :=
    (integrable_const (1:ℝ)).mono' ((continuous_phaseCharacter n).measurable.comp hZ).aestronglyMeasurable
      (ae_of_all _ fun w => le_of_eq (norm_phaseCharacter _ _))
  change (∫ w, 2*∑' n, F n w ∂μ) = 2*∑' n : ℕ, fourierWeight a (n+1)*(∫ w, phaseCharacter (↑(n+1):ℤ) (Z w) ∂μ).re
  rw [integral_const_mul, ← hx]
  congr 1
  apply tsum_congr
  intro n
  change (∫ w, fourierWeight a (n+1)*(phaseCharacter (↑(n+1):ℤ) (Z w)).re ∂μ) = _
  rw [integral_const_mul]
  congr 1
  exact integral_re (hchar _)

/-- The normalized angular weight has expectation one plus the source series
of actual character expectations. This assertion contains no Palm-law claim. -/
theorem integral_normalized_weight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) (Z : Ω → ℝ) (hZ : Measurable Z) :
    (∫ w, (1-Real.cos (Z w))^a/cosineMean a ∂μ) =
      1+fourierSeries a (fun n => ∫ w, phaseCharacter n (Z w) ∂μ) := by
  have hc : Continuous (fun y : ℝ => (1-Real.cos y)^a) :=
    (Real.continuous_rpow_const ha.le).comp (continuous_const.sub Real.continuous_cos)
  have hi : Integrable (fun w => (1-Real.cos (Z w))^a/cosineMean a) μ := by
    apply ((integrable_const ((2:ℝ)^a)).mono' (hc.measurable.comp hZ).aestronglyMeasurable _).div_const
    exact ae_of_all _ fun w => by
      change ‖(1-Real.cos (Z w))^a‖ ≤ (2:ℝ)^a
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [Real.cos_le_one (Z w)]) _)]
      exact Real.rpow_le_rpow (by linarith [Real.cos_le_one (Z w)])
        (by linarith [Real.neg_one_le_cos (Z w)]) ha.le
  have hF : Integrable (fun w => fourierSeries a (fun n => phaseCharacter n (Z w))) μ :=
    (hi.sub (integrable_const 1)).congr (ae_of_all _ fun w => by
      change (1-Real.cos (Z w))^a/cosineMean a-1 = _
      rw [normalized_weight_eq ha]
      ring)
  rw [integral_congr_ae (ae_of_all _ fun w => normalized_weight_eq ha (Z w)),
    integral_add (integrable_const 1) hF, integral_const, integral_fourierSeries ha Z hZ]
  simp

theorem integral_cosine_weight_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) (Z : Ω → ℝ) (hZ : Measurable Z) :
    (∫ w, (1-Real.cos (Z w))^a ∂μ) =
      cosineMean a*(1+fourierSeries a (fun n => ∫ w, phaseCharacter n (Z w) ∂μ)) := by
  have h := integral_normalized_weight (μ := μ) ha Z hZ
  rw [integral_div] at h
  exact (div_eq_iff (cosineMean_pos ha).ne').1 h |>.trans (mul_comm _ _)

/-- Angular Fourier reconstruction for a one-time phase law. -/
theorem integral_weight_phaseMoments {ν : ℝ → Measure ℝ} {a x : ℝ}
    [IsProbabilityMeasure (ν x)] (ha : 0 < a) :
    (∫ θ, (1-Real.cos θ)^a/cosineMean a ∂ν x) =
      1+fourierSeries a (phaseMoments ν x) := by
  change (∫ θ, (1-Real.cos θ)^a/cosineMean a ∂ν x) =
    1+fourierSeries a (fun n => ∫ θ, phaseCharacter n θ ∂ν x)
  exact integral_normalized_weight (μ := ν x) ha id measurable_id

/-- Identification of the continuous physical raw pair density with the
normalized one-time angular expectation from the Qu–Valkó Palm law. -/
def HasQuValkoPalmWeightDensity (ν : ℝ → ℝ → Measure ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (P : Measure Configuration), IsSineBeta (2*a) P →
    ∀ (ρ : ℝ × ℝ → ℝ), IsContinuousFactorialTwoPoint P ρ → ∀ x : ℝ, 0 < x →
      rawPairDensity (2*Real.pi) ρ (0,x) = ((2*Real.pi)^2)⁻¹*
        (∫ θ, (1-Real.cos θ)^a/cosineMean a ∂ν a x)

/-- Absolute Fourier reconstruction derives the raw series from the physical
Palm-density identification. -/
theorem hasQuValkoRawSeries_of_weight_density {ν : ℝ → ℝ → Measure ℝ}
    (hprob : ∀ a : ℝ, 0 < a → ∀ x : ℝ, 0 < x → IsProbabilityMeasure (ν a x))
    (hPalm : HasQuValkoPalmWeightDensity ν) : HasQuValkoRawSeries ν := by
  intro a ha P hP ρ hρ x hx
  let : IsProbabilityMeasure (ν a x) := hprob a ha x hx
  rw [hPalm a ha P hP ρ hρ x hx, integral_weight_phaseMoments ha]

/-- Exact Fourier form of the source primitive increment identity. This is a
phase-SDE assertion, separate from any point-counting interpretation. -/
theorem source_primitive_fourier_increment
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w-B j s w) (borel ℝ)) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun w => B i t w-B i s w) (fun w => B j t w-B j s w) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => (B i t w-B i s w, B j t w-B j s w)) inferInstance) (ℱ s) P)
    (a x : ℝ) (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (heq : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ 1 → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)) =
      ∑ j, scalarSourceIto B hB ℱ hBa hind Y hYa hYc j t w)
    (ha : 0 < a) (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ 1) :
    Integrable (fun w => PhasePalmPrimitive.primitive a 0 (Y t w)-PhasePalmPrimitive.primitive a 0 (Y s w)) P ∧
    (∫ w, PhasePalmPrimitive.primitive a 0 (Y t w)-PhasePalmPrimitive.primitive a 0 (Y s w) ∂P) =
      ∫ r in Ioc (s:ℝ) (t:ℝ), (a*x/2*Real.exp (a*(r-1)/2))*
        (cosineMean a*(1+fourierSeries a (fun n => ∫ w, phaseCharacter n (Y r.toNNReal w) ∂P))) := by
  have h := PhasePalmPrimitive.palm_expected_increment_between B hB ℱ hBa hind hcross hjoint
    a x Y hYa hYc heq ha s t hst ht
  refine ⟨h.1, h.2.trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change (a*x/2*Real.exp (a*(r-1)/2))*(∫ w, PhasePalmPrimitive.density a 0 (Y r.toNNReal w) ∂P) = _
  congr 1
  change (∫ w, (1-Real.cos (Y r.toNNReal w)+0)^a ∂P) = _
  simp only [add_zero]
  exact integral_cosine_weight_eq ha _ ((hYa _).mono (ℱ.le _)).measurable

end SineBetaBKT.PhasePalmFourier
