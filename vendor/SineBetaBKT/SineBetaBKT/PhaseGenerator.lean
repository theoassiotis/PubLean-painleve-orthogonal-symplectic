module

public import SineBetaBKT.AmplitudeExtension
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! From the finite-time Itô expectation equation and the Qu–Valkó time shift
to the Fourier moment hierarchy (8). -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.Fourier

open Complex Filter MeasureTheory Set
open scoped Topology

/-- The nth Fourier character of the real phase, for both signs of n. -/
noncomputable def phaseCharacter (n : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (I * (n : ℂ) * (θ : ℂ))

@[simp] theorem norm_phaseCharacter (n : ℤ) (θ : ℝ) : ‖phaseCharacter n θ‖ = 1 := by
  simp [phaseCharacter, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem continuous_phaseCharacter (n : ℤ) : Continuous (phaseCharacter n) := by
  unfold phaseCharacter
  fun_prop

@[simp] theorem phaseCharacter_zero (θ : ℝ) : phaseCharacter 0 θ = 1 := by
  simp [phaseCharacter]

theorem phaseCharacter_nat (n : ℕ) (θ : ℝ) : phaseCharacter (n : ℤ) θ = phase θ ^ n := by
  simpa only [phaseCharacter, Int.cast_natCast] using (phase_pow_eq_exp θ n).symm

theorem phaseCharacter_add (n m : ℤ) (θ : ℝ) :
    phaseCharacter (n + m) θ = phaseCharacter n θ * phaseCharacter m θ := by
  simp only [phaseCharacter, Int.cast_add, ← Complex.exp_add]
  congr 1
  ring

theorem phaseCharacter_add_one (n : ℤ) (θ : ℝ) :
    phaseCharacter (n + 1) θ =
      phaseCharacter n θ * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
  have h : phaseCharacter 1 θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [phaseCharacter, Int.cast_one, mul_one, mul_comm I, Complex.exp_ofReal_mul_I]
  rw [phaseCharacter_add, h]

theorem phaseCharacter_sub_one (n : ℤ) (θ : ℝ) :
    phaseCharacter (n - 1) θ =
      phaseCharacter n θ * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I) := by
  rw [sub_eq_add_neg, phaseCharacter_add]
  have h : phaseCharacter (-1) θ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    unfold phaseCharacter
    rw [show I * ((-1 : ℤ) : ℂ) * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul,
      ← sub_eq_add_neg]
  rw [h]

/-- Moments of the one-time phase distribution. -/
noncomputable def phaseMoments (ν : ℝ → Measure ℝ) (x : ℝ) (n : ℤ) : ℂ :=
  ∫ θ, phaseCharacter n θ ∂ν x

theorem integrable_phaseCharacter (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℤ) :
    Integrable (phaseCharacter n) μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono' (continuous_phaseCharacter n).aestronglyMeasurable
    (ae_of_all μ (fun θ => by simp))

theorem phaseMoments_zero {ν : ℝ → Measure ℝ} {x : ℝ} (hν : IsProbabilityMeasure (ν x)) :
    phaseMoments ν x 0 = 1 := by
  let _ : IsProbabilityMeasure (ν x) := hν
  simp [phaseMoments]

theorem norm_phaseMoments_le_one {ν : ℝ → Measure ℝ} {x : ℝ}
    (hν : IsProbabilityMeasure (ν x)) (n : ℤ) : ‖phaseMoments ν x n‖ ≤ 1 := by
  let _ : IsProbabilityMeasure (ν x) := hν
  exact (norm_integral_le_integral_norm _).trans_eq (by simp)

theorem hasPhaseMarginals_phaseMoments {ν : ℝ → Measure ℝ}
    (hν : ∀ x, 0 < x → IsProbabilityMeasure (ν x)) : HasPhaseMarginals (phaseMoments ν) := by
  intro x hx
  exact ⟨ν x, hν x hx, fun n => by simp only [phaseMoments, phaseCharacter_nat]⟩

/-- The two noise coefficients in the finite-interval phase equation have total variance
2(1−cos θ). -/
theorem phase_diffusion_sq (θ : ℝ) :
    (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 * (1 - Real.cos θ) := by
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The generator of the source phase SDE at terminal time u=0, applied to a character. -/
noncomputable def phaseItoGenerator (a x : ℝ) (n : ℤ) (θ : ℝ) : ℂ :=
  ((a * x / 2 - a * Real.sin θ : ℝ) : ℂ) * (I * (n : ℂ) * phaseCharacter n θ) +
    ((1 - Real.cos θ : ℝ) : ℂ) * (-(n : ℂ) ^ 2 * phaseCharacter n θ)

theorem phaseItoGenerator_eq_momentSlope {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (n : ℤ) (θ : ℝ) :
    phaseItoGenerator a x n θ =
      ((a * x / 2 : ℝ) : ℂ) * momentSlope a x (fun k => phaseCharacter k θ) n := by
  simp only [phaseItoGenerator, momentSlope, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    B_apply, phaseCharacter_sub_one, phaseCharacter_add_one, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  change _ = (a : ℂ) * (x : ℂ) / 2 *
    (I * ((n : ℂ) * phaseCharacter n θ) + (x : ℂ)⁻¹ *
      (-(decay a : ℂ) * (n : ℂ) ^ 2 * phaseCharacter n θ +
        lower a n * _ + upper a n * _))
  simp only [decay, lower, upper, Complex.ofReal_div, Complex.ofReal_ofNat]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp [ha', hx']
  ring

private theorem integral_phaseItoGenerator {ν : ℝ → Measure ℝ} {a x : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hν : IsProbabilityMeasure (ν x)) (n : ℤ) :
    (∫ θ, phaseItoGenerator a x n θ ∂ν x) =
      ((a * x / 2 : ℝ) : ℂ) * momentSlope a x (phaseMoments ν x) n := by
  let _ : IsProbabilityMeasure (ν x) := hν
  simp_rw [phaseItoGenerator_eq_momentSlope ha hx, integral_const_mul]
  simp only [momentSlope, Pi.add_apply, Pi.smul_apply, smul_eq_mul, B_apply]
  change _ =
    ((a * x / 2 : ℝ) : ℂ) * (I * ((n : ℂ) * phaseMoments ν x n) + (x : ℂ)⁻¹ *
      (-(decay a : ℂ) * (n : ℂ) ^ 2 * phaseMoments ν x n +
        lower a n * phaseMoments ν x (n - 1) + upper a n * phaseMoments ν x (n + 1)))
  change ((a * x / 2 : ℝ) : ℂ) * (∫ θ, I * ((n : ℂ) * phaseCharacter n θ) + (x : ℂ)⁻¹ *
      (-(decay a : ℂ) * (n : ℂ) ^ 2 * phaseCharacter n θ +
        lower a n * phaseCharacter (n - 1) θ + upper a n * phaseCharacter (n + 1) θ) ∂ν x) = _
  have hi := integrable_phaseCharacter (ν x)
  have h₀ := (hi n).const_mul (-(decay a : ℂ) * (n : ℂ) ^ 2)
  have h₁ := (hi (n - 1)).const_mul (lower a n)
  have h₂ := (hi (n + 1)).const_mul (upper a n)
  have h₀₁ : Integrable (fun θ => -(decay a : ℂ) * (n : ℂ) ^ 2 * phaseCharacter n θ +
      lower a n * phaseCharacter (n - 1) θ) (ν x) := h₀.add h₁
  have h₃ : Integrable (fun θ => (x : ℂ)⁻¹ * (-(decay a : ℂ) * (n : ℂ) ^ 2 *
        phaseCharacter n θ + lower a n * phaseCharacter (n - 1) θ +
        upper a n * phaseCharacter (n + 1) θ)) (ν x) := (h₀₁.add h₂).const_mul _
  rw [integral_add (((hi n).const_mul (n : ℂ)).const_mul I) h₃]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_add h₀₁ h₂,
    integral_add h₀ h₁, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- The terminal Itô expectation equation in source time, with the marginal time shift
u ↦ x exp(a u/2) already applied. -/
def HasPhaseItoExpectationEquation (a : ℝ) (ν : ℝ → Measure ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ n : ℤ,
    HasDerivAt (fun u => phaseMoments ν (x * Real.exp (a * u / 2)) n)
      (∫ θ, phaseItoGenerator a x n θ ∂ν x) 0

/-- Inverting the time change in the Itô expectation equation gives the source hierarchy. -/
theorem hasMomentHierarchy_phaseMoments {a : ℝ} (ha : 0 < a) {ν : ℝ → Measure ℝ}
    (hν : ∀ x, 0 < x → IsProbabilityMeasure (ν x))
    (hIto : HasPhaseItoExpectationEquation a ν) : HasMomentHierarchy a (phaseMoments ν) := by
  intro x hx n
  let T : ℝ → ℝ := fun y => (2 / a) * Real.log (y / x)
  have hT : T x = 0 := by simp [T, div_self hx.ne']
  have hD : HasDerivAt T (2 / (a * x)) x := by
    have hdiv : HasDerivAt (fun y : ℝ => y / x) (1 / x) x :=
      (hasDerivAt_id x).div_const x
    have hlog := (Real.hasDerivAt_log (show (1 : ℝ) ≠ 0 by norm_num)).comp_of_eq x hdiv
      (by simp [hx.ne'])
    convert hlog.const_mul
      (2 / a) using 1
    · rfl
    · simp
      ring
  have h := (hIto x hx n).scomp_of_eq x hD hT.symm
  have hcoef : (2 / (a * x)) • (∫ θ, phaseItoGenerator a x n θ ∂ν x) =
      momentSlope a x (phaseMoments ν x) n := by
    rw [integral_phaseItoGenerator ha hx (hν x hx), Complex.real_smul]
    push_cast
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp [ha', hx']
  rw [hcoef] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  have harg : a * T y / 2 = Real.log (y / x) := by dsimp [T]; field_simp [ha.ne']
  have heq : x * Real.exp (a * T y / 2) = y := by
    rw [harg, Real.exp_log (div_pos hy hx)]
    field_simp [hx.ne']
  exact congrArg (fun t => phaseMoments ν t n) heq.symm

end SineBetaBKT.Fourier
