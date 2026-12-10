import BaileyKeating.CompactSymplectic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# The actual symplectic moments of moments

Equation (2) of arXiv:1910.12576v2. Angles are represented on the circle of
length `2π`, with probability Haar measure. The interval-normalization theorem
below identifies the inner integral with the paper's `(2π)⁻¹ ∫₀²π`.
-/

noncomputable section

namespace BaileyKeating.Analytic

open MeasureTheory
open scoped Real ComplexConjugate

instance twoPi_pos : Fact (0 < (2 * π : ℝ)) := ⟨by positivity⟩

abbrev Angle := AddCircle (2 * π)
def angleHaar : Measure Angle := AddCircle.haarAddCircle

instance : IsProbabilityMeasure angleHaar := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

instance : Measure.IsAddHaarMeasure angleHaar :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

def phase (θ : Angle) : ℂ := fourier 1 θ

@[fun_prop] theorem continuous_phase : Continuous phase := (fourier 1).continuous

@[simp] theorem norm_phase (θ : Angle) : ‖phase θ‖ = 1 := Circle.norm_coe _

/-- The determinant `det(I-zg)` from equation (1). -/
def charDet {N : ℕ} (g : Sp N) (z : ℂ) : ℂ := (1 - z • spMatrix g).det

/-- The characteristic polynomial on the unit circle, with `e^{-iθ}`. -/
def characteristic {N : ℕ} (g : Sp N) (θ : Angle) : ℂ := charDet g (conj (phase θ))

theorem continuous_charDet (N : ℕ) :
    Continuous (fun p : Sp N × ℂ => charDet p.1 p.2) := by
  exact (continuous_const.sub
    (continuous_snd.smul ((continuous_spMatrix N).comp continuous_fst))).matrix_det

theorem continuous_characteristic (N : ℕ) :
    Continuous (fun p : Sp N × Angle => characteristic p.1 p.2) := by
  exact (continuous_charDet N).comp
    (continuous_fst.prodMk (continuous_phase.comp continuous_snd).star)

def angularIntegrand {N : ℕ} (β : ℕ) (g : Sp N) (θ : Angle) : ℝ :=
  ‖characteristic g θ‖ ^ (2 * β)

theorem continuous_angularIntegrand (N β : ℕ) :
    Continuous (fun p : Sp N × Angle => angularIntegrand β p.1 p.2) :=
  (continuous_characteristic N).norm.pow _

theorem angularIntegrand_integrable {N : ℕ} (β : ℕ) (g : Sp N) :
    Integrable (angularIntegrand β g) angleHaar :=
  ((continuous_angularIntegrand N β).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def angularMoment {N : ℕ} (β : ℕ) (g : Sp N) : ℝ :=
  ∫ θ, angularIntegrand β g θ ∂angleHaar

theorem continuous_angularMoment (N β : ℕ) :
    Continuous (angularMoment β : Sp N → ℝ) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := angleHaar) (f := fun g : Sp N => angularIntegrand β g)
    (continuous_angularIntegrand N β) isCompact_univ
  change Continuous (fun g : Sp N => ∫ θ, angularIntegrand β g θ ∂angleHaar)
  simpa only [Measure.restrict_univ] using hc

theorem angularMoment_nonneg {N : ℕ} (β : ℕ) (g : Sp N) : 0 ≤ angularMoment β g :=
  integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _

/-- The actual Haar moment in equation (2), not a count defined to be that moment. -/
def momentSp (N k β : ℕ) : ℝ := ∫ g : Sp N, angularMoment β g ^ k ∂spHaar N

theorem momentSp_integrable (N k β : ℕ) :
    Integrable (fun g : Sp N => angularMoment β g ^ k) (spHaar N) :=
  ((continuous_angularMoment N β).pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem momentSp_nonneg (N k β : ℕ) : 0 ≤ momentSp N k β :=
  integral_nonneg fun g => pow_nonneg (angularMoment_nonneg β g) k

@[simp] theorem momentSp_zero_order (N β : ℕ) : momentSp N 0 β = 1 := by
  simp [momentSp]

@[simp] theorem momentSp_zero_exponent (N k : ℕ) : momentSp N k 0 = 1 := by
  simp [momentSp, angularMoment, angularIntegrand]

def torusHaar (k : ℕ) : Measure (Fin k → Angle) := Measure.pi fun _ => angleHaar

instance (k : ℕ) : IsProbabilityMeasure (torusHaar k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin k => angleHaar))

def jointIntegrand {N k : ℕ} (β : ℕ) (g : Sp N) (θ : Fin k → Angle) : ℝ :=
  ∏ i, angularIntegrand β g (θ i)

theorem continuous_jointIntegrand (N k β : ℕ) :
    Continuous (fun p : Sp N × (Fin k → Angle) => jointIntegrand β p.1 p.2) := by
  unfold jointIntegrand
  apply continuous_finset_prod
  intro i _
  unfold angularIntegrand characteristic charDet
  fun_prop

theorem angularMoment_pow {N : ℕ} (k β : ℕ) (g : Sp N) :
    angularMoment β g ^ k = ∫ θ : Fin k → Angle, jointIntegrand β g θ ∂torusHaar k := by
  simpa only [angularMoment, jointIntegrand, torusHaar, Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin k) (μ := angleHaar) (angularIntegrand β g)).symm

/-- The rigorously justified Fubini step preceding the character identity. -/
theorem momentSp_fubini (N k β : ℕ) :
    momentSp N k β = ∫ θ : Fin k → Angle,
      ∫ g : Sp N, jointIntegrand β g θ ∂spHaar N ∂torusHaar k := by
  unfold momentSp
  simp_rw [angularMoment_pow k β]
  apply integral_integral_swap
  exact (continuous_jointIntegrand N k β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem phase_coe (t : ℝ) : phase (t : Angle) = Complex.exp (Complex.I * t) := by
  rw [phase, fourier_coe_apply]
  congr 1
  have hp : (((2 * π : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
  apply (div_eq_iff hp).mpr
  push_cast
  ring

theorem characteristic_coe {N : ℕ} (g : Sp N) (t : ℝ) :
    characteristic g (t : Angle) =
      (1 - Complex.exp (-Complex.I * t) • spMatrix g).det := by
  unfold characteristic charDet
  rw [phase_coe, ← Complex.exp_conj]
  congr 3
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Probability angular Haar measure is precisely the paper's normalization. -/
theorem angle_integral_eq_interval (f : Angle → ℝ) :
    (∫ θ, f θ ∂angleHaar) =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, f (t : Angle) := by
  have h := AddCircle.intervalIntegral_preimage (2 * π) 0 f
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure] at h
  have hp : 0 < (2 * π : ℝ) := by positivity
  simp only [zero_add, ENNReal.toReal_ofReal hp.le, smul_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rfl

theorem angularMoment_eq_interval {N : ℕ} (β : ℕ) (g : Sp N) :
    angularMoment β g = (2 * π)⁻¹ *
      ∫ t in (0 : ℝ)..2 * π,
        ‖(1 - Complex.exp (-Complex.I * t) • spMatrix g).det‖ ^ (2 * β) := by
  rw [angularMoment, angle_integral_eq_interval]
  simp only [angularIntegrand, characteristic_coe]

/-- Equation (2), with the literal real-interval angular integral. -/
theorem momentSp_eq_interval (N k β : ℕ) :
    momentSp N k β = ∫ g : Sp N,
      ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        ‖(1 - Complex.exp (-Complex.I * t) • spMatrix g).det‖ ^ (2 * β)) ^ k ∂spHaar N := by
  simp only [momentSp, angularMoment_eq_interval]

end BaileyKeating.Analytic
