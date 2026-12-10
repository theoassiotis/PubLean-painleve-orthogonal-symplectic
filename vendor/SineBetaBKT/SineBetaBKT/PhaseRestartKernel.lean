module

public import SineBetaBKT.PhaseFirstVariation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-! Deterministic initial-angle kernels for the actual canonical finite-source
phase. This constructs the marginal transition law; a conditional restart
identity for a phase with random initial angle is a separate statement. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction
open SineBetaBKT.CappedBrownianShift

namespace SineBetaBKT.CanonicalPhaseFamily
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)

/-- Actual L2 differentiability in the deterministic initial angle. -/
theorem hasDerivAt_terminalL2_angle (ell θ : ℝ) :
    HasDerivAt (fun s => terminalL2 (families s) ell)
      (terminalEvaluationL2 (phaseVariationPathL2 families θ ell 1 0)) θ := by
  have h := hasDerivAt_terminalL2 families θ ell 1 0
  have hfun : (fun s : ℝ => terminalL2 (families (θ+s*1)) (ell+s*0)) =
      (fun s : ℝ => terminalL2 (families (θ+s)) ell) := by
    funext s
    rw [mul_one, mul_zero, add_zero]
  rw [hfun] at h
  have h' := HasDerivAt.comp_const_add (-θ) θ (by simpa only [neg_add_cancel] using h)
  have hfun' : (fun s : ℝ => terminalL2 (families (θ+(-θ+s))) ell) =
      (fun s : ℝ => terminalL2 (families s) ell) := by
    funext s
    rw [show θ + (-θ + s) = s by ring]
  rw [hfun'] at h'
  exact h'

/-- The actual terminal phase depends continuously on its initial angle in L2. -/
theorem continuous_terminalL2_angle (ell : ℝ) :
    Continuous (fun θ => terminalL2 (families θ) ell) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_terminalL2_angle families ell θ).continuousAt

/-- Probability law of the actual terminal phase started at angle theta. -/
def terminalAngleLaw (ell θ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨P.map (terminal (families θ) ell),
    inferInstance⟩

/-- Weak continuity of deterministic-initial-angle terminal laws follows from
actual L2 continuity, without selecting a jointly continuous sample version. -/
theorem continuous_terminalAngleLaw (ell : ℝ) : Continuous (terminalAngleLaw families ell) := by
  apply continuous_iff_continuousAt.2
  intro θ
  have hLp := (continuous_terminalL2_angle families ell).continuousAt (x := θ)
  have hdist := (tendstoInMeasure_of_tendsto_Lp hLp).tendstoInDistribution
    (fun s => (Lp.stronglyMeasurable (terminalL2 (families s) ell)).measurable.aemeasurable)
  have he (s : ℝ) : (terminalL2 (families s) ell : ContinuousPairPath → ℝ) =ᵐ[P]
      terminal (families s) ell := MemLp.coeFn_toLp (memLp_terminal (families s) ell)
  exact (TendstoInDistribution.congr he (he θ) hdist).tendsto

/-- Open-set evaluation is lower semicontinuous for the terminal law. -/
theorem lowerSemicontinuous_terminalAngleLaw_apply (ell : ℝ) {s : Set ℝ} (hs : IsOpen s) :
    LowerSemicontinuous (fun θ => (terminalAngleLaw families ell θ : Measure ℝ) s) := by
  apply lowerSemicontinuous_iff_le_liminf.2
  intro θ
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    ((continuous_terminalAngleLaw families ell).tendsto θ) hs

/-- The weakly continuous laws form a measurable family for the Giry sigma algebra. -/
theorem measurable_terminalAngleLaw_toMeasure (ell : ℝ) :
    Measurable (fun θ => (terminalAngleLaw families ell θ : Measure ℝ)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro s hs
  exact (lowerSemicontinuous_terminalAngleLaw_apply families ell hs).measurable

/-- The actual probability transition kernel from deterministic initial angle
to terminal real phase. A source conditional restart law is not part of this definition. -/
def terminalAngleKernel (ell : ℝ) : Kernel ℝ ℝ where
  toFun θ := terminalAngleLaw families ell θ
  measurable' := measurable_terminalAngleLaw_toMeasure families ell

@[simp] theorem terminalAngleKernel_eq_map (ell θ : ℝ) :
    terminalAngleKernel families ell θ = P.map (terminal (families θ) ell) := rfl

instance terminalAngleKernel_isMarkovKernel (ell : ℝ) :
    IsMarkovKernel (terminalAngleKernel families ell) := ⟨fun θ => by
      change IsProbabilityMeasure (terminalAngleLaw families ell θ : Measure ℝ)
      infer_instance⟩

/-- Every bounded continuous terminal observable has continuous expectation
as a function of deterministic initial angle. -/
theorem continuous_terminalAngle_expectation (ell : ℝ) (f : ℝ →ᵇ ℂ) :
    Continuous (fun θ => ∫ w, f (terminal (families θ) ell w) ∂P) := by
  apply continuous_iff_continuousAt.2
  intro θ
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1
    ((continuous_terminalAngleLaw families ell).tendsto θ) f
  have he (s : ℝ) :
      (∫ y, f y ∂(terminalAngleLaw families ell s : Measure ℝ)) =
        ∫ w, f (terminal (families s) ell w) ∂P :=
    integral_map (measurable_terminal (families s) ell).aemeasurable f.continuous.measurable.aestronglyMeasurable
  change Tendsto _ _ _
  simpa only [he] using ht

/-- The bounded Fourier character on the real phase line. -/
def phaseFourierCharacter (n : ℤ) : ℝ →ᵇ ℂ where
  toFun y := Complex.exp (Complex.I * (((n : ℝ) * y : ℝ) : ℂ))
  continuous_toFun := by fun_prop
  map_bounded' := ⟨2, fun y z => by
    calc
      _ ≤ ‖Complex.exp (Complex.I * (((n : ℝ) * y : ℝ) : ℂ))‖ +
          ‖Complex.exp (Complex.I * (((n : ℝ) * z : ℝ) : ℂ))‖ := dist_le_norm_add_norm _ _
      _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]; norm_num⟩

/-- Fourier kernel for the actual deterministic-initial-angle terminal phase. -/
def terminalFourierKernel (ell : ℝ) (n : ℤ) (θ : ℝ) : ℂ :=
  ∫ w, phaseFourierCharacter n (terminal (families θ) ell w) ∂P

theorem norm_terminalFourierKernel_le_one (ell : ℝ) (n : ℤ) (θ : ℝ) :
    ‖terminalFourierKernel families ell n θ‖ ≤ 1 := by
  calc
    _ ≤ ∫ w, ‖phaseFourierCharacter n (terminal (families θ) ell w)‖ ∂P :=
      norm_integral_le_integral_norm _
    _ = 1 := by
      have hn (y : ℝ) : ‖phaseFourierCharacter n y‖ = 1 :=
        Complex.norm_exp_I_mul_ofReal _
      simp only [hn, integral_const, probReal_univ, one_smul]

theorem continuous_terminalFourierKernel (ell : ℝ) (n : ℤ) :
    Continuous (terminalFourierKernel families ell n) :=
  continuous_terminalAngle_expectation families ell (phaseFourierCharacter n)

theorem measurable_terminalFourierKernel (ell : ℝ) (n : ℤ) :
    Measurable (terminalFourierKernel families ell n) :=
  (continuous_terminalFourierKernel families ell n).measurable

/-- The Fourier kernel is the corresponding Fourier coefficient of the
constructed probability transition kernel. -/
theorem terminalFourierKernel_eq_kernel_integral (ell : ℝ) (n : ℤ) (θ : ℝ) :
    terminalFourierKernel families ell n θ =
      ∫ y, phaseFourierCharacter n y ∂terminalAngleKernel families ell θ := by
  exact (integral_map (measurable_terminal (families θ) ell).aemeasurable
    (phaseFourierCharacter n).continuous.measurable.aestronglyMeasurable).symm

end SineBetaBKT.CanonicalPhaseFamily
