import DistinguishedPainleve.HuaPickrell
import DistinguishedPainleve.PainleveAlgebra
import JointMoments.PrincipalLogDerivative
import JointMoments.TraceReflection
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

theorem xLaw_configuration_spec (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    JointMoments.IsHuaPickrellPointLaw s (JointMoments.huaPickrellConfiguration s hs) ∧
    (∀ μ : ProbabilityMeasure JointMoments.Configuration,
      JointMoments.IsHuaPickrellPointLaw s μ →
        μ = JointMoments.huaPickrellConfiguration s hs) ∧
    (∀ᵐ C ∂(JointMoments.huaPickrellConfiguration s hs).toMeasure,
      Tendsto C.cutoffSum atTop (𝓝 C.principalValue)) := by
  have hμ := JointMoments.huaPickrellConfiguration_isPointLaw s hs
  obtain ⟨μ, _, hUnique, _, _⟩ := JointMoments.huaPickrellPointLawExists s hs
  exact ⟨hμ, fun ν hν => (hUnique ν hν).trans (hUnique _ hμ).symm,
    JointMoments.ae_huaPickrellConfiguration_cutoff_tendsto s hs⟩

/-- Equation (35), tested against bounded continuous functions on the scalar law. -/
theorem tendsto_finiteTrace (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ =>
      ∫ x, f (JointMoments.normalizedTrace x) ∂JointMoments.huaPickrell (n + 1) s)
      atTop (𝓝 (∫ x, f x ∂(xLaw s hs).toMeasure)) := by
  rw [xLaw, ProbabilityMeasure.toMeasure_map,
    integral_map JointMoments.Configuration.measurable_principalValue.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  exact JointMoments.tendsto_normalizedTrace_principalValue_configuration s hs f

theorem phi_eq_charFun (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (t : ℝ) :
    phi s hs t = charFun (xLaw s hs).toMeasure (t / 2) :=
  JointMoments.principalCharacteristic_eq_principalValue_charFun _ t

theorem phi_zero (s : ℝ) (hs : -(1 / 2 : ℝ) < s) : phi s hs 0 = 1 := by
  rw [phi_eq_charFun]
  simp

theorem norm_finitePhi_le_one (N : ℕ) (s t : ℝ)
    (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s) :
    ‖JointMoments.normalizedTraceCharacteristic N s t‖ ≤ 1 := by
  have := JointMoments.huaPickrellFiniteLaw N s hN hs
  have hMeas : Measurable (JointMoments.normalizedTrace (N := N)) := by
    unfold JointMoments.normalizedTrace JointMoments.traceSum
    fun_prop
  rw [JointMoments.normalizedTraceCharacteristic_eq_charFun N s t hMeas]
  exact norm_charFun_le_one _

theorem phi_even (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (t : ℝ) :
    phi s hs (-t) = phi s hs t :=
  JointMoments.principalCharacteristic_even s hs _
    (JointMoments.huaPickrellConfiguration_isPointLaw s hs) t

theorem phi_im_eq_zero (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (t : ℝ) :
    (phi s hs t).im = 0 :=
  JointMoments.principalCharacteristic_im_eq_zero s hs _
    (JointMoments.huaPickrellConfiguration_isPointLaw s hs) t

/-- Equation (36), using index `n` for the positive rank `n + 1`. -/
theorem tendsto_finitePhi (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (t : ℝ) :
    Tendsto (fun n : ℕ => JointMoments.normalizedTraceCharacteristic (n + 1) s t) atTop
      (𝓝 (phi s hs t)) :=
  JointMoments.tendsto_normalizedTraceCharacteristic s hs _
    (JointMoments.huaPickrellConfiguration_isPointLaw s hs) t

def finiteTau (N : ℕ) (s t : ℝ) : ℝ :=
  t * deriv (fun u => Real.log (JointMoments.normalizedTraceCharacteristic N s u).re) t

def positiveRows (N : ℕ) : Set (JointMoments.Row N) := {y | ∀ j, 0 < y j}

def laguerreMassConstant (N : ℕ) (s : ℝ) : ℝ :=
  (N.factorial : ℝ) * ∏ j : Fin N, Real.Gamma (j.val + 1) * Real.Gamma (2 * s + j.val + 1)

def laguerreDeformationIntegral (N : ℕ) (s u : ℂ) : ℂ :=
  ∫ y in positiveRows N,
    (CauchyMoments.eigenvalueVandermonde y : ℂ) ^ 2 *
      ∏ j : Fin N, ((y j : ℂ) + u) ^ s * (y j : ℂ) ^ s * Complex.exp (-(y j : ℂ))

/-- Equations (43) and (54), using the principal complex power. -/
def laguerrePhi (N : ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z / 2) / (laguerreMassConstant N s : ℂ) *
    laguerreDeformationIntegral N (s : ℂ) (z / (N : ℂ))

def FiniteIntegralRepresentation : Prop :=
  ∀ (N : ℕ) (s : ℝ) (t : ℝ), 0 < N → -(1 / 2 : ℝ) < s → 0 ≤ t →
    JointMoments.normalizedTraceCharacteristic N s t = laguerrePhi N s (t : ℂ)

/-- Equation (41) with the row and column Gamma factors restored. -/
def WinnEntry : Prop :=
  ∀ (a b : ℂ) (t : ℝ), 0 < a.re → 0 < b.re → 1 < a.re + b.re → 0 < t →
    (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) /
      ((1 + Complex.I * (x : ℂ)) ^ a * (1 - Complex.I * (x : ℂ)) ^ b)) =
    (2 * (Real.pi : ℂ) * (2 : ℂ) ^ (1 - a - b) /
      (Complex.Gamma a * Complex.Gamma b)) * Complex.exp (-(t : ℂ)) *
      ∫ y in Ioi (0 : ℝ), ((y : ℂ) + 2 * (t : ℂ)) ^ (a - 1) *
        (y : ℂ) ^ (b - 1) * Complex.exp (-(y : ℂ))

/-- Proposition 2.2, the labeled Cauchy-to-Laguerre integral (39). -/
def Proposition2_2 : Prop :=
  ∀ (N : ℕ) (s : ℂ) (t : ℝ), 0 < N → -(1 / 2 : ℝ) < s.re → 0 < t →
    (∫ x : JointMoments.Row N,
      (CauchyMoments.eigenvalueVandermonde x : ℂ) ^ 2 *
        ∏ j : Fin N, Complex.exp (Complex.I * (t : ℂ) * (x j : ℂ)) /
          (1 + (x j : ℂ) ^ 2) ^ (s + (N : ℂ))) =
    (Real.pi : ℂ) ^ N / (2 : ℂ) ^ (((N : ℂ) + 2 * s - 1) * (N : ℂ)) *
      (∏ j : Fin N, (Complex.Gamma (s + 1 + (j.val : ℂ)) ^ 2)⁻¹) *
      Complex.exp (-(N : ℂ) * (t : ℂ)) *
      laguerreDeformationIntegral N s (2 * (t : ℂ))

/-- The Hankel determinant in (46)–(48) for separate parameters. -/
def deformedLaguerreHankel (N : ℕ) (α tilt t : ℝ) : ℝ :=
  (Matrix.of (fun j k : Fin N =>
    ∫ y in Ioi (0 : ℝ), y ^ (j.val + k.val) * (y + t) ^ tilt * y ^ α * Real.exp (-y))).det

def deformedLaguerreSigma (N : ℕ) (α tilt t : ℝ) : ℝ :=
  t * deriv (fun u => Real.log (deformedLaguerreHankel N α tilt u)) t

/-- Proposition 2.3, equation (49). -/
def Proposition2_3 : Prop :=
  ∀ (N : ℕ) (α tilt t : ℝ), 0 < N → -1 < α → 0 < t →
    let H := deformedLaguerreSigma N α tilt
    let p := deriv H t
    let u := t * p - H t
    (t * deriv (deriv H) t) ^ 2 =
      (u + p * (2 * (N : ℝ) + α + tilt) + (N : ℝ) * tilt) ^ 2 -
        4 * p * (u + (N : ℝ) * ((N : ℝ) + α + tilt)) * (p + tilt)

/-- Proposition 2.1, equations (37)–(38). -/
def Proposition2_1 : Prop :=
  ∀ (N : ℕ) (s t : ℝ), 0 < N → -(1 / 2 : ℝ) < s → t ≠ 0 →
    JointMoments.scaledSigmaPainleveV s (N : ℝ)⁻¹ (finiteTau N s) t

def rightHalfPlane : Set ℂ := {z | 0 < z.re}

/-- Proposition 2.4, equations (52)–(54). The extensions are analytic on the
open half-plane and take the specified boundary values on the nonnegative real axis. -/
def Proposition2_4 : Prop :=
  ∀ (s : ℝ) (hs : -(1 / 2 : ℝ) < s),
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f rightHalfPlane ∧
      (∀ n : ℕ, AnalyticOnNhd ℂ (laguerrePhi (n + 1) s) rightHalfPlane) ∧
      (∀ t : ℝ, 0 ≤ t → f (t : ℂ) = phi s hs t ∧
        ∀ n : ℕ, laguerrePhi (n + 1) s (t : ℂ) =
          JointMoments.normalizedTraceCharacteristic (n + 1) s t) ∧
      ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ p : ℕ,
        Tendsto (fun n : ℕ => iteratedDeriv p (laguerrePhi (n + 1) s) z) atTop
          (𝓝 (iteratedDeriv p f z))

end

end DistinguishedPainleve
