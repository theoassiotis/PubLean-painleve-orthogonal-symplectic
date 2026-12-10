module

public import CauchyMoments.CayleyHaar
public import CauchyMoments.CircularNormalizer
public import CauchyMoments.GeneralizedCauchyEnsemble
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-dimensional objects from (1) and Definition 2.1 of arXiv:2005.13961v2. -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace JointMoments

@[expose] public noncomputable section

abbrev UnitaryMatrix (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ
abbrev Row (N : ℕ) := Fin N → ℝ

/-- Normalized Haar measure. The pinned dependency proves both required measure instances. -/
def unitaryHaar (N : ℕ) : Measure (UnitaryMatrix N) := CauchyMoments.cayleyBaseMeasure N

instance (N : ℕ) : IsProbabilityMeasure (unitaryHaar N) :=
  inferInstanceAs (IsProbabilityMeasure (CauchyMoments.cayleyBaseMeasure N))

instance (N : ℕ) : Measure.IsHaarMeasure (unitaryHaar N) :=
  inferInstanceAs (Measure.IsHaarMeasure (CauchyMoments.cayleyBaseMeasure N))

/-- Angle of a scalar unitary in the interval used in the paper. -/
def principalAngle (z : unitary ℂ) : ℝ :=
  if 0 ≤ (z : ℂ).arg then (z : ℂ).arg else (z : ℂ).arg + 2 * Real.pi

theorem principalAngle_mem (z : unitary ℂ) : principalAngle z ∈ Set.Ico 0 (2 * Real.pi) := by
  by_cases hz : 0 ≤ (z : ℂ).arg
  · rw [principalAngle, ite_eq_left hz]
    exact ⟨hz, lt_of_le_of_lt (Complex.arg_le_pi _) (by linarith [Real.pi_pos])⟩
  · rw [principalAngle, ite_eq_right hz]
    exact ⟨by linarith [Complex.neg_pi_lt_arg (z : ℂ), Real.pi_pos], by linarith⟩

theorem principalAngle_exp (z : unitary ℂ) :
    Complex.exp ((principalAngle z : ℂ) * Complex.I) = (z : ℂ) := by
  have he : Complex.exp (((z : ℂ).arg : ℂ) * Complex.I) = (z : ℂ) := by
    simpa only [CStarRing.norm_coe_unitary, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  by_cases hz : 0 ≤ (z : ℂ).arg
  · simpa only [principalAngle, ite_eq_left hz] using he
  · rw [principalAngle, ite_eq_right hz, Complex.ofReal_add, Complex.ofReal_mul]
    simpa only [Complex.ofReal_ofNat] using
      (Complex.exp_mul_I_periodic (((z : ℂ).arg : ℝ) : ℂ)).trans he

/-- The unordered eigenvalues, repeated with multiplicity, from a unitary diagonalization. -/
def unitaryEigenvalues {N : ℕ} (U : UnitaryMatrix N) : Fin N → unitary ℂ :=
  (Classical.choose_spec (CauchyMoments.exists_unitary_diagonalization U)).choose

theorem unitaryEigenvalues_spec {N : ℕ} (U : UnitaryMatrix N) :
    ∃ Q : UnitaryMatrix N, U = Q * CauchyMoments.diagonalUnitaryHom N (unitaryEigenvalues U) * star Q :=
  ⟨_, (Classical.choose_spec (CauchyMoments.exists_unitary_diagonalization U)).choose_spec⟩

/-- The real trigonometric product obtained by pairing the phase in (1) with each
factor of the characteristic polynomial. -/
def modifiedCharacteristic {N : ℕ} (θs : Row N) (θ : ℝ) : ℝ :=
  ∏ j : Fin N, (2 * Real.sin ((θs j - θ) / 2))

/-- Differentiate the real product in (1) at zero, including when a factor vanishes. -/
theorem deriv_modifiedCharacteristic_zero {N : ℕ} (θs : Row N) :
    deriv (modifiedCharacteristic θs) 0 =
      ∑ j : Fin N, (∏ k ∈ Finset.univ.erase j, (2 * Real.sin (θs k / 2))) *
        (-Real.cos (θs j / 2)) := by
  have hfactor (j : Fin N) :
      HasDerivAt (fun θ : ℝ => 2 * Real.sin ((θs j - θ) / 2)) (-Real.cos (θs j / 2)) 0 := by
    have harg := ((hasDerivAt_const (0 : ℝ) (θs j)).sub (hasDerivAt_id 0)).div_const 2
    change HasDerivAt (fun θ : ℝ => (θs j - θ) / 2) ((0 - 1) / 2) 0 at harg
    convert harg.sin.const_mul 2 using 1
    simp only [sub_zero]
    ring
  change deriv (fun θ : ℝ => ∏ j : Fin N, (2 * Real.sin ((θs j - θ) / 2))) 0 = _
  simpa only [sub_zero, smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => hfactor j)).deriv

def unitaryModifiedCharacteristic {N : ℕ} (U : UnitaryMatrix N) : ℝ → ℝ :=
  modifiedCharacteristic (fun j => principalAngle (unitaryEigenvalues U j))

/-- The integrand in (1). The powers here, including negative exponents, are real powers. -/
def jointIntegrand {N : ℕ} (s h : ℝ) (U : UnitaryMatrix N) : ℝ :=
  |unitaryModifiedCharacteristic U 0| ^ (2 * s - 2 * h) *
    |deriv (unitaryModifiedCharacteristic U) 0| ^ (2 * h)

def jointMoment (N : ℕ) (s h : ℝ) : ℝ :=
  ∫ U, jointIntegrand s h U ∂unitaryHaar N

def traceSum {N : ℕ} (x : Row N) : ℝ := ∑ j : Fin N, x j

def normalizedTrace {N : ℕ} (x : Row N) : ℝ := traceSum x / (N : ℝ)

def descendingChamber (N : ℕ) : Set (Row N) := {x | Antitone x}

/-- The Gamma product in (10), before the Barnes asymptotic. -/
def finiteGammaProduct (N : ℕ) (s : ℝ) : ℝ :=
  CauchyMoments.printedCircularNormalizer s N

theorem finiteGammaProduct_eq (N : ℕ) (s : ℝ) :
    finiteGammaProduct N s = ∏ j ∈ Finset.range N,
      Real.Gamma (2 * s + ((j + 1 : ℕ) : ℝ)) * Real.Gamma ((j + 1 : ℕ) : ℝ) /
        Real.Gamma (s + ((j + 1 : ℕ) : ℝ)) ^ 2 :=
  CauchyMoments.printedCircularNormalizer_eq_prod s N

theorem finiteGammaProduct_pos (N : ℕ) (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    0 < finiteGammaProduct N s :=
  CauchyMoments.printedCircularNormalizer_pos s N (by simpa [neg_div] using hs)

/-- The constant in Definition 2.1, written as a Gamma product. -/
def huaPickrellNormalizer (N : ℕ) (s : ℝ) : ℝ :=
  (2 * Real.pi) ^ N * (2 : ℝ) ^ (-((N : ℝ) ^ 2) - 2 * s * (N : ℝ)) * finiteGammaProduct N s

/-- The numerator of the density in Definition 2.1. -/
def huaPickrellWeight {N : ℕ} (s : ℝ) (x : Row N) : ℝ :=
  (CauchyMoments.eigenvalueVandermonde x) ^ 2 *
    ∏ j : Fin N, (1 + (x j) ^ 2) ^ (-(N : ℝ) - s)

/-- The law in Definition 2.1, on the ambient space and supported on the descending chamber. -/
def huaPickrell (N : ℕ) (s : ℝ) : Measure (Row N) :=
  ((volume : Measure (Row N)).restrict (descendingChamber N)).withDensity
    (fun x => ENNReal.ofReal (huaPickrellWeight s x / huaPickrellNormalizer N s))

def HuaPickrellFiniteLaw : Prop :=
  ∀ (N : ℕ) (s : ℝ), 0 < N → -(1 / 2 : ℝ) < s → IsProbabilityMeasure (huaPickrell N s)

def traceRpowMoment (N : ℕ) (s h : ℝ) : ℝ :=
  ∫ x, |traceSum x| ^ (2 * h) ∂huaPickrell N s

def traceEvenMoment (N : ℕ) (s : ℝ) (h : ℕ) : ℝ :=
  ∫ x, traceSum x ^ (2 * h) ∂huaPickrell N s

/-- The two integrals in Proposition 2.5, equations (10) and (11). -/
def Proposition2_5 : Prop :=
  ∀ (N : ℕ) (s h : ℝ), 0 < N → -(1 / 2 : ℝ) < h → h < s + 1 / 2 →
    let factor := (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N
    let integrand := fun x : Row N => huaPickrellWeight s x * |traceSum x| ^ (2 * h)
    Integrable integrand ∧
    jointMoment N s h = factor / (N.factorial : ℝ) * (∫ x, integrand x) ∧
    jointMoment N s h = factor * (∫ x in descendingChamber N, integrand x)

/-- Lemma 2.6, equation (12). -/
def Lemma2_6 : Prop :=
  ∀ (N : ℕ) (s : ℝ), 0 < N → -(1 / 2 : ℝ) < s →
    huaPickrellNormalizer N s =
      (2 * Real.pi) ^ N * (2 : ℝ) ^ (-((N : ℝ) ^ 2) - 2 * s * (N : ℝ)) * jointMoment N s 0

/-- Proposition 2.7, with integrability recorded since the Bochner integral is totalized. -/
def Proposition2_7 : Prop :=
  ∀ (N : ℕ) (s h : ℝ),
    0 < N → -(1 / 2 : ℝ) < s → -(1 / 2 : ℝ) < h → h < s + 1 / 2 →
      Integrable (jointIntegrand s h) (unitaryHaar N) ∧
      Integrable (fun x => |traceSum x| ^ (2 * h)) (huaPickrell N s) ∧
      jointMoment N s h = jointMoment N s 0 * (2 : ℝ) ^ (-2 * h) * traceRpowMoment N s h

end

end JointMoments
