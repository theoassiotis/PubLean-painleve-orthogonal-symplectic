module

public import ExchangeableArrays.CharacteristicPhase
public import ExchangeableArrays.FiniteCharacteristic
public import JointMoments.CharacteristicBridge
import Mathlib.Tactic.Ring

/-! The real and complex pointwise derivative formulas in Proposition 3.1. -/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators

namespace ExchangeableArrays

/-- The complex characteristic polynomial at a real angle. -/
def unitaryCharacteristic {N : ℕ} (U : JointMoments.UnitaryMatrix N) (t : ℝ) : ℂ :=
  (1 - Complex.exp (-Complex.I * (t : ℂ)) • (U : Matrix (Fin N) (Fin N) ℂ)).det

/-- The cotangents of the selected eigenangles. The formulas using this row are
symmetric in the labels. -/
def unitaryCotangents {N : ℕ} (U : JointMoments.UnitaryMatrix N) (i : Fin N) : ℝ :=
  let θ := JointMoments.principalAngle (JointMoments.unitaryEigenvalues U i)
  Real.cos (θ / 2) / Real.sin (θ / 2)

/-- The t-independent term of the phase in the complex polynomial. -/
def unitaryPhaseOffset {N : ℕ} (U : JointMoments.UnitaryMatrix N) : ℂ :=
  Complex.I * (↑((∑ i, JointMoments.principalAngle (JointMoments.unitaryEigenvalues U i)) / 2
      - (N : ℝ) * Real.pi / 2 : ℝ) : ℂ)

theorem unitaryCharacteristic_eq_phase {N : ℕ} (U : JointMoments.UnitaryMatrix N) (t : ℝ) :
    unitaryCharacteristic U t =
      Complex.exp ((-Complex.I * (N : ℂ) / 2) * (t : ℂ) + unitaryPhaseOffset U) *
        (JointMoments.unitaryModifiedCharacteristic U t : ℂ) := by
  let a : ℂ := (-Complex.I * (N : ℂ) / 2) * (t : ℂ) + unitaryPhaseOffset U
  have hp : Complex.I *
      (↑((N : ℝ) * (t + Real.pi) / 2 -
        (∑ i, JointMoments.principalAngle (JointMoments.unitaryEigenvalues U i)) / 2 : ℝ) : ℂ) = -a := by
    dsimp only [a, unitaryPhaseOffset]
    push_cast
    ring
  have h := JointMoments.unitaryModifiedCharacteristic_eq_phased_det U t
  rw [hp, ← neg_mul] at h
  change (JointMoments.unitaryModifiedCharacteristic U t : ℂ) =
    Complex.exp (-a) * unitaryCharacteristic U t at h
  change unitaryCharacteristic U t =
    Complex.exp a * (JointMoments.unitaryModifiedCharacteristic U t : ℂ)
  rw [h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem contDiff_unitaryModifiedCharacteristic {N : ℕ} (U : JointMoments.UnitaryMatrix N) (m : ℕ) :
    ContDiff ℝ m (JointMoments.unitaryModifiedCharacteristic U) := by
  unfold JointMoments.unitaryModifiedCharacteristic JointMoments.modifiedCharacteristic
  fun_prop

/-- The pointwise real derivative identity on the nonsingular chart. -/
theorem iteratedDeriv_unitaryModifiedCharacteristic_zero {N : ℕ}
    (U : JointMoments.UnitaryMatrix N)
    (hU : ∀ i, Real.sin (JointMoments.principalAngle (JointMoments.unitaryEigenvalues U i) / 2) ≠ 0)
    (n : ℕ) :
    iteratedDeriv n (JointMoments.unitaryModifiedCharacteristic U) 0 =
      (2 : ℝ)⁻¹ ^ n * JointMoments.unitaryModifiedCharacteristic U 0 *
        characteristicXi N n (unitaryCotangents U) :=
  iteratedDeriv_sineCharacteristic_zero_eq_characteristicXi _ hU n

/-- The finite analogue of the twisted limiting statistic in Theorem 1.4. -/
def twistedCharacteristicXi (N n : ℕ) (x : Fin N → ℝ) : ℂ :=
  ∑ j ∈ range (n + 1), (-Complex.I) ^ j * (N : ℂ) ^ j * (n.choose j : ℂ) *
    (characteristicXi N (n - j) x : ℂ)

/-- The phase convolution of a real derivative expansion on any chosen spectral row. -/
theorem iteratedDeriv_complex_phase_spectral {N n : ℕ} (x : Fin N → ℝ) (b : ℂ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hderiv : ∀ d, iteratedDeriv d f 0 = (2 : ℝ)⁻¹ ^ d * f 0 * characteristicXi N d x) :
    iteratedDeriv n (fun t : ℝ => Complex.exp ((-Complex.I * (N : ℂ) / 2) * (t : ℂ) + b) *
      (f t : ℂ)) 0 = Complex.exp b * (2 : ℂ)⁻¹ ^ n * (f 0 : ℂ) *
        twistedCharacteristicXi N n x := by
  rw [iteratedDeriv_complex_phase_zero hf]
  let C : ℂ := (2 : ℂ)⁻¹ ^ n * (f 0 : ℂ)
  rw [show Complex.exp b * (2 : ℂ)⁻¹ ^ n * (f 0 : ℂ) * twistedCharacteristicXi N n x =
      Complex.exp b * (C * twistedCharacteristicXi N n x) by dsimp only [C]; ring]
  congr 1
  unfold twistedCharacteristicXi
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  dsimp only [C]
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [hderiv]
  push_cast
  have hpow : (2 : ℂ)⁻¹ ^ n = (2 : ℂ)⁻¹ ^ j * (2 : ℂ)⁻¹ ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjn]
  rw [div_eq_mul_inv, mul_pow, mul_pow, hpow]
  ring

/-- The pointwise complex derivative identity, with the affine phase explicit. -/
theorem iteratedDeriv_unitaryCharacteristic_zero {N : ℕ}
    (U : JointMoments.UnitaryMatrix N)
    (hU : ∀ i, Real.sin (JointMoments.principalAngle (JointMoments.unitaryEigenvalues U i) / 2) ≠ 0)
    (n : ℕ) :
    iteratedDeriv n (unitaryCharacteristic U) 0 =
      Complex.exp (unitaryPhaseOffset U) * (2 : ℂ)⁻¹ ^ n *
        (JointMoments.unitaryModifiedCharacteristic U 0 : ℂ) *
        twistedCharacteristicXi N n (unitaryCotangents U) := by
  conv_lhs => rw [show unitaryCharacteristic U = _ from funext (unitaryCharacteristic_eq_phase U)]
  exact iteratedDeriv_complex_phase_spectral _ _ (contDiff_unitaryModifiedCharacteristic U n)
    (iteratedDeriv_unitaryModifiedCharacteristic_zero U hU)

end ExchangeableArrays
