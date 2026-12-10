module

public import JointMoments.Finite
public import CauchyMoments.CayleyHaar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact complex-determinant representation of the real sine product in (1). -/

open Finset
open scoped BigOperators

namespace JointMoments

@[expose] public noncomputable section

theorem complex_exp_sub_one_halfangle (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) - 1 =
      2 * Complex.I * Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.ofReal (Real.sin (x / 2)) := by
  have hsplit : Complex.exp ((x : ℂ) * Complex.I) =
      Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hhalf : Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.ofReal (Real.cos (x / 2)) +
        Complex.ofReal (Real.sin (x / 2)) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hsplit, hhalf]
  have htrig := Complex.cos_sq_add_sin_sq (((x / 2 : ℝ) : ℂ))
  push_cast
  ring_nf
  have harg : (x : ℂ) * (1 / 2) = (x : ℂ) / 2 := by ring
  rw [harg, Complex.I_sq]
  have harg2 : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg2]
  linear_combination htrig

theorem complex_phase_mul_exp_sub_eq_sine (α θ : ℝ) :
    Complex.exp (Complex.I * (((θ + Real.pi) / 2 - α / 2 : ℝ) : ℂ)) *
      (1 - Complex.exp (-(Complex.I * (θ : ℂ))) *
        Complex.exp (Complex.I * (α : ℂ))) =
      Complex.ofReal (2 * Real.sin ((α - θ) / 2)) := by
  let δ : ℝ := α - θ
  have hprod : Complex.exp (-(Complex.I * (θ : ℂ))) *
      Complex.exp (Complex.I * (α : ℂ)) = Complex.exp (Complex.I * (δ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [δ]
    push_cast
    ring
  have hphase :
      (Complex.I * (((θ + Real.pi) / 2 - α / 2 : ℝ) : ℂ)) +
          Complex.I * (((δ / 2 : ℝ) : ℂ)) =
        Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by
    dsimp [δ]
    push_cast
    ring
  have hpi : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  rw [hprod]
  have hhalf : Complex.exp (Complex.I * (δ : ℂ)) - 1 =
      2 * Complex.I * Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.ofReal (Real.sin (δ / 2)) := by
    rw [mul_comm Complex.I (δ : ℂ), complex_exp_sub_one_halfangle]
  have hsub : 1 - Complex.exp (Complex.I * (δ : ℂ)) =
      -(2 * Complex.I * Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.ofReal (Real.sin (δ / 2))) := by
    calc
      _ = -(Complex.exp (Complex.I * (δ : ℂ)) - 1) := by ring
      _ = _ := by rw [hhalf]
  rw [hsub]
  calc
    _ = -(2 * Complex.I * Complex.ofReal (Real.sin (δ / 2))) *
        (Complex.exp (Complex.I * (((θ + Real.pi) / 2 - α / 2 : ℝ) : ℂ)) *
          Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I)) := by ring
    _ = -(2 * Complex.I * Complex.ofReal (Real.sin (δ / 2))) *
        Complex.exp (Complex.I * (((θ + Real.pi) / 2 - α / 2 : ℝ) : ℂ) +
          ((δ / 2 : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_add]
    _ = Complex.ofReal (2 * Real.sin (δ / 2)) := by
      rw [show Complex.I * (((θ + Real.pi) / 2 - α / 2 : ℝ) : ℂ) +
          ((δ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by
            dsimp [δ]; push_cast; ring, hpi]
      ring_nf
      rw [Complex.I_sq]
      push_cast
      ring

theorem characteristic_phase_product {N : ℕ} (θs : Row N) (θ : ℝ) :
    Complex.exp (Complex.I *
      (((N : ℝ) * (θ + Real.pi) / 2 - (∑ i : Fin N, θs i) / 2 : ℝ) : ℂ)) =
      ∏ i : Fin N, Complex.exp (Complex.I *
        (((θ + Real.pi) / 2 - θs i / 2 : ℝ) : ℂ)) := by
  have hreal :
      ∑ i : Fin N, ((θ + Real.pi) / 2 - θs i / 2) =
        (N : ℝ) * (θ + Real.pi) / 2 - (∑ i : Fin N, θs i) / 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_div]
    rw [Finset.sum_const, Finset.card_univ]
    simp
    ring
  rw [← Complex.exp_sum]
  congr 1
  have hcast : Complex.ofReal
        ((N : ℝ) * (θ + Real.pi) / 2 - (∑ i : Fin N, θs i) / 2) =
      ∑ i : Fin N, Complex.ofReal ((θ + Real.pi) / 2 - θs i / 2) := by
    rw [← Complex.ofReal_sum]
    congr 1
    exact hreal.symm
  rw [hcast, Finset.mul_sum]

/-- The literal complex form of equation (1), valid for every real source
angle, including angles at which the product or determinant vanishes. -/
theorem unitaryModifiedCharacteristic_eq_phased_det {N : ℕ}
    (U : UnitaryMatrix N) (θ : ℝ) :
    Complex.ofReal (unitaryModifiedCharacteristic U θ) =
      Complex.exp (Complex.I *
        (((N : ℝ) * (θ + Real.pi) / 2 -
          (∑ i : Fin N, principalAngle (unitaryEigenvalues U i)) / 2 : ℝ) : ℂ)) *
        Matrix.det (1 - Complex.exp (-(Complex.I * (θ : ℂ))) •
          (U : Matrix (Fin N) (Fin N) ℂ)) := by
  let D : UnitaryMatrix N :=
    CauchyMoments.diagonalUnitaryHom N (unitaryEigenvalues U)
  obtain ⟨Q, hQ⟩ := unitaryEigenvalues_spec U
  let z : Fin N → ℂ := fun i => (unitaryEigenvalues U i : ℂ)
  let α : Fin N → ℝ := fun i => principalAngle (unitaryEigenvalues U i)
  let a : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
  have hDdiag : (D : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal z := rfl
  have hU : (U : Matrix (Fin N) (Fin N) ℂ) =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) Q
        (D : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Unitary.conjStarAlgAut_apply]
    exact congrArg (fun V : UnitaryMatrix N =>
      (V : Matrix (Fin N) (Fin N) ℂ)) hQ
  have hmat : (1 : Matrix (Fin N) (Fin N) ℂ) - a • (U : Matrix (Fin N) (Fin N) ℂ) =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) Q
        (1 - a • (D : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [hU, map_sub, map_one, map_smul]
  have hdiag : (1 : Matrix (Fin N) (Fin N) ℂ) - a • Matrix.diagonal z =
      Matrix.diagonal (fun i => 1 - a * z i) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij, smul_eq_mul, a]
  have hdet : Matrix.det (1 - a • (U : Matrix (Fin N) (Fin N) ℂ)) =
      ∏ i : Fin N, (1 - a * z i) := by
    rw [hmat, CauchyMoments.det_unitary_conjugation, hDdiag, hdiag,
      Matrix.det_diagonal]
  have hsinprod : Complex.ofReal (unitaryModifiedCharacteristic U θ) =
      ∏ i : Fin N, Complex.ofReal (2 * Real.sin ((α i - θ) / 2)) := by
    unfold unitaryModifiedCharacteristic modifiedCharacteristic
    rw [Complex.ofReal_prod]
  have hfactor (i : Fin N) :
      Complex.ofReal (2 * Real.sin ((α i - θ) / 2)) =
        Complex.exp (Complex.I * (((θ + Real.pi) / 2 - α i / 2 : ℝ) : ℂ)) *
          (1 - a * z i) := by
    dsimp [a, z, α]
    have hz : (unitaryEigenvalues U i : ℂ) =
        Complex.exp (Complex.I * (principalAngle (unitaryEigenvalues U i) : ℂ)) := by
      rw [mul_comm]
      exact (principalAngle_exp (unitaryEigenvalues U i)).symm
    rw [hz]
    exact (complex_phase_mul_exp_sub_eq_sine _ _).symm
  rw [hsinprod, characteristic_phase_product]
  rw [hdet, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact hfactor i

end

end JointMoments
