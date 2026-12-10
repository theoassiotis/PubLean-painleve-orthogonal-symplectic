module

public import SymplecticOrthogonal.EigenangleTilt
public import SymplecticOrthogonal.GroupMoments
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Recover the angular characteristic integrand from its paired roots. -/

open Matrix Polynomial
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- A diagonal model of the paired characteristic roots of either group. -/
def diagonalEigenangleMatrix {N : ℕ} (φ : Fin N → ℝ) : SpMatrix N :=
  Matrix.diagonal (Sum.elim (fun j => Complex.exp (Complex.I * (φ j : ℂ)))
    (fun j => Complex.exp (-Complex.I * (φ j : ℂ))))

theorem charpoly_diagonalEigenangleMatrix {N : ℕ} (φ : Fin N → ℝ) :
    (diagonalEigenangleMatrix φ).charpoly = ∏ j,
      (X - C (Complex.exp (Complex.I * (φ j : ℂ)))) *
        (X - C (Complex.exp (-Complex.I * (φ j : ℂ)))) := by
  rw [diagonalEigenangleMatrix, Matrix.charpoly_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  rfl

theorem angularCharacteristic_diagonalEigenangleMatrix {N : ℕ} (φ : Fin N → ℝ) (θ : ℝ) :
    angularCharacteristic (diagonalEigenangleMatrix φ) θ = ∏ j, torusEigenvaluePair (φ j) θ := by
  classical
  rw [angularCharacteristic, diagonalEigenangleMatrix, ← Matrix.diagonal_smul,
    ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal, Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  rfl

/-- Evaluating the reverse characteristic polynomial is the scaled
determinant used to define the characteristic moments. -/
theorem eval_charpolyRev_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) : A.charpolyRev.eval z = (1 - z • A).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | hij <;>
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, *] <;> exact mul_comm _ _

/-- A matrix with the indicated characteristic roots has the same angular
characteristic function as the product over the paired eigenangles. -/
theorem angularCharacteristic_eq_torus_of_charpoly {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (φ : Fin N → ℝ)
    (h : A.charpoly = ∏ j, (X - C (Complex.exp (Complex.I * (φ j : ℂ)))) *
      (X - C (Complex.exp (-Complex.I * (φ j : ℂ))))) :
    angularCharacteristic A = fun θ => ∏ j, torusEigenvaluePair (φ j) θ := by
  rw [← charpoly_diagonalEigenangleMatrix] at h
  have hrev : A.charpolyRev = (diagonalEigenangleMatrix φ).charpolyRev := by
    simp only [← Matrix.reverse_charpoly, h]
  funext θ
  rw [← angularCharacteristic_diagonalEigenangleMatrix]
  unfold angularCharacteristic
  rw [← eval_charpolyRev_eq_det, ← eval_charpolyRev_eq_det, hrev]

/-- All joint derivative powers become the torus integrand under the paired
characteristic polynomial identification. -/
theorem angularJointIntegrand_eq_torus_of_charpoly {N m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (φ : Fin N → ℝ) (h₀ : ℝ) (h : Fin m → ℝ)
    (hA : A.charpoly = ∏ j, (X - C (Complex.exp (Complex.I * (φ j : ℂ)))) *
      (X - C (Complex.exp (-Complex.I * (φ j : ℂ))))) :
    angularJointIntegrand A h₀ h = torusAngularJointIntegrand h₀ h φ := by
  unfold angularJointIntegrand torusAngularJointIntegrand
  rw [angularCharacteristic_eq_torus_of_charpoly A φ hA]

end SymplecticOrthogonal
