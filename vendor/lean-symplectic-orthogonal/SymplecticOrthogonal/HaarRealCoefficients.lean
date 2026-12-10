module

public import SymplecticOrthogonal.HaarCharacteristicLaw
public import SymplecticOrthogonal.TorusCharacteristic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Real characteristic coefficients for the two actual groups and the
paired torus model. The symplectic intertwiner is the narrow transport
of `BaileyKeating.SymplecticConjugation`. 
-/

open Matrix Polynomial
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem spMatrix_transpose_mul_conjugate {N : ℕ} (g : Sp N) :
    (spMatrix g).transpose * (spMatrix g).map conj = 1 := by
  have h := congrArg Matrix.transpose (spMatrix_unitary g).1
  change (spMatrix g).transpose * (spMatrix g).map (star : ℂ → ℂ) = 1
  simpa only [transpose_mul, star_eq_conjTranspose, conjTranspose_transpose, transpose_one] using h

private theorem spMatrix_intertwines_conjugate {N : ℕ} (g : Sp N) :
    spMatrix g * Matrix.J (Fin N) ℂ = Matrix.J (Fin N) ℂ * (spMatrix g).map conj := by
  calc
    _ = (spMatrix g * Matrix.J (Fin N) ℂ) *
        ((spMatrix g).transpose * (spMatrix g).map conj) := by
      rw [spMatrix_transpose_mul_conjugate, mul_one]
    _ = (spMatrix g * Matrix.J (Fin N) ℂ * (spMatrix g).transpose) *
        (spMatrix g).map conj := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [spMatrix_symplectic]

private theorem ofReal_re_coeff_of_conjugation (P : ℂ[X])
    (hP : P.map (starRingEnd ℂ) = P) (j : ℕ) :
    ((P.coeff j).re : ℂ) = P.coeff j := by
  have h := congrArg (fun p : ℂ[X] => p.coeff j) hP
  change (P.map (starRingEnd ℂ)).coeff j = P.coeff j at h
  rw [Polynomial.coeff_map] at h
  have hi := congrArg Complex.im h
  change (conj (P.coeff j)).im = (P.coeff j).im at hi
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

theorem spMatrix_charpolyRev_coeff_real {N : ℕ} (g : Sp N) (j : ℕ) :
    ((((spMatrix g).charpolyRev.coeff j).re : ℝ) : ℂ) = (spMatrix g).charpolyRev.coeff j := by
  have hchar := Matrix.charpoly_eq_of_mul_eq_mul (Matrix.isUnit_det_J (Fin N) ℂ).ne_zero
    (spMatrix_intertwines_conjugate g)
  have hmap : (spMatrix g).charpoly.map (starRingEnd ℂ) = (spMatrix g).charpoly := by
    rw [← Matrix.charpoly_map]
    exact hchar.symm
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse]
  exact ofReal_re_coeff_of_conjugation _ hmap _

theorem soMatrix_charpolyRev_coeff_real {N : ℕ} (g : SO N) (j : ℕ) :
    ((((soComplexMatrix g).charpolyRev.coeff j).re : ℝ) : ℂ) =
      (soComplexMatrix g).charpolyRev.coeff j := by
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse]
  rw [soComplexMatrix, Matrix.charpoly_map, Polynomial.coeff_map]
  change ((((soMatrix g).charpoly.coeff _ : ℝ) : ℂ).re : ℂ) = _
  simp

theorem torus_charpolyRev_coeff_real {N : ℕ} (φ : Fin N → ℝ) (j : ℕ) :
    ((((diagonalEigenangleMatrix φ).charpolyRev.coeff j).re : ℝ) : ℂ) =
      (diagonalEigenangleMatrix φ).charpolyRev.coeff j := by
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse]
  apply ofReal_re_coeff_of_conjugation
  rw [charpoly_diagonalEigenangleMatrix, Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    ← Complex.exp_conj, Complex.conj_ofReal, mul_comm]

/-- The real parts of the first `d+1` reverse-characteristic coefficients. -/
def matrixRealCoefficients {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (A : Matrix ι ι ℂ) : Fin (d + 1) → ℝ :=
  fun j => (A.charpolyRev.coeff j.val).re

theorem continuous_matrixRealCoefficients {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) :
    Continuous (matrixRealCoefficients (ι := ι) d) := by
  apply continuous_pi
  intro j
  apply Complex.continuous_re.comp
  have he (A : Matrix ι ι ℂ) :
      A.charpolyRev = (1 + (X : ℂ[X]) • (-A).map C).det := by
    unfold Matrix.charpolyRev
    congr 1
    ext i j
    simp [Matrix.map_apply, smul_eq_mul, sub_eq_add_neg]
  simp_rw [he, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  apply continuous_finsetSum
  intro S _
  exact Continuous.matrix_det (by fun_prop)

theorem matrix_eval_eq_realCoefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (d : ℕ) (hd : Fintype.card ι ≤ d)
    (hA : ∀ j, (((A.charpolyRev.coeff j).re : ℝ) : ℂ) = A.charpolyRev.coeff j)
    (z : ℝ) :
    (1 - (z : ℂ) • A).det = (coefficientEvaluation (matrixRealCoefficients d A) z : ℂ) := by
  have hdeg : A.charpolyRev.natDegree < d + 1 := by
    rw [← Matrix.reverse_charpoly]
    exact Nat.lt_succ_of_le (A.charpoly.reverse_natDegree_le.trans (by simpa using hd))
  rw [← eval_charpolyRev_eq_det, Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  push_cast [coefficientEvaluation, matrixRealCoefficients]
  exact Finset.sum_congr rfl fun j _ => by rw [hA j.val]

end SymplecticOrthogonal
