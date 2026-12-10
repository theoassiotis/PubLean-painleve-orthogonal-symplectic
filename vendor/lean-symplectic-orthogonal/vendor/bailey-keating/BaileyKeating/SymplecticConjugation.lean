import BaileyKeating.SymplecticMoments

/-!
# Conjugation symmetry of the actual characteristic polynomial

Equation (1) is obtained from the defining matrix equations, without assuming
an eigenvalue pairing or a character formula.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix
open scoped ComplexConjugate

def conjugateMatrix {N : ℕ} (A : SpMatrix N) : SpMatrix N := A.map conj

theorem transpose_mul_conjugate {N : ℕ} (g : Sp N) :
    (spMatrix g).transpose * conjugateMatrix (spMatrix g) = 1 := by
  have h := congrArg Matrix.transpose (spMatrix_unitary g).1
  change (spMatrix g).transpose * (spMatrix g).map (star : ℂ → ℂ) = 1
  simpa only [transpose_mul, star_eq_conjTranspose, conjTranspose_transpose, transpose_one] using h

theorem symplectic_intertwines_conjugate {N : ℕ} (g : Sp N) :
    spMatrix g * Matrix.J (Fin N) ℂ =
      Matrix.J (Fin N) ℂ * conjugateMatrix (spMatrix g) := by
  calc
    _ = (spMatrix g * Matrix.J (Fin N) ℂ) *
        ((spMatrix g).transpose * conjugateMatrix (spMatrix g)) := by
      rw [transpose_mul_conjugate, mul_one]
    _ = (spMatrix g * Matrix.J (Fin N) ℂ * (spMatrix g).transpose) *
        conjugateMatrix (spMatrix g) := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [spMatrix_symplectic]

theorem charDet_conjugateMatrix {N : ℕ} (g : Sp N) (z : ℂ) :
    (1 - z • conjugateMatrix (spMatrix g)).det = charDet g z := by
  have h : (1 - z • spMatrix g) * Matrix.J (Fin N) ℂ =
      Matrix.J (Fin N) ℂ * (1 - z • conjugateMatrix (spMatrix g)) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      symplectic_intertwines_conjugate]
  have hd := congrArg Matrix.det h
  simp only [Matrix.det_mul] at hd
  apply (Matrix.isUnit_det_J (Fin N) ℂ).mul_right_cancel
  change (1 - z • conjugateMatrix (spMatrix g)).det * (Matrix.J (Fin N) ℂ).det =
    (1 - z • spMatrix g).det * (Matrix.J (Fin N) ℂ).det
  exact (mul_comm _ _).trans hd.symm

theorem charDet_conj {N : ℕ} (g : Sp N) (z : ℂ) :
    conj (charDet g z) = charDet g (conj z) := by
  rw [charDet, (starRingEnd ℂ).map_det]
  change ((1 - z • spMatrix g).map conj).det = _
  have he : (1 - z • spMatrix g).map conj =
      1 - conj z • conjugateMatrix (spMatrix g) := by
    ext i j
    simp [conjugateMatrix, Matrix.one_apply]
  rw [he]
  exact charDet_conjugateMatrix g (conj z)

theorem characteristic_conj {N : ℕ} (g : Sp N) (θ : Angle) :
    conj (characteristic g θ) = characteristic g (-θ) := by
  unfold characteristic
  rw [charDet_conj]
  have he : phase (-θ) = conj (phase θ) := by
    simpa only [phase, fourier_apply, one_zsmul, neg_one_zsmul] using
      (fourier_neg (n := 1) (x := θ))
  rw [he]

/-- The product of the two determinant factors is the squared absolute value. -/
theorem characteristic_pair {N : ℕ} (g : Sp N) (θ : Angle) :
    characteristic g θ * characteristic g (-θ) = (‖characteristic g θ‖ ^ 2 : ℝ) := by
  rw [← characteristic_conj]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (characteristic g θ)

theorem characteristic_pair_power {N : ℕ} (β : ℕ) (g : Sp N) (θ : Angle) :
    characteristic g θ ^ β * characteristic g (-θ) ^ β =
      (angularIntegrand β g θ : ℂ) := by
  rw [← mul_pow, characteristic_pair]
  simp only [angularIntegrand, ← Complex.ofReal_pow, pow_mul]

end BaileyKeating.Analytic
