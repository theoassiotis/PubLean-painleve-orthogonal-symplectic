import BaileyKeating.SymplecticExponential

/-! # Compact symplectic Lie directions from projected matrix units -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix

theorem spForm_conjTranspose (N : ℕ) :
    (Matrix.J (Fin N) ℂ)ᴴ = -Matrix.J (Fin N) ℂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- Twice the complex symplectic Lie projection. -/
def spLieProjection {N : ℕ} (A : SpMatrix N) : SpMatrix N :=
  A + Matrix.J (Fin N) ℂ * A.transpose * Matrix.J (Fin N) ℂ

theorem spLieProjection_symplectic {N : ℕ} (A : SpMatrix N) :
    spLieProjection A * Matrix.J (Fin N) ℂ +
      Matrix.J (Fin N) ℂ * (spLieProjection A).transpose = 0 := by
  let J := Matrix.J (Fin N) ℂ
  have hJt : J.transpose = -J := Matrix.J_transpose _ _
  have h₁ : (J * A.transpose * J) * J = -(J * A.transpose) := by
    rw [Matrix.mul_assoc (J * A.transpose), Matrix.J_squared, Matrix.mul_neg, mul_one]
  have h₂ : J * ((-J) * (A * (-J))) = -(A * J) := by
    rw [← Matrix.mul_assoc J (-J), Matrix.mul_neg, Matrix.J_squared, neg_neg,
      one_mul, Matrix.mul_neg]
  change (A + J * A.transpose * J) * J + J * (A + J * A.transpose * J).transpose = 0
  simp only [Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, hJt, Matrix.mul_add, h₁, h₂]
  abel

theorem spLieProjection_conjTranspose {N : ℕ} (A : SpMatrix N) :
    (spLieProjection A)ᴴ = spLieProjection Aᴴ := by
  simp only [spLieProjection, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    spForm_conjTranspose, Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- A skew-adjoint real direction, for any complex input matrix. -/
def spRealLieDirection {N : ℕ} (A : SpMatrix N) : SpMatrix N :=
  spLieProjection A - (spLieProjection A)ᴴ

/-- Its complementary skew-adjoint imaginary direction. -/
def spImagLieDirection {N : ℕ} (A : SpMatrix N) : SpMatrix N :=
  Complex.I • (spLieProjection A + (spLieProjection A)ᴴ)

theorem spRealLieDirection_star {N : ℕ} (A : SpMatrix N) :
    (spRealLieDirection A)ᴴ = -spRealLieDirection A := by
  simp only [spRealLieDirection, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  abel

theorem spImagLieDirection_star {N : ℕ} (A : SpMatrix N) :
    (spImagLieDirection A)ᴴ = -spImagLieDirection A := by
  simp only [spImagLieDirection, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_I, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  rw [add_comm, neg_smul]

theorem spRealLieDirection_symplectic {N : ℕ} (A : SpMatrix N) :
    spRealLieDirection A * Matrix.J (Fin N) ℂ +
      Matrix.J (Fin N) ℂ * (spRealLieDirection A).transpose = 0 := by
  have hL := spLieProjection_symplectic A
  have hS := spLieProjection_symplectic Aᴴ
  rw [← spLieProjection_conjTranspose] at hS
  change (spLieProjection A - (spLieProjection A)ᴴ) * Matrix.J (Fin N) ℂ +
    Matrix.J (Fin N) ℂ * (spLieProjection A - (spLieProjection A)ᴴ).transpose = 0
  calc
    _ = (spLieProjection A * Matrix.J (Fin N) ℂ + Matrix.J (Fin N) ℂ * (spLieProjection A).transpose) -
        ((spLieProjection A)ᴴ * Matrix.J (Fin N) ℂ + Matrix.J (Fin N) ℂ * ((spLieProjection A)ᴴ).transpose) := by
      simp only [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
      abel
    _ = 0 := by rw [hL, hS, sub_self]

theorem spImagLieDirection_symplectic {N : ℕ} (A : SpMatrix N) :
    spImagLieDirection A * Matrix.J (Fin N) ℂ +
      Matrix.J (Fin N) ℂ * (spImagLieDirection A).transpose = 0 := by
  have hL := spLieProjection_symplectic A
  have hS := spLieProjection_symplectic Aᴴ
  rw [← spLieProjection_conjTranspose] at hS
  have hsum : (spLieProjection A + (spLieProjection A)ᴴ) * Matrix.J (Fin N) ℂ +
      Matrix.J (Fin N) ℂ * (spLieProjection A + (spLieProjection A)ᴴ).transpose = 0 := by
    calc
      _ = (spLieProjection A * Matrix.J (Fin N) ℂ + Matrix.J (Fin N) ℂ * (spLieProjection A).transpose) +
          ((spLieProjection A)ᴴ * Matrix.J (Fin N) ℂ + Matrix.J (Fin N) ℂ * ((spLieProjection A)ᴴ).transpose) := by
        simp only [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]
        abel
      _ = 0 := by rw [hL, hS, add_zero]
  change (Complex.I • (spLieProjection A + (spLieProjection A)ᴴ)) * Matrix.J (Fin N) ℂ +
    Matrix.J (Fin N) ℂ * (Complex.I • (spLieProjection A + (spLieProjection A)ᴴ)).transpose = 0
  simpa only [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, ← smul_add,
    smul_zero] using congrArg (fun M : SpMatrix N => Complex.I • M) hsum

end BaileyKeating.Analytic
