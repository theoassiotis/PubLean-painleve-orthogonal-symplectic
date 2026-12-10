import BaileyKeating.OrthogonalCasimirTraceAction
import BaileyKeating.SymplecticTorusConjugacy
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Doubling an actual orthogonal matrix into the compact symplectic group

This is the genuine block matrix diag(g,g), not a replacement for the SO
group or its Haar measure. Its characteristic polynomial is the square of
the original characteristic polynomial, and its power traces are doubled.
-/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

theorem soComplexMatrix_transpose_mul {N : ℕ} (g : SO N) :
    (soComplexMatrix g).transpose*soComplexMatrix g=1 := by
  rw [← soComplexMatrix_inverse,← soComplexMatrix_mul,inv_mul_cancel,soComplexMatrix_one]

theorem soComplexMatrix_mul_transpose {N : ℕ} (g : SO N) :
    soComplexMatrix g*(soComplexMatrix g).transpose=1 := by
  rw [← soComplexMatrix_inverse,← soComplexMatrix_mul,mul_inv_cancel,soComplexMatrix_one]

theorem soComplexMatrix_conjTranspose {N : ℕ} (g : SO N) :
    (soComplexMatrix g)ᴴ=(soComplexMatrix g).transpose := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,soComplexMatrix_apply,Complex.star_def,
    Complex.conj_ofReal]

@[simp] theorem soComplexMatrix_det {N : ℕ} (g : SO N) : (soComplexMatrix g).det=1 := by
  change ((algebraMap ℝ ℂ).mapMatrix (soMatrix g)).det=1
  rw [← RingHom.map_det,soMatrix_det,map_one]

def soSymplecticDouble {N : ℕ} (g : SO N) : Sp (2*N) := by
  let A := soComplexMatrix g
  let B : SpMatrix (2*N) := Matrix.fromBlocks A 0 0 A
  have hL : A.transpose*A=1 := soComplexMatrix_transpose_mul g
  have hR : A*A.transpose=1 := soComplexMatrix_mul_transpose g
  have hstar : Aᴴ=A.transpose := soComplexMatrix_conjTranspose g
  refine ⟨⟨B,?_,?_⟩,?_⟩
  · change Bᴴ*B=1
    simp only [B,Matrix.fromBlocks_conjTranspose,conjTranspose_zero,hstar,
      Matrix.fromBlocks_multiply,mul_zero,zero_mul,zero_add,add_zero,hL]
    exact Matrix.fromBlocks_one
  · change B*Bᴴ=1
    simp only [B,Matrix.fromBlocks_conjTranspose,conjTranspose_zero,hstar,
      Matrix.fromBlocks_multiply,mul_zero,zero_mul,zero_add,add_zero,hR]
    exact Matrix.fromBlocks_one
  · change B*Matrix.J (Fin (2*N)) ℂ*B.transpose=Matrix.J (Fin (2*N)) ℂ
    simp only [B,Matrix.J,Matrix.fromBlocks_transpose,transpose_zero,Matrix.fromBlocks_multiply,
      mul_zero,zero_mul,mul_one,mul_neg,neg_mul,zero_add,add_zero,hR,neg_zero]

theorem soSymplecticDouble_charpoly {N : ℕ} (g : SO N) :
    (spMatrix (soSymplecticDouble g)).charpoly=(soComplexMatrix g).charpoly*(soComplexMatrix g).charpoly := by
  change (Matrix.fromBlocks (soComplexMatrix g) 0 0 (soComplexMatrix g)).charpoly=_
  rw [Matrix.charpoly_fromBlocks_zero₁₂]

theorem soSymplecticDouble_tracePower {N : ℕ} (g : SO N) (k : ℕ) :
    ((spMatrix (soSymplecticDouble g))^k).trace=2*soTracePower g k := by
  change ((Matrix.fromBlocks (soComplexMatrix g) 0 0 (soComplexMatrix g))^k).trace=_
  rw [Matrix.fromBlocks_diagonal_pow]
  simp only [Matrix.trace,Matrix.diag,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂]
  change (soComplexMatrix g^k).trace+(soComplexMatrix g^k).trace=2*soTracePower g k
  unfold soTracePower
  ring

end BaileyKeating.Analytic
