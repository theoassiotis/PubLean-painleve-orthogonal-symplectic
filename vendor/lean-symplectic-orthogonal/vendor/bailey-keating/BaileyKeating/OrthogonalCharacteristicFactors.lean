import BaileyKeating.OrthogonalGTClassFunction
import BaileyKeating.OrthogonalJointHaar
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Characteristic factors of an actual SO matrix from its paired roots -/
noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

theorem eval_charpolyRev_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) :
    Polynomial.eval z A.charpolyRev = (1-z • A).det := by
  rw [Matrix.charpolyRev,← Polynomial.coe_evalRingHom,RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply]
  split_ifs <;> simp only [Polynomial.eval_one,Polynomial.eval_zero] <;> ring

theorem det_one_sub_smul_eq_of_charpoly_eq {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (h : A.charpoly=B.charpoly) (z : ℂ) :
    (1-z • A).det=(1-z • B).det := by
  rw [← eval_charpolyRev_at,← eval_charpolyRev_at,← Matrix.reverse_charpoly,
    ← Matrix.reverse_charpoly,h]

theorem charDetSO_eq_paired_factors {N : ℕ} (g : SO N) (x : Fin N → ℂˣ)
    (hx : (soComplexMatrix g).charpoly.roots =
      tupleRoots (fun i => (x i : ℂ))+tupleRoots (fun i => (x i : ℂ)⁻¹)) (z : ℂ) :
    charDetSO g z = ∏ i, (1-z*(x i : ℂ)) * (1-z*(x i : ℂ)⁻¹) := by
  let d : Fin N ⊕ Fin N → ℂ := Sum.elim (fun i => (x i : ℂ)) (fun i => (x i : ℂ)⁻¹)
  let B := Matrix.diagonal d
  have hr : B.charpoly.roots=(soComplexMatrix g).charpoly.roots := by
    rw [roots_charpoly_diagonal,hx]
    simp only [tupleRoots_eq_sum,Fintype.sum_sum_type]
    rfl
  have hc : (soComplexMatrix g).charpoly=B.charpoly := by
    rw [(IsAlgClosed.splits (soComplexMatrix g).charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic _),
      (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic B), hr]
  rw [charDetSO,det_one_sub_smul_eq_of_charpoly_eq _ B hc z]
  have he : (1-z • B) = Matrix.diagonal (fun i => 1-z*d i) := by
    rw [show (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)=Matrix.diagonal (fun _ => 1) from rfl]
    rw [show z • B=Matrix.diagonal (fun i => z*d i) from (Matrix.diagonal_smul _ _).symm,
      ← Matrix.diagonal_sub]
  rw [he,Matrix.det_diagonal,Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  rfl

end BaileyKeating.Analytic
