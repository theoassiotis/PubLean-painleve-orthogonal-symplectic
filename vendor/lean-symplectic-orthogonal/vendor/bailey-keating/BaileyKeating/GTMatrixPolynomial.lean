import BaileyKeating.GTTracePolynomial
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # A holomorphic matrix-entry polynomial for every actual GT class function -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix BaileyKeating.TypeC Finset

theorem det_spTorus {N : ℕ} (z : Fin N → Circle) : (spMatrix (spTorus z)).det = 1 := by
  simp only [spMatrix_torus, spTorusMatrix, Matrix.fromBlocks_diagonal, Matrix.det_diagonal,
    Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  have hz : star (z i : ℂ) = (z i : ℂ)⁻¹ := (Circle.coe_inv_eq_conj (z i)).symm
  change (z i : ℂ) * star (z i : ℂ) = 1
  rw [hz, mul_inv_cancel₀ (Circle.coe_ne_zero (z i))]

theorem det_spMatrix {N : ℕ} (g : Sp N) : (spMatrix g).det = 1 := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus N g
  have hi : spMatrix h * spMatrix h⁻¹ = 1 := by
    change spMatrix (h * h⁻¹) = 1
    rw [mul_inv_cancel]
    rfl
  change (spMatrix h * spMatrix (spTorus z) * spMatrix h⁻¹).det = 1
  rw [Matrix.det_mul_right_comm, hi, one_mul, det_spTorus]

theorem spMatrix_inverse_eq_adjugate {N : ℕ} (g : Sp N) :
    spMatrix g⁻¹ = (spMatrix g).adjugate := by
  have hi : spMatrix g⁻¹ * spMatrix g = 1 := by
    change spMatrix (g⁻¹ * g) = 1
    rw [inv_mul_cancel]
    rfl
  calc
    _ = spMatrix g⁻¹ * (spMatrix g * (spMatrix g).adjugate) := by
      rw [Matrix.mul_adjugate, det_spMatrix, one_smul, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hi, one_mul]

def spPowerSumMatrixPolynomial (N k : ℕ) : MvPolynomial (SpIndex N × SpIndex N) ℂ :=
  MvPolynomial.C (2 : ℂ)⁻¹ *
    ((Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ +
      (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ).adjugate) ^ k).trace

theorem eval_spPowerSumMatrixPolynomial {N : ℕ} (g : Sp N) (k : ℕ) :
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2)
      (spPowerSumMatrixPolynomial N k) = spSpectralPowerSum g k := by
  let f : MvPolynomial (SpIndex N × SpIndex N) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2)
  let V := Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ
  have hV : f.mapMatrix V = spMatrix g := Matrix.mvPolynomialX_mapMatrix_aeval ℂ _
  have ht : f (((V + V.adjugate) ^ k).trace) =
      ((spMatrix g + spMatrix g⁻¹) ^ k).trace := by
    rw [AddMonoidHom.map_trace]
    change (f.mapMatrix ((V + V.adjugate) ^ k)).trace = _
    rw [map_pow, map_add, f.map_adjugate, hV, ← spMatrix_inverse_eq_adjugate]
  change f (MvPolynomial.C (2 : ℂ)⁻¹ * ((V + V.adjugate) ^ k).trace) = _
  rw [map_mul, MvPolynomial.aeval_C, ht]
  change (2 : ℂ)⁻¹ * ((spMatrix g + spMatrix g⁻¹) ^ k).trace = _
  unfold spSpectralPowerSum
  ring

/-- A finite polynomial in the entries of the actual matrix, with no eigenvalue choice. -/
def spGTMatrixPolynomial {m N : ℕ} (lam : RectanglePartition m N) :
    MvPolynomial (SpIndex m × SpIndex m) ℂ :=
  MvPolynomial.aeval (spPowerSumMatrixPolynomial m) (gtPowerSumPolynomial lam)

theorem spGTClassFunction_eq_matrixPolynomial {m N : ℕ} (lam : RectanglePartition m N)
    (g : Sp m) :
    spGTClassFunction lam g =
      MvPolynomial.aeval (fun ij : SpIndex m × SpIndex m => spMatrix g ij.1 ij.2)
        (spGTMatrixPolynomial lam) := by
  unfold spGTMatrixPolynomial
  rw [MvPolynomial.comp_aeval_apply]
  simp only [eval_spPowerSumMatrixPolynomial]
  exact spGTClassFunction_eq_tracePolynomial lam g

end BaileyKeating.Analytic
