import BaileyKeating.GTPowerSumPolynomial
import BaileyKeating.GTClassFunctions

/-! # Actual spectral GT class functions as polynomials in matrix traces -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix BaileyKeating.TypeC

@[simp] theorem spMatrix_inverse {N : ℕ} (g : Sp N) :
    spMatrix g⁻¹ = (spMatrix g)ᴴ := rfl

/-- Power sums of the inverse-pair spectral coordinates, computed from the actual matrix. -/
def spSpectralPowerSum {N : ℕ} (g : Sp N) (k : ℕ) : ℂ :=
  ((spMatrix g + spMatrix g⁻¹) ^ k).trace / 2

theorem matrix_conjugate_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B V : Matrix ι ι ℂ) (hAV : A * V = 1) (hVA : V * A = 1) (k : ℕ) :
    (A * B * V) ^ k = A * B ^ k * V := by
  induction k with
  | zero => simp only [pow_zero, mul_one, hAV]
  | succ k ih =>
    rw [pow_succ, ih]
    calc
      _ = A * (B ^ k * (V * A) * B) * V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVA, mul_one, ← pow_succ]

theorem spSpectralPowerSum_conjugate {N : ℕ} (a g : Sp N) (k : ℕ) :
    spSpectralPowerSum (a * g * a⁻¹) k = spSpectralPowerSum g k := by
  have hi : (a * g * a⁻¹)⁻¹ = a * g⁻¹ * a⁻¹ := by group
  have hAV : spMatrix a * spMatrix a⁻¹ = 1 := by
    change spMatrix (a * a⁻¹) = 1
    rw [mul_inv_cancel]
    rfl
  have hVA : spMatrix a⁻¹ * spMatrix a = 1 := by
    change spMatrix (a⁻¹ * a) = 1
    rw [inv_mul_cancel]
    rfl
  unfold spSpectralPowerSum
  rw [hi]
  change (((spMatrix a * spMatrix g * spMatrix a⁻¹) +
    (spMatrix a * spMatrix g⁻¹ * spMatrix a⁻¹)) ^ k).trace / 2 = _
  rw [← Matrix.add_mul, ← Matrix.mul_add, matrix_conjugate_pow _ _ _ hAV hVA,
    Matrix.trace_mul_cycle, hVA, one_mul]

theorem spSpectralPowerSum_torus {N : ℕ} (z : Fin N → Circle) (k : ℕ) :
    spSpectralPowerSum (spTorus z) k =
      ∑ j, (spectralCoordinate (fun i => Circle.toUnits (z i)) j) ^ k := by
  let y := spectralCoordinate (fun i => Circle.toUnits (z i))
  have hz (i : Fin N) : star (z i : ℂ) = (z i : ℂ)⁻¹ := (Circle.coe_inv_eq_conj (z i)).symm
  have hd : spMatrix (spTorus z) + spMatrix (spTorus z)⁻¹ =
      Matrix.diagonal (Sum.elim y y) := by
    rw [spMatrix_inverse]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [spMatrix_torus, spTorusMatrix, Matrix.diagonal_apply,
        y, spectralCoordinate, hz, add_comm]
    all_goals split_ifs <;> simp only [add_zero]
  unfold spSpectralPowerSum
  rw [hd, Matrix.diagonal_pow, Matrix.trace_diagonal, Fintype.sum_sum_type]
  change ((∑ i, y i ^ k) + ∑ i, y i ^ k) / 2 = ∑ i, y i ^ k
  ring

/-- Every actual GT class function is a finite polynomial in actual matrix traces. -/
theorem spGTClassFunction_eq_tracePolynomial {m N : ℕ} (lam : RectanglePartition m N)
    (g : Sp m) :
    spGTClassFunction lam g =
      MvPolynomial.eval (spSpectralPowerSum g) (gtPowerSumPolynomial lam) := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus m g
  simp only [spGTClassFunction_conjugate_torus]
  have he : spSpectralPowerSum (h * spTorus z * h⁻¹) =
      fun k => ∑ j, spectralCoordinate (fun i => Circle.toUnits (z i)) j ^ k := by
    funext k
    rw [spSpectralPowerSum_conjugate, spSpectralPowerSum_torus]
  rw [he]
  let y := spectralCoordinate (fun i => Circle.toUnits (z i))
  have hc := congrArg (MvPolynomial.aeval y) (gtPowerSumPolynomial_spec lam)
  change (MvPolynomial.aeval y) (MvPolynomial.aeval (fun k => MvPolynomial.psum (Fin m) ℂ k)
    (gtPowerSumPolynomial lam)) = _ at hc
  rw [MvPolynomial.comp_aeval_apply] at hc
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X] at hc
  exact (eval_gtSpectralPolynomial lam (fun i => Circle.toUnits (z i))).symm.trans hc.symm

end BaileyKeating.Analytic
