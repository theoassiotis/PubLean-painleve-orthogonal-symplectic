import BaileyKeating.OrthogonalRootPairing
import BaileyKeating.OrthogonalGTSpectralPolynomial

/-! # Actual SO class functions obtained from the literal signed GT sum

The ordinary-trace lift is derived from the finite GT sum. Its evaluation on
SO agrees with that sum for every inverse-paired enumeration of the spectrum.
-/
noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory
open TypeC (RectanglePartition)

def soGTClassFunction {m N : ℕ} (lam : RectanglePartition m N) (g : SO m) : ℂ :=
  MvPolynomial.aeval (soTracePower g) (TypeD.gtOrdinaryTracePolynomial lam)

def soGTOrdinaryMatrixPolynomial {m N : ℕ} (lam : RectanglePartition m N) :
    MvPolynomial (SOIndex m × SOIndex m) ℂ :=
  MvPolynomial.aeval (soMatrixTracePolynomial m) (TypeD.gtOrdinaryTracePolynomial lam)

theorem soGTClassFunction_eq_ordinaryMatrixPolynomial {m N : ℕ}
    (lam : RectanglePartition m N) (g : SO m) :
    soGTClassFunction lam g = MvPolynomial.aeval
      (fun ij : SOIndex m × SOIndex m => soComplexMatrix g ij.1 ij.2)
      (soGTOrdinaryMatrixPolynomial lam) := by
  unfold soGTOrdinaryMatrixPolynomial
  rw [MvPolynomial.comp_aeval_apply]
  simp only [soMatrixTracePolynomial,eval_matrixTracePower]
  rfl

theorem continuous_soGTClassFunction {m N : ℕ} (lam : RectanglePartition m N) :
    Continuous (soGTClassFunction lam) := by
  have he : soGTClassFunction lam = soPolynomialFunction (soGTOrdinaryMatrixPolynomial lam) :=
    by
      funext g
      rw [soPolynomialFunction_apply,soGTClassFunction_eq_ordinaryMatrixPolynomial]
  rw [he]
  exact ContinuousMap.continuous _

theorem soTracePower_conjugate {m : ℕ} (h g : SO m) (k : ℕ) :
    soTracePower (h*g*h⁻¹) k = soTracePower g k := by
  have hav : soComplexMatrix h * soComplexMatrix h⁻¹ = 1 := by
    rw [← soComplexMatrix_mul,mul_inv_cancel,soComplexMatrix_one]
  have hva : soComplexMatrix h⁻¹ * soComplexMatrix h = 1 := by
    rw [← soComplexMatrix_mul,inv_mul_cancel,soComplexMatrix_one]
  simp only [soTracePower,soComplexMatrix_mul]
  rw [matrix_conjugate_pow _ _ _ hav hva,Matrix.trace_mul_cycle,hva,one_mul]

theorem soGTClassFunction_conjugate {m N : ℕ} (lam : RectanglePartition m N) (h g : SO m) :
    soGTClassFunction lam (h*g*h⁻¹) = soGTClassFunction lam g := by
  have he : soTracePower (h*g*h⁻¹)=soTracePower g := funext (soTracePower_conjugate h g)
  simp only [soGTClassFunction,he]

theorem soGTClassFunction_eq_eval_spectral {m N : ℕ} (lam : RectanglePartition m N)
    (g : SO m) (y : Fin m → ℂ)
    (hy : ∀ k,soTracePower g k=MvPolynomial.aeval y (TypeC.chebyshevTracePower m k)) :
    soGTClassFunction lam g = MvPolynomial.aeval y (TypeD.gtSpectralPolynomial lam) := by
  rw [← TypeD.gtOrdinaryTracePolynomial_spec,MvPolynomial.comp_aeval_apply]
  simp only [soGTClassFunction,← hy]

theorem soGTClassFunction_eq_gt_of_paired_roots {m N : ℕ} (lam : RectanglePartition m N)
    (g : SO m) (x : Fin m → ℂˣ)
    (hx : (soComplexMatrix g).charpoly.roots =
      tupleRoots (fun i => (x i : ℂ))+tupleRoots (fun i => (x i : ℂ)⁻¹)) :
    soGTClassFunction lam g=Orthogonal.gtOrthogonalSchur lam x := by
  have ht (k : ℕ) : soTracePower g k =
      MvPolynomial.aeval (TypeC.spectralCoordinate x) (TypeC.chebyshevTracePower m k) := by
    rw [soTracePower_eq_roots,hx,Multiset.map_add,Multiset.sum_add,
      tupleRoots_sum_map,tupleRoots_sum_map,← sum_add_distrib]
    exact (TypeC.eval_chebyshevTracePower x k).symm
  rw [soGTClassFunction_eq_eval_spectral lam g _ ht]
  exact TypeD.eval_gtSpectralPolynomial lam x

theorem exists_soGTClassFunction_eq_gt {m N : ℕ} (lam : RectanglePartition m N) (g : SO m) :
    ∃ x : Fin m → ℂˣ,(soComplexMatrix g).charpoly.roots =
      tupleRoots (fun i => (x i : ℂ))+tupleRoots (fun i => (x i : ℂ)⁻¹) ∧
      soGTClassFunction lam g=Orthogonal.gtOrthogonalSchur lam x := by
  obtain ⟨x,hx⟩ := exists_so_paired_roots m g
  exact ⟨x,hx,soGTClassFunction_eq_gt_of_paired_roots lam g x hx⟩

def soGTHaarAverage {m N : ℕ} (lam : RectanglePartition m N) : ℂ :=
  ∫ g : SO m,soGTClassFunction lam g ∂soHaar m

end BaileyKeating.Analytic
