import BaileyKeating.OrthogonalSpectralTracePolynomial

/-! # Actual SO Casimir eigenfunctions and Haar averages of all signed GT sums

The eigenfunction is evaluated on the actual compact SO matrix group. The
spectral polynomial and ordinary-trace lift both come from the literal signed
GT sum; no representation-theoretic orthogonality is assumed.
-/
noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory
open TypeC (RectanglePartition)

/-- The all-signature signed GT function is an eigenfunction of the actual SO Casimir. -/
theorem eval_soPolynomialCasimir_gtOrdinaryMatrixPolynomial {m N : ℕ}
    (lam : RectanglePartition m N) (g : SO m) :
    MvPolynomial.aeval (fun ij : SOIndex m × SOIndex m => soComplexMatrix g ij.1 ij.2)
      (soPolynomialCasimir (soGTOrdinaryMatrixPolynomial lam)) =
      -(TypeD.casimirEigenvalue lam : ℂ) * soGTClassFunction lam g := by
  obtain ⟨n,d,p,hp,hm⟩ := exists_soGT_finiteTraceExpression lam
  have hs : TypeD.spectralTraceCasimirPolynomial m d p =
      -(TypeD.casimirEigenvalue lam : ℂ) • TypeD.gtSpectralPolynomial lam := by
    apply mul_left_cancel₀ (TypeD.spectralDenominatorPolynomial_ne_zero m)
    calc
      _ = TypeD.spectralRadialNumerator (TypeD.spectralDenominatorPolynomial m)
          (MvPolynomial.aeval (fun a => TypeC.chebyshevTracePower m (d a)) p) :=
        (TypeD.spectralRadialNumerator_traceSubstitution m d p).symm
      _ = -(TypeD.casimirEigenvalue lam : ℂ) •
          (TypeD.spectralDenominatorPolynomial m * TypeD.gtSpectralPolynomial lam) := by
        rw [hp,TypeD.gtSpectralPolynomial_radialNumerator]
      _ = _ := by rw [mul_smul_comm]
  obtain ⟨y,hy⟩ := exists_so_trace_spectral m g
  have hv : (fun k => MvPolynomial.aeval y (TypeC.chebyshevTracePower m k)) = soTracePower g :=
    funext (fun k => (hy k).symm)
  calc
    _ = soTraceCasimirEval (soTracePower g) d p := by
      rw [← hm,eval_soPolynomialCasimir_traceSubstitution]
    _ = MvPolynomial.aeval y (TypeD.spectralTraceCasimirPolynomial m d p) := by
      rw [TypeD.eval_spectralTraceCasimirPolynomial,hv]
    _ = -(TypeD.casimirEigenvalue lam : ℂ) * MvPolynomial.aeval y (TypeD.gtSpectralPolynomial lam) := by
      rw [hs,map_smul,smul_eq_mul]
    _ = _ := by rw [← soGTClassFunction_eq_eval_spectral lam g y hy]

/-- Nonzero signatures have zero mean under actual probability Haar measure on SO. -/
theorem soGTHaarAverage_eq_zero {m N : ℕ} (lam : RectanglePartition m N)
    (h : lam ≠ TypeC.zeroSignature m N) : soGTHaarAverage lam = 0 := by
  have hi := integral_soPolynomialCasimir_eq_zero (soGTOrdinaryMatrixPolynomial lam)
  simp_rw [eval_soPolynomialCasimir_gtOrdinaryMatrixPolynomial] at hi
  rw [integral_const_mul] at hi
  change -(TypeD.casimirEigenvalue lam : ℂ) * soGTHaarAverage lam = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (ne_of_gt (TypeD.casimirEigenvalue_pos lam h))))

end BaileyKeating.Analytic

namespace BaileyKeating.TypeD
open Matrix Finset

theorem gtSpectralPolynomial_zeroSignature (m N : ℕ) :
    gtSpectralPolynomial (TypeC.zeroSignature m N) = 1 := by
  have hd : characterDegree (TypeC.zeroSignature m N) = fun i : Fin m => m-1-i.val := by
    funext i
    simp [characterDegree,TypeC.zeroSignature]
  have h := gtSpectralPolynomial_alternant (TypeC.zeroSignature m N)
  rw [hd] at h
  apply mul_left_cancel₀ (spectralDenominatorPolynomial_ne_zero m)
  simpa only [mul_one,spectralDenominatorPolynomial] using h
end BaileyKeating.TypeD

namespace BaileyKeating.Analytic
open MeasureTheory

theorem soGTClassFunction_zeroSignature (m N : ℕ) (g : SO m) :
    soGTClassFunction (TypeC.zeroSignature m N) g = 1 := by
  obtain ⟨y,hy⟩ := exists_so_trace_spectral m g
  rw [soGTClassFunction_eq_eval_spectral _ g y hy,TypeD.gtSpectralPolynomial_zeroSignature,map_one]

theorem soGTHaarAverage_zeroSignature (m N : ℕ) :
    soGTHaarAverage (TypeC.zeroSignature m N) = 1 := by
  simp [soGTHaarAverage,soGTClassFunction_zeroSignature]

/-- The complete all-rank average, with the trivial signature normalized to one. -/
theorem soGTHaarAverage_eq {m N : ℕ} (lam : TypeC.RectanglePartition m N) :
    soGTHaarAverage lam = if lam = TypeC.zeroSignature m N then 1 else 0 := by
  split_ifs with h
  · subst lam
    exact soGTHaarAverage_zeroSignature m N
  · exact soGTHaarAverage_eq_zero lam h
end BaileyKeating.Analytic
