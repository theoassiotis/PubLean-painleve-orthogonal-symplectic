import BaileyKeating.SpectralTracePolynomialAction

/-! # The actual Casimir eigenvalue and Haar vanishing of every nonzero source GT signature -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory BaileyKeating.TypeC

theorem spTracePower_eq_eval_spectral {m : ℕ} (g : Sp m) (k : ℕ) :
    spTracePower g k = MvPolynomial.aeval
      (spectralCoordinate (fun i => Circle.toUnits (spEigenphases g i))) (chebyshevTracePower m k) := by
  obtain ⟨h, hg⟩ := spEigenphases_spec g
  calc
    _ = spTracePower (spTorus (spEigenphases g)) k :=
      (congrArg (fun a : Sp m => spTracePower a k) hg).trans (spTracePower_conjugate h _ k)
    _ = ∑ i, ((spEigenphases g i : ℂ)^k + ((spEigenphases g i : ℂ)⁻¹)^k) :=
      spTracePower_torus _ k
    _ = _ := (eval_chebyshevTracePower (fun i => Circle.toUnits (spEigenphases g i)) k).symm

theorem spGTClassFunction_eq_eval_spectral {m N : ℕ} (lam : RectanglePartition m N) (g : Sp m) :
    spGTClassFunction lam g = MvPolynomial.aeval
      (spectralCoordinate (fun i => Circle.toUnits (spEigenphases g i))) (gtSpectralPolynomial lam) := by
  exact (eval_gtSpectralPolynomial lam (fun i => Circle.toUnits (spEigenphases g i))).symm

/-- The original all-signature GT function is an eigenfunction of the actual polynomial Casimir. -/
theorem eval_spPolynomialCasimir_gtOrdinaryMatrixPolynomial {m N : ℕ}
    (lam : RectanglePartition m N) (g : Sp m) :
    MvPolynomial.aeval (fun ij : SpIndex m × SpIndex m => spMatrix g ij.1 ij.2)
      (spPolynomialCasimir (spGTOrdinaryMatrixPolynomial lam)) =
      -(gtCasimirEigenvalue lam : ℂ) * spGTClassFunction lam g := by
  obtain ⟨n, d, p, hp, hm⟩ := exists_gt_finiteTraceExpression lam
  have hs : spectralTraceCasimirPolynomial m d p =
      -(gtCasimirEigenvalue lam : ℂ) • gtSpectralPolynomial lam := by
    apply mul_left_cancel₀ (spectralWeylAlternant_det_ne_zero m)
    calc
      _ = spectralRadialNumerator (spectralWeylAlternant m).det
          (MvPolynomial.aeval (fun a => chebyshevTracePower m (d a)) p) :=
        (spectralRadialNumerator_traceSubstitution m d p).symm
      _ = -(gtCasimirEigenvalue lam : ℂ) •
          ((spectralWeylAlternant m).det * gtSpectralPolynomial lam) := by
        rw [hp, gtSpectralPolynomial_radialNumerator]
      _ = _ := by rw [mul_smul_comm]
  let y := spectralCoordinate (fun i => Circle.toUnits (spEigenphases g i))
  have hv : (fun k => MvPolynomial.aeval y (chebyshevTracePower m k)) = spTracePower g :=
    funext (fun k => (spTracePower_eq_eval_spectral g k).symm)
  calc
    _ = traceCasimirEval (spTracePower g) d p := by
      rw [← hm, eval_spPolynomialCasimir_traceSubstitution]
    _ = MvPolynomial.aeval y (spectralTraceCasimirPolynomial m d p) := by
      rw [eval_spectralTraceCasimirPolynomial, hv]
    _ = -(gtCasimirEigenvalue lam : ℂ) * MvPolynomial.aeval y (gtSpectralPolynomial lam) := by
      rw [hs, map_smul, smul_eq_mul]
    _ = _ := by rw [← spGTClassFunction_eq_eval_spectral]

/-- Every nonzero source GT signature has zero average under actual probability Haar measure. -/
theorem spGTHaarAverage_eq_zero {m N : ℕ} (lam : RectanglePartition m N)
    (h : lam ≠ zeroSignature m N) : spGTHaarAverage lam = 0 := by
  have hi := integral_spPolynomialCasimir_eq_zero (spGTOrdinaryMatrixPolynomial lam)
  simp_rw [eval_spPolynomialCasimir_gtOrdinaryMatrixPolynomial] at hi
  rw [MeasureTheory.integral_const_mul] at hi
  change -(gtCasimirEigenvalue lam : ℂ) * spGTHaarAverage lam = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr (gtCasimirEigenvalue_complex_ne_zero lam h))

end BaileyKeating.Analytic
