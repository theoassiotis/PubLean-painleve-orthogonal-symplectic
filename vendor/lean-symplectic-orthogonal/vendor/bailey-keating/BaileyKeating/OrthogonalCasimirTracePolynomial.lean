import BaileyKeating.OrthogonalCasimirChain
import BaileyKeating.OrthogonalGTClassFunction
import BaileyKeating.CasimirTracePolynomialAction

/-! # The actual Casimir on arbitrary finite polynomials in ordinary traces -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory BaileyKeating.TypeC

/-- The diagonal coefficient in ordinary trace coordinates, including the `p₀` terms. -/
def soTraceCasimirDrift (v : ℕ → ℂ) (k : ℕ) : ℂ :=
  (k : ℂ) * ∑ r ∈ Finset.range k, (v (Int.natAbs ((r : ℤ) - ((k-r : ℕ) : ℤ))) -
    v r * v (k-r))

/-- A finite polynomial expression; the trace degrees need not be distinct. -/
def soTraceCasimirEval {ι : Type*} [Fintype ι] (v : ℕ → ℂ) (d : ι → ℕ)
    (p : MvPolynomial ι ℂ) : ℂ :=
  (∑ i, soTraceCasimirDrift v (d i) *
    MvPolynomial.aeval (fun i => v (d i)) (MvPolynomial.pderiv i p)) +
  ∑ i, ∑ j, traceCasimirCovariance v (d i) (d j) *
    MvPolynomial.aeval (fun i => v (d i)) (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))

theorem eval_soPolynomialCasimir_traceSubstitution {N : ℕ} {ι : Type*} [Fintype ι]
    (g : SO N) (d : ι → ℕ) (p : MvPolynomial ι ℂ) :
    MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2)
      (soPolynomialCasimir (MvPolynomial.aeval (fun i => soMatrixTracePolynomial N (d i)) p)) =
      soTraceCasimirEval (soTracePower g) d p := by
  have hc (q : MvPolynomial ι ℂ) :
      MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2)
        (MvPolynomial.aeval (fun i => soMatrixTracePolynomial N (d i)) q) =
      MvPolynomial.aeval (fun i => soTracePower g (d i)) q := by
    rw [MvPolynomial.comp_aeval_apply]
    simp only [soMatrixTracePolynomial, eval_matrixTracePower, soTracePower]
  have hg (a b : ℕ) :
      MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2)
        (soPolynomialGamma (soMatrixTracePolynomial N a) (soMatrixTracePolynomial N b)) =
        traceCasimirCovariance (soTracePower g) a b := by
    rw [eval_soPolynomialGamma_tracePowers_SO]
    unfold traceCasimirCovariance
    ring
  simp only [soPolynomialCasimir_aeval, map_add, map_sum, map_mul,
    eval_soPolynomialCasimir_tracePower_SO, hg, hc,
    soTraceCasimirEval, soTraceCasimirDrift]

theorem integral_soTraceCasimirEval_eq_zero {N : ℕ} {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : MvPolynomial ι ℂ) :
    (∫ g : SO N, soTraceCasimirEval (soTracePower g) d p ∂soHaar N) = 0 := by
  have h := integral_soPolynomialCasimir_eq_zero
    (MvPolynomial.aeval (fun i => soMatrixTracePolynomial N (d i)) p)
  simpa only [eval_soPolynomialCasimir_traceSubstitution] using h

/-- The existing GT expression is a finite trace substitution with its exact spectral specification. -/
theorem exists_soGT_finiteTraceExpression {m N : ℕ} (lam : RectanglePartition m N) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ),
      MvPolynomial.aeval (fun i => chebyshevTracePower m (d i)) p = TypeD.gtSpectralPolynomial lam ∧
      MvPolynomial.aeval (fun i => soMatrixTracePolynomial m (d i)) p =
        soGTOrdinaryMatrixPolynomial lam := by
  obtain ⟨n, d, _hd, p, hp⟩ := (TypeD.gtOrdinaryTracePolynomial lam).exists_fin_rename
  refine ⟨n, d, p, ?_, ?_⟩
  · have h := TypeD.gtOrdinaryTracePolynomial_spec lam
    rw [hp, MvPolynomial.aeval_rename] at h
    exact h
  · unfold soGTOrdinaryMatrixPolynomial
    rw [hp, MvPolynomial.aeval_rename]
    rfl

end BaileyKeating.Analytic
