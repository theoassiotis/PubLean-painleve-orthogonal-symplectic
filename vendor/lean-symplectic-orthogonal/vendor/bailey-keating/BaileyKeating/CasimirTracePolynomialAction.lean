import BaileyKeating.PolynomialCasimirChain

/-! # The actual Casimir on arbitrary finite polynomials in ordinary traces -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory BaileyKeating.TypeC

/-- The diagonal coefficient in ordinary trace coordinates, including the `p₀` terms. -/
def traceCasimirDrift (v : ℕ → ℂ) (k : ℕ) : ℂ :=
  -(k : ℂ) * ∑ r ∈ Finset.range k, (v r * v (k-r) +
    v (Int.natAbs ((r : ℤ) - ((k-r : ℕ) : ℤ))))

/-- The mixed coefficient in the same normalization as the actual Casimir. -/
def traceCasimirCovariance (v : ℕ → ℂ) (a b : ℕ) : ℂ :=
  (a : ℂ) * (b : ℂ) * (-v (a+b) + v (Int.natAbs ((a : ℤ) - b)))

/-- A finite polynomial expression; the trace degrees need not be distinct. -/
def traceCasimirEval {ι : Type*} [Fintype ι] (v : ℕ → ℂ) (d : ι → ℕ)
    (p : MvPolynomial ι ℂ) : ℂ :=
  (∑ i, traceCasimirDrift v (d i) *
    MvPolynomial.aeval (fun i => v (d i)) (MvPolynomial.pderiv i p)) +
  ∑ i, ∑ j, traceCasimirCovariance v (d i) (d j) *
    MvPolynomial.aeval (fun i => v (d i)) (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))

theorem eval_spPolynomialCasimir_traceSubstitution {N : ℕ} {ι : Type*} [Fintype ι]
    (g : Sp N) (d : ι → ℕ) (p : MvPolynomial ι ℂ) :
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2)
      (spPolynomialCasimir (MvPolynomial.aeval (fun i => spMatrixTracePolynomial N (d i)) p)) =
      traceCasimirEval (spTracePower g) d p := by
  have hc (q : MvPolynomial ι ℂ) :
      MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2)
        (MvPolynomial.aeval (fun i => spMatrixTracePolynomial N (d i)) q) =
      MvPolynomial.aeval (fun i => spTracePower g (d i)) q := by
    rw [MvPolynomial.comp_aeval_apply]
    simp only [spMatrixTracePolynomial, eval_matrixTracePower, spTracePower]
  simp only [spPolynomialCasimir_aeval, map_add, map_sum, map_mul,
    eval_spPolynomialCasimir_tracePower_sp, eval_spPolynomialGamma_tracePowers_sp, hc,
    traceCasimirEval, traceCasimirDrift, traceCasimirCovariance]

theorem integral_traceCasimirEval_eq_zero {N : ℕ} {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : MvPolynomial ι ℂ) :
    (∫ g : Sp N, traceCasimirEval (spTracePower g) d p ∂spHaar N) = 0 := by
  have h := integral_spPolynomialCasimir_eq_zero
    (MvPolynomial.aeval (fun i => spMatrixTracePolynomial N (d i)) p)
  simpa only [eval_spPolynomialCasimir_traceSubstitution] using h

/-- The existing GT expression is a finite trace substitution with its exact spectral specification. -/
theorem exists_gt_finiteTraceExpression {m N : ℕ} (lam : RectanglePartition m N) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ),
      MvPolynomial.aeval (fun i => chebyshevTracePower m (d i)) p = gtSpectralPolynomial lam ∧
      MvPolynomial.aeval (fun i => spMatrixTracePolynomial m (d i)) p =
        spGTOrdinaryMatrixPolynomial lam := by
  obtain ⟨n, d, _hd, p, hp⟩ := (gtOrdinaryTracePolynomial lam).exists_fin_rename
  refine ⟨n, d, p, ?_, ?_⟩
  · have h := gtOrdinaryTracePolynomial_spec lam
    rw [hp, MvPolynomial.aeval_rename] at h
    exact h
  · unfold spGTOrdinaryMatrixPolynomial
    rw [hp, MvPolynomial.aeval_rename]
    rfl

end BaileyKeating.Analytic
