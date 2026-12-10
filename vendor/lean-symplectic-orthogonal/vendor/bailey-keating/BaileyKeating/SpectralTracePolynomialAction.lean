import BaileyKeating.SpectralRadialChain

/-! # The full polynomial bridge from ordinary traces to the spectral radial numerator -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset MvPolynomial

variable {τ : Type*} [Fintype τ]

def spectralTraceCasimirPolynomial (m : ℕ) (d : τ → ℕ) (p : MvPolynomial τ ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (∑ a, spectralTraceDriftPolynomial m (d a) *
    MvPolynomial.aeval (fun a => chebyshevTracePower m (d a)) (MvPolynomial.pderiv a p)) +
  ∑ a, ∑ b, spectralCovariance (chebyshevTracePower m (d a)) (chebyshevTracePower m (d b)) *
    MvPolynomial.aeval (fun a => chebyshevTracePower m (d a)) (MvPolynomial.pderiv b (MvPolynomial.pderiv a p))

theorem spectralRadialNumerator_traceSubstitution (m : ℕ) (d : τ → ℕ) (p : MvPolynomial τ ℂ) :
    spectralRadialNumerator (spectralWeylAlternant m).det
      (MvPolynomial.aeval (fun a => chebyshevTracePower m (d a)) p) =
      (spectralWeylAlternant m).det * spectralTraceCasimirPolynomial m d p := by
  rw [spectralRadialNumerator_aeval]
  simp only [spectralRadialNumerator_chebyshevTracePower, spectralTraceCasimirPolynomial,
    mul_add, Finset.mul_sum, mul_assoc]

theorem eval_spectralTraceCovariance (m a b : ℕ) (y : Fin m → ℂ) :
    MvPolynomial.aeval y (spectralCovariance (chebyshevTracePower m a) (chebyshevTracePower m b)) =
      BaileyKeating.Analytic.traceCasimirCovariance
        (fun k => MvPolynomial.aeval y (chebyshevTracePower m k)) a b := by
  simp only [spectralCovariance_chebyshevTracePowers, map_smul, map_neg, map_add,
    smul_eq_mul, BaileyKeating.Analytic.traceCasimirCovariance]

theorem eval_spectralTraceCasimirPolynomial (m : ℕ) (d : τ → ℕ) (p : MvPolynomial τ ℂ)
    (y : Fin m → ℂ) :
    MvPolynomial.aeval y (spectralTraceCasimirPolynomial m d p) =
      BaileyKeating.Analytic.traceCasimirEval
        (fun k => MvPolynomial.aeval y (chebyshevTracePower m k)) d p := by
  have hc (q : MvPolynomial τ ℂ) :
      MvPolynomial.aeval y (MvPolynomial.aeval (fun a => chebyshevTracePower m (d a)) q) =
      MvPolynomial.aeval (fun a => MvPolynomial.aeval y (chebyshevTracePower m (d a))) q := by
    rw [MvPolynomial.comp_aeval_apply]
  simp only [spectralTraceCasimirPolynomial, map_add, map_sum, map_mul, hc,
    eval_spectralTraceDriftPolynomial, eval_spectralTraceCovariance,
    BaileyKeating.Analytic.traceCasimirEval]

end BaileyKeating.TypeC
