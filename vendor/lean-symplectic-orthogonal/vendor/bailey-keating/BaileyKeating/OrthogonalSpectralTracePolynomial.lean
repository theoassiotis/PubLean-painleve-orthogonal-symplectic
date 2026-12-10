import BaileyKeating.OrthogonalSpectralRadialChain
import BaileyKeating.SpectralTracePolynomialAction

/-! # The full polynomial bridge from ordinary traces to the spectral radial numerator -/

noncomputable section
namespace BaileyKeating.TypeD
open Finset MvPolynomial

variable {τ : Type*} [Fintype τ]

def spectralTraceCasimirPolynomial (m : ℕ) (d : τ → ℕ) (p : MvPolynomial τ ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (∑ a, spectralTraceDriftPolynomial m (d a) *
    MvPolynomial.aeval (fun a => TypeC.chebyshevTracePower m (d a)) (MvPolynomial.pderiv a p)) +
  ∑ a, ∑ b, TypeC.spectralCovariance (TypeC.chebyshevTracePower m (d a)) (TypeC.chebyshevTracePower m (d b)) *
    MvPolynomial.aeval (fun a => TypeC.chebyshevTracePower m (d a)) (MvPolynomial.pderiv b (MvPolynomial.pderiv a p))

theorem spectralRadialNumerator_traceSubstitution (m : ℕ) (d : τ → ℕ) (p : MvPolynomial τ ℂ) :
    spectralRadialNumerator (spectralDenominatorPolynomial m)
      (MvPolynomial.aeval (fun a => TypeC.chebyshevTracePower m (d a)) p) =
      (spectralDenominatorPolynomial m) * spectralTraceCasimirPolynomial m d p := by
  rw [spectralRadialNumerator_aeval]
  simp only [spectralRadialNumerator_chebyshevTracePower, spectralTraceCasimirPolynomial,
    mul_add, Finset.mul_sum, mul_assoc]

theorem eval_spectralTraceCasimirPolynomial (m : ℕ) (d : τ → ℕ) (p : MvPolynomial τ ℂ)
    (y : Fin m → ℂ) :
    MvPolynomial.aeval y (spectralTraceCasimirPolynomial m d p) =
      BaileyKeating.Analytic.soTraceCasimirEval
        (fun k => MvPolynomial.aeval y (TypeC.chebyshevTracePower m k)) d p := by
  have hc (q : MvPolynomial τ ℂ) :
      MvPolynomial.aeval y (MvPolynomial.aeval (fun a => TypeC.chebyshevTracePower m (d a)) q) =
      MvPolynomial.aeval (fun a => MvPolynomial.aeval y (TypeC.chebyshevTracePower m (d a))) q := by
    rw [MvPolynomial.comp_aeval_apply]
  simp only [spectralTraceCasimirPolynomial, map_add, map_sum, map_mul, hc,
    eval_spectralTraceDriftPolynomial, TypeC.eval_spectralTraceCovariance,
    BaileyKeating.Analytic.soTraceCasimirEval]

end BaileyKeating.TypeD
