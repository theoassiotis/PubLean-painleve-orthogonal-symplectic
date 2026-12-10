import BaileyKeating.GTTracePolynomial
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Group.Integral

/-! # Continuous-function Haar integration and infinitesimal left invariance -/

noncomputable section
namespace BaileyKeating.Analytic
open MeasureTheory

/-- Probability Haar integration is a bounded complex linear functional. -/
def spHaarIntegralCLM (N : ℕ) : C(Sp N, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ g : Sp N, f g ∂spHaar N
      map_add' := fun f h => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f }
    1 (by
      intro f
      simpa using norm_integral_le_of_norm_le_const (μ := spHaar N) (f := fun g => f g)
        (Filter.Eventually.of_forall (fun g => f.norm_coe_le_norm g)))

@[simp] theorem spHaarIntegralCLM_apply (N : ℕ) (f : C(Sp N, ℂ)) :
    spHaarIntegralCLM N f = ∫ g : Sp N, f g ∂spHaar N := rfl

def spLeftTranslate {N : ℕ} (a : Sp N) (f : C(Sp N, ℂ)) : C(Sp N, ℂ) :=
  ⟨fun g => f (a * g), f.continuous.comp (continuous_const.mul continuous_id)⟩

theorem spHaarIntegralCLM_leftTranslate {N : ℕ} (a : Sp N) (f : C(Sp N, ℂ)) :
    spHaarIntegralCLM N (spLeftTranslate a f) = spHaarIntegralCLM N f :=
  integral_mul_left_eq_self f a

/-- Differentiation through Haar integration for curves in the Banach space of continuous functions. -/
theorem spHaarIntegral_hasDerivAt {N : ℕ} {F : ℝ → C(Sp N, ℂ)}
    {F' : C(Sp N, ℂ)} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s => ∫ g : Sp N, F s g ∂spHaar N)
      (∫ g : Sp N, F' g ∂spHaar N) t :=
  ((spHaarIntegralCLM N).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hF

/-- The derivative of an actual left-translation curve has zero Haar integral. -/
theorem integral_spLeftTranslate_derivative_eq_zero {N : ℕ}
    (a : ℝ → Sp N) (f F' : C(Sp N, ℂ)) (t : ℝ)
    (hF : HasDerivAt (fun s => spLeftTranslate (a s) f) F' t) :
    (∫ g : Sp N, F' g ∂spHaar N) = 0 := by
  have h := spHaarIntegral_hasDerivAt hF
  have he : (fun s => ∫ g : Sp N, spLeftTranslate (a s) f g ∂spHaar N) =
      fun _ : ℝ => ∫ g : Sp N, f g ∂spHaar N := by
    funext s
    exact spHaarIntegralCLM_leftTranslate (a s) f
  rw [he] at h
  exact h.unique (hasDerivAt_const t _)

end BaileyKeating.Analytic
