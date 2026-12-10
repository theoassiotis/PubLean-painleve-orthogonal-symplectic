import BaileyKeating.OrthogonalMoments
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Group.Integral

/-! # Actual SO Haar integration and infinitesimal left invariance -/

noncomputable section
namespace BaileyKeating.Analytic
open MeasureTheory

/-- Probability Haar integration is a bounded complex linear functional. -/
def soHaarIntegralCLM (N : ℕ) : C(SO N, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ g : SO N, f g ∂soHaar N
      map_add' := fun f h => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f }
    1 (by
      intro f
      simpa using norm_integral_le_of_norm_le_const (μ := soHaar N) (f := fun g => f g)
        (Filter.Eventually.of_forall (fun g => f.norm_coe_le_norm g)))

@[simp] theorem soHaarIntegralCLM_apply (N : ℕ) (f : C(SO N, ℂ)) :
    soHaarIntegralCLM N f = ∫ g : SO N, f g ∂soHaar N := rfl

def soLeftTranslate {N : ℕ} (a : SO N) (f : C(SO N, ℂ)) : C(SO N, ℂ) :=
  ⟨fun g => f (a * g), f.continuous.comp (continuous_const.mul continuous_id)⟩

theorem soHaarIntegralCLM_leftTranslate {N : ℕ} (a : SO N) (f : C(SO N, ℂ)) :
    soHaarIntegralCLM N (soLeftTranslate a f) = soHaarIntegralCLM N f :=
  integral_mul_left_eq_self f a

/-- Differentiation through Haar integration for curves in the Banach space of continuous functions. -/
theorem soHaarIntegral_hasDerivAt {N : ℕ} {F : ℝ → C(SO N, ℂ)}
    {F' : C(SO N, ℂ)} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s => ∫ g : SO N, F s g ∂soHaar N)
      (∫ g : SO N, F' g ∂soHaar N) t :=
  ((soHaarIntegralCLM N).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hF

/-- The derivative of an actual left-translation curve has zero Haar integral. -/
theorem integral_soLeftTranslate_derivative_eq_zero {N : ℕ}
    (a : ℝ → SO N) (f F' : C(SO N, ℂ)) (t : ℝ)
    (hF : HasDerivAt (fun s => soLeftTranslate (a s) f) F' t) :
    (∫ g : SO N, F' g ∂soHaar N) = 0 := by
  have h := soHaarIntegral_hasDerivAt hF
  have he : (fun s => ∫ g : SO N, soLeftTranslate (a s) f g ∂soHaar N) =
      fun _ : ℝ => ∫ g : SO N, f g ∂soHaar N := by
    funext s
    exact soHaarIntegralCLM_leftTranslate (a s) f
  rw [he] at h
  exact h.unique (hasDerivAt_const t _)

end BaileyKeating.Analytic
