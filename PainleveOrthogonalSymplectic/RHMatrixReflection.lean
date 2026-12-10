module

public import PainleveOrthogonalSymplectic.Statements
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Conjugate-transpose reflection in the matrix norm used by the model RHP. -/

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.Operator Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem nnNorm_rhEntry_le (A : RHMatrix) (i j : Fin 2) : ‖A i j‖₊ ≤ ‖A‖₊ := by
  rw [Matrix.linfty_opNNNorm_def]
  calc
    _ ≤ ∑ k : Fin 2, ‖A i k‖₊ :=
      Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ _ := Finset.le_sup (f := fun i : Fin 2 => ∑ k : Fin 2, ‖A i k‖₊) (Finset.mem_univ i)

/-- A matrix entry is bounded by the operator norm. -/
theorem norm_rhEntry_le (A : RHMatrix) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  exact_mod_cast nnNorm_rhEntry_le A i j

/-- Conjugate transpose changes a row sum into a column sum in the RHP operator norm. -/
theorem norm_rhConjTranspose_le (A : RHMatrix) : ‖A.conjTranspose‖ ≤ 2 * ‖A‖ := by
  have h : ‖A.conjTranspose‖₊ ≤ 2 * ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def A.conjTranspose]
    apply Finset.sup_le
    intro i _
    calc
      (∑ j : Fin 2, ‖A.conjTranspose i j‖₊) = ∑ j : Fin 2, ‖A j i‖₊ := by
        simp [Matrix.conjTranspose_apply]
      _ ≤ ∑ _j : Fin 2, ‖A‖₊ := Finset.sum_le_sum fun j _ => nnNorm_rhEntry_le A j i
      _ = _ := by simp [two_mul]
  exact_mod_cast h

/-- Conjugate transpose is continuous for the matrix topology used by the RHP. -/
theorem continuous_rhConjTranspose : Continuous (fun A : RHMatrix => A.conjTranspose) :=
  continuous_id.matrix_conjTranspose

/-- Reflection transports continuity at the conjugate point. -/
theorem continuousAt_rhReflection {A : ℂ → RHMatrix} {z : ℂ} (hA : ContinuousAt A (star z)) :
    ContinuousAt (fun w => (A (star w)).conjTranspose) z :=
  continuous_rhConjTranspose.continuousAt.comp (hA.comp continuous_star.continuousAt)

/-- The derivative at the reflected point is the conjugate transpose of the original derivative. -/
theorem hasDerivAt_rhReflection {A : ℂ → RHMatrix} {D : RHMatrix} {z : ℂ}
    (hA : HasDerivAt A D (star z)) :
    HasDerivAt (fun w => (A (star w)).conjTranspose) D.conjTranspose z := by
  have h := @HasDerivAt.star_conj ℂ _ _ RHMatrix _ _ _ _
    ⟨continuous_rhConjTranspose⟩ (star z) _ A D hA
  change HasDerivAt (fun w : ℂ => star (A (star w))) (star D) z
  simp only [Function.comp_def, starRingEnd_apply, star_star] at h
  exact h

/-- Conjugation of the variable and conjugate transpose of the values preserve holomorphy. -/
theorem differentiableAt_rhReflection {A : ℂ → RHMatrix} {z : ℂ}
    (hA : DifferentiableAt ℂ A (star z)) :
    DifferentiableAt ℂ (fun w => (A (star w)).conjTranspose) z :=
  (hasDerivAt_rhReflection hA.hasDerivAt).differentiableAt

/-- Analyticity is reflected across the real axis by conjugate transpose. -/
theorem analyticAt_rhReflection {A : ℂ → RHMatrix} {z : ℂ} (hA : AnalyticAt ℂ A (star z)) :
    AnalyticAt ℂ (fun w => (A (star w)).conjTranspose) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(continuous_star.tendsto z).eventually hA.eventually_analyticAt] with w hw
  exact differentiableAt_rhReflection hw.differentiableAt

end

end PainleveOrthogonalSymplectic
