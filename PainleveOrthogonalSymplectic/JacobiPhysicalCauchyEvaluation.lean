import PainleveOrthogonalSymplectic.JacobiPhysicalContourSymbol
import PainleveOrthogonalSymplectic.RHFiniteErrorEvaluation

/-! Evaluation of the actual finite contour integral off all of its pieces. -/

open Complex Filter MeasureTheory Set
open scoped Topology ContDiff Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

/-- The support of the physical contour after cancelling the original interval
and the lens pieces inside the endpoint disks. -/
def errorContour : Set ℂ := Metric.sphere (0 : ℂ) r ∪ Metric.sphere (1 : ℂ) r ∪ P.polygon

theorem isCompact_errorContour : IsCompact P.errorContour :=
  ((isCompact_sphere (0 : ℂ) r).union (isCompact_sphere (1 : ℂ) r)).union P.isCompact_polygon

theorem zero_notMem_errorContour : (0 : ℂ) ∉ P.errorContour := by
  have h₀ : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) r := by
    simpa using (ne_of_lt P.upper.radius_pos : (0 : ℝ) ≠ r)
  have h₁ : (0 : ℂ) ∉ Metric.sphere (1 : ℂ) r := by
    have hr1 : r < 1 := P.upper.radius_lt_half.trans (by norm_num)
    simp [ne_of_gt hr1]
  have hP : (0 : ℂ) ∉ P.polygon := by
    intro hz
    exact P.polygon_im_ne_zero hz Complex.zero_im
  exact fun h => h.elim (fun hh => hh.elim h₀ h₁) hP

private theorem exists_offContourGap {z : ℂ} (hz : z ∉ P.errorContour) :
    ∃ δ > (0 : ℝ), ∀ w ∈ P.errorContour, δ ≤ ‖w-z‖ := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp
    P.isCompact_errorContour.isClosed.isOpen_compl z hz
  refine ⟨δ,hδ, fun w hw => le_of_not_gt (fun h => ?_)⟩
  have hm : w ∈ Metric.ball z δ := by simpa only [Metric.mem_ball, dist_eq_norm] using h
  exact hball hm hw

private theorem exists_segmentEvaluationGap {z : ℂ} (hz : z ∉ P.errorContour) :
    ∃ δ > (0 : ℝ), ∀ k, ∀ s ∈ Ioc 0 (P.length k),
      δ ≤ ‖P.direction k*(s:ℂ) - (z - P.attachment k)‖ := by
  obtain ⟨δ,hδ,hBound⟩ := P.exists_offContourGap hz
  refine ⟨δ,hδ,fun k s hs => ?_⟩
  rw [show P.direction k*(s:ℂ) - (z-P.attachment k) = P.point k s-z by
    unfold point; ring]
  exact hBound _ (Or.inr (P.point_mem_full_polygon k (Ioc_subset_Icc_self hs)))

/-- Actual evaluation off the fixed contour, using its normalized Haar circle
coordinates and arc-length segment coordinates. -/
def cauchyEvaluation (z : ℂ) (hz : z ∉ P.errorContour) :
    FiniteErrorContourL2 (Fin 2) Piece P.length →L[ℂ] RHMatrix :=
  finiteErrorContourEvaluationCLM r P.length P.outward P.attachment P.direction z
    (fun _ => (P.exists_segmentEvaluationGap hz).choose_spec.1)
    (P.exists_segmentEvaluationGap hz).choose_spec.2

def cauchyEvaluationAtZero : FiniteErrorContourL2 (Fin 2) Piece P.length →L[ℂ] RHMatrix :=
  P.cauchyEvaluation 0 P.zero_notMem_errorContour

theorem cauchyEvaluation_apply (z : ℂ) (hz : z ∉ P.errorContour)
    (f : FiniteErrorContourL2 (Fin 2) Piece P.length) (i j : Fin 2) :
    P.cauchyEvaluation z hz f i j =
      circleCauchyEvaluationCLM (2*Real.pi) r z (f.1.1 i j) +
      circleCauchyEvaluationCLM (2*Real.pi) r (z-1) (f.1.2 i j) +
      ∑ k, finiteSegmentCauchyIntegral (P.length k) (P.outward k) (P.direction k)
        (f.2 k i j) (z - P.attachment k) := by
  unfold cauchyEvaluation
  exact finiteErrorContourEvaluationCLM_apply _ _ _ _ _ _ _ _ _ _ _

/-- The abstract small-norm condition specializes to the actual Cauchy-minus
map on the physical finite contour. -/
theorem exists_rank_cauchyMinus_contraction {a : ℝ} (ha : -1<a) {s : Set ℝ}
    (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (D : ℕ → ℝ → FiniteErrorContourLInf P.length) {N₀ : ℕ}
    {B : ℝ} (hB : 0 < B)
    (hD : ∀ N ≥ N₀, ∀ x ∈ s, ‖D N x‖ ≤ B * rho a 0 x / (N : ℝ)) :
    ∃ N₁ > N₀, ∀ N ≥ N₁, ∀ x ∈ s,
      ‖(P.cauchyMinus (Fin 2)).restrictScalars ℝ |>.comp
        (finiteErrorContourRealRightJumpCLM P.length (D N x))‖ ≤ 1/2 :=
  exists_large_rank_finiteErrorContour_small_norm ha hs
    ((P.cauchyMinus (Fin 2)).restrictScalars ℝ) D hB hD

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
