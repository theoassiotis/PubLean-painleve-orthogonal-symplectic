import PainleveOrthogonalSymplectic.JacobiExteriorContour
import PainleveOrthogonalSymplectic.JacobiFiniteErrorMatrix
import PainleveOrthogonalSymplectic.RHFiniteErrorMultiplication
import PainleveOrthogonalSymplectic.RHMatrixReflection

/-! The static physical jump on the four exterior lens segments, with an
exact arc-length representative and uniform large-rank bounds. -/

open Complex Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

open private continuous_rhLower analyticAt_jacobiLensWeight
  from PainleveOrthogonalSymplectic.JacobiLensOpening

namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

def polygon : Set ℂ :=
  jacobiLensPolygon r 1 P.upperLeft P.upperRight ∪
    jacobiLensPolygon r (-1) P.lowerLeft P.lowerRight

theorem isCompact_polygon : IsCompact P.polygon :=
  (isCompact_jacobiLensPolygon r 1 _ _).union (isCompact_jacobiLensPolygon r (-1) _ _)

theorem polygon_subset_outerDomain : P.polygon ⊆ jacobiOuterDomain :=
  union_subset P.upper.polygon_subset_outerDomain P.lower.polygon_subset_outerDomain

theorem point_mem_full_polygon (k : Piece) {s : ℝ} (hs : s ∈ Icc 0 (P.length k)) :
    P.point k s ∈ P.polygon := by
  have h := P.point_mem_polygon k hs
  rcases k with ⟨b, j⟩
  cases b
  · exact Or.inr h
  · exact Or.inl h

theorem polygon_im_ne_zero {z : ℂ} (hz : z ∈ P.polygon) : z.im ≠ 0 := by
  change z ∈ jacobiLensPolygon r 1 P.upperLeft P.upperRight ∨
    z ∈ jacobiLensPolygon r (-1) P.lowerLeft P.lowerRight at hz
  rcases hz with hz | hz
  · rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ne_of_gt (by simpa using (P.upper.signed_im_pos ht).1)
    · exact ne_of_gt (by simpa using (P.upper.signed_im_pos ht).2)
  · rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ne_of_lt (by simpa using (P.lower.signed_im_pos ht).1)
    · exact ne_of_lt (by simpa using (P.lower.signed_im_pos ht).2)

private theorem polygon_slit {z : ℂ} (hz : z ∈ P.polygon) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (P.polygon_im_ne_zero hz))

private theorem polygon_one_sub_slit {z : ℂ} (hz : z ∈ P.polygon) : 1-z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (by simpa [Complex.sub_im] using P.polygon_im_ne_zero hz))

theorem continuousOn_lensJump (N : ℕ) (a b : ℝ) :
    ContinuousOn (jacobiFiniteErrorLensJump N a b) P.polygon := by
  let O := jacobiOuterParametrix a b
  have hO : ContinuousOn O P.polygon := fun z hz =>
    (analyticAt_jacobiOuterParametrix a b (P.polygon_subset_outerDomain hz)).continuousAt.continuousWithinAt
  have hD : ContinuousOn (jacobiLensDecay N a b) P.polygon := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    unfold jacobiLensDecay
    apply ContinuousAt.div
    · exact ((analyticOnNhd_jacobiLensPhase z (P.polygon_subset_outerDomain hz)).continuousAt.pow _).inv₀
        (pow_ne_zero _ (jacobiLensPhase_ne_zero (P.polygon_subset_outerDomain hz)))
    · exact (analyticAt_jacobiLensWeight a b (P.polygon_slit hz) (P.polygon_one_sub_slit hz)).continuousAt
    · exact jacobiLensWeight_ne_zero a b (P.polygon_subset_outerDomain hz)
  have hAdj : ContinuousOn (fun z => (O z).adjugate) P.polygon :=
    continuous_id.matrix_adjugate.comp_continuousOn hO
  refine ((hO.mul (continuous_rhLower.comp_continuousOn hD)).mul hAdj).congr ?_
  intro z hz
  simp [O, jacobiFiniteErrorLensJump, Matrix.inv_def,
    det_jacobiOuterParametrix a b (P.polygon_subset_outerDomain hz)]

private theorem pow_le_inv_rank {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) {N : ℕ} (hN : 0 < N) :
    q ^ N ≤ (1-q)⁻¹ / (N : ℝ) := by
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  apply (le_div_iff₀ hpos).mpr
  calc
    q ^ N * (N : ℝ) = ∑ _ ∈ Finset.range N, q ^ N := by simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range N, q ^ j := Finset.sum_le_sum fun j hj =>
      pow_le_pow_of_le_one hq hq₁.le (Finset.mem_range.mp hj).le
    _ ≤ _ := by
      rw [← tsum_geometric_of_lt_one hq hq₁]
      exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun j _ => pow_nonneg hq j)

theorem exists_lensJump_inverse_rank_bound (a b : ℝ) :
    ∃ B > (0 : ℝ), ∀ N : ℕ, 0 < N → ∀ z ∈ P.polygon,
      ‖jacobiFiniteErrorLensJump N a b z - 1‖ ≤ B / (N : ℝ) := by
  obtain ⟨q, C, hq, hq₁, hC, hbound⟩ := exists_jacobiFiniteErrorLensJump_norm_sub_one_le
    P.isCompact_polygon P.polygon_subset_outerDomain (fun _ => P.polygon_slit)
    (fun _ => P.polygon_one_sub_slit) a b
  refine ⟨C * (1-q)⁻¹, by positivity, fun N hN z hz => ?_⟩
  exact (hbound N z hz).trans ((mul_le_mul_of_nonneg_left
    (pow_le_inv_rank hq.le hq₁ hN) hC.le).trans_eq (mul_div_assoc C _ _).symm)

private theorem jumpMeasure_eq (L : ℝ) :
    finiteSegmentJumpMeasure L = volume.restrict (Ioc 0 L) := finiteSegmentMeasure_eq L

private instance (L : ℝ) : IsFiniteMeasure (finiteSegmentJumpMeasure L) := by
  rw [jumpMeasure_eq]
  exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

def lensDefect (N : ℕ) (a b : ℝ) (k : Piece) (s : ℝ) : RHMatrix :=
  jacobiFiniteErrorLensJump N a b (P.point k s) - 1

theorem continuousOn_lensDefect (N : ℕ) (a b : ℝ) (k : Piece) :
    ContinuousOn (P.lensDefect N a b k) (Icc 0 (P.length k)) := by
  have hc : Continuous (P.point k) := continuous_const.add
    (continuous_const.mul Complex.continuous_ofReal)
  unfold lensDefect
  exact ((P.continuousOn_lensJump N a b).comp hc.continuousOn
    (fun _ hs => P.point_mem_full_polygon k hs)).sub continuousOn_const

/-- The exterior lens symbols have order one over the rank on all four
pieces. Every positive time derivative vanishes. -/
theorem exists_lensDefectLInf (a b : ℝ) :
    ∃ D : ℕ → ℝ → (k : Piece) → MatrixFiniteSegmentLInf (P.length k),
      (∀ N x, ContDiffAt ℝ ∞ (D N) x) ∧
      (∀ N, 0 < N → ∀ x k i j,
        (D N x k i j : ℝ → ℂ) =ᵐ[finiteSegmentJumpMeasure (P.length k)]
          fun s => P.lensDefect N a b k s i j) ∧
      (∃ B > (0 : ℝ), ∀ N, 0 < N → ∀ x k, ‖D N x k‖ ≤ B / (N : ℝ)) ∧
      (∀ m : ℕ, 0 < m → ∀ N x, iteratedDeriv m (D N) x = 0) := by
  classical
  obtain ⟨B, hB, hBound⟩ := P.exists_lensJump_inverse_rank_bound a b
  have hmem (N : ℕ) (hN : 0 < N) (k : Piece) (i j : Fin 2) :
      MemLp (fun s => P.lensDefect N a b k s i j) ∞ (finiteSegmentJumpMeasure (P.length k)) := by
    have hCont : ContinuousOn (fun s => P.lensDefect N a b k s i j) (Icc 0 (P.length k)) :=
      (rhEntryCLM i j).continuous.comp_continuousOn (P.continuousOn_lensDefect N a b k)
    have hIoc : ∀ᵐ s : ℝ ∂finiteSegmentJumpMeasure (P.length k), s ∈ Ioc 0 (P.length k) := by
      rw [jumpMeasure_eq]
      exact ae_restrict_mem measurableSet_Ioc
    refine MemLp.of_bound ?_ (B / (N : ℝ)) ?_
    · have hMeas := hCont.measurable_piecewise (g := fun _ => (0 : ℂ))
        continuousOn_const measurableSet_Icc
      apply hMeas.aestronglyMeasurable.congr
      filter_upwards [hIoc] with s hs
      exact Set.piecewise_eq_of_mem _ _ _ (Ioc_subset_Icc_self hs)
    · filter_upwards [hIoc] with s hs
      exact (norm_rhEntry_le _ _ _).trans
        (hBound N hN _ (P.point_mem_full_polygon k (Ioc_subset_Icc_self hs)))
  let D (N : ℕ) (_ : ℝ) (k : Piece) (i j : Fin 2) :
      Lp ℂ ∞ (finiteSegmentJumpMeasure (P.length k)) :=
    if hN : 0 < N then (hmem N hN k i j).toLp _ else 0
  refine ⟨D, ?_, ?_, ⟨B, hB, ?_⟩, ?_⟩
  · intro N x
    exact contDiffAt_const
  · intro N hN x k i j
    simpa only [D, dite_eq_left hN] using (hmem N hN k i j).coeFn_toLp
  · intro N hN x k
    have hK : 0 ≤ B / (N : ℝ) := by positivity
    apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro j
    have hAE : ∀ᵐ s : ℝ ∂finiteSegmentJumpMeasure (P.length k),
        ‖(D N x k i j : ℝ → ℂ) s‖ ≤ B / (N : ℝ) := by
      filter_upwards [(hmem N hN k i j).coeFn_toLp,
        show ∀ᵐ s : ℝ ∂finiteSegmentJumpMeasure (P.length k), s ∈ Ioc 0 (P.length k) by
          rw [jumpMeasure_eq]; exact ae_restrict_mem measurableSet_Ioc] with s he hs
      change ‖(if h : 0 < N then (hmem N h k i j).toLp _ else 0 :
        Lp ℂ ∞ (finiteSegmentJumpMeasure (P.length k))) s‖ ≤ _
      rw [dite_eq_left hN, he]
      exact (norm_rhEntry_le _ i j).trans
        (hBound N hN _ (P.point_mem_full_polygon k (Ioc_subset_Icc_self hs)))
    simpa using Lp.norm_le_of_ae_bound hK hAE
  · intro m hm N x
    change iteratedDeriv m (fun _ : ℝ => D N 0) x = 0
    simp [iteratedDeriv_const, hm.ne']

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
