import PainleveOrthogonalSymplectic.JacobiPhysicalAnalyticDomain
import PainleveOrthogonalSymplectic.JacobiPhysicalEndpointFactorization
import PainleveOrthogonalSymplectic.JacobiRightErrorContinuation
import PainleveOrthogonalSymplectic.JacobiPhysicalFullOuterErrorExtension

/-! Join the checked continuations of the finite error on its two disks
and the exterior. The resulting physical error is holomorphic on the
whole complement and equals the literal matrix on its dense branch domain. -/

open Filter Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
open Classical
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

open private upperLens_iff_left_disk lowerLens_iff_left_disk from
  PainleveOrthogonalSymplectic.JacobiPhysicalEndpointFactorization

/-- The exact finite error before continuation. -/
def rawError {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (Ψ : ℂ → RHMatrix) : ℂ → RHMatrix :=
  jacobiFiniteErrorMatrix ha hb ht n r Ψ (P.upperLens (n+1)) (P.lowerLens (n+1))

private def glueRegions (r : ℝ) (F₀ F₁ Fout : ℂ → RHMatrix) : ℂ → RHMatrix :=
  fun z => if z ∈ ball (0 : ℂ) r then F₀ z else if z ∈ ball (1 : ℂ) r then F₁ z else Fout z

include P in
private theorem glueRegions_eqOn_disks (F₀ F₁ Fout : ℂ → RHMatrix) :
    EqOn (glueRegions r F₀ F₁ Fout) F₀ (ball (0 : ℂ) r) ∧
    EqOn (glueRegions r F₀ F₁ Fout) F₁ (ball (1 : ℂ) r) := by
  constructor
  · intro z hz
    simp only [glueRegions,ite_eq_left hz]
  · intro z hz
    have hOther := other_radius_lt_of_mem_disk P.upper.radius_lt_half 1
      (by simpa only [center_one] using hz)
    change r < ‖z - (0 : ℂ)‖ at hOther
    have h0 : z ∉ ball (0 : ℂ) r := fun h =>
      hOther.not_gt (by simpa only [dist_eq_norm] using mem_ball.mp h)
    simp only [glueRegions,ite_eq_right h0,ite_eq_left hz]

private theorem glueRegions_eqOn_exterior (F₀ F₁ Fout : ℂ → RHMatrix) :
    EqOn (glueRegions r F₀ F₁ Fout) Fout P.exteriorRegion := by
  intro z hz
  have h0 : z ∉ ball (0 : ℂ) r := by
    simpa only [mem_ball, dist_zero_right] using hz.1.1.not_gt
  have h1 : z ∉ ball (1 : ℂ) r := by
    simpa only [mem_ball, dist_eq_norm] using hz.1.2.not_gt
  simp only [glueRegions,ite_eq_right h0,ite_eq_right h1]

theorem eventually_mem_branchDomain_cocompact (N : ℕ) :
    ∀ᶠ z in cocompact ℂ, z ∈ P.branchDomain N := by
  filter_upwards [(isCompact_closedBall (0 : ℂ) 2).compl_mem_cocompact,
    (isCompact_closedBall (1 : ℂ) 2).compl_mem_cocompact,
    P.isCompact_polygon.compl_mem_cocompact] with z h0 h1 hpoly
  have h0' : 2 < ‖z‖ := by simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using h0
  have h1' : 2 < ‖z-1‖ := by simpa only [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le] using h1
  have hr2 : r < 2 := P.upper.radius_lt_half.trans (by norm_num)
  refine Or.inr ⟨⟨⟨hr2.trans h0',hr2.trans h1'⟩,hpoly⟩,?_⟩
  by_contra hc
  have hh : z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
    simpa only [jacobiOuterDomain,mem_ofPred_eq,not_or,not_ne_iff,not_lt] using hc
  have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hh.1)
  rw [he,Complex.norm_real,Real.norm_of_nonneg hh.2.1] at h0'
  linarith [hh.2.2]

private theorem upperLens_iff_right_disk (N : ℕ) {z : ℂ} (hz : z ∈ ball (1 : ℂ) r) :
    z ∈ P.upperLens N ↔ z ∈ jacobiRightUpperModelSector N :=
  jacobiPolygonGlobalLensRegion_right_disk_iff (σ := 1) P.upper.radius_lt_half
    P.upperLeft P.upperRight (jacobiLeftLensUpperSector N) (jacobiRightUpperModelSector N) hz

private theorem lowerLens_iff_right_disk (N : ℕ) {z : ℂ} (hz : z ∈ ball (1 : ℂ) r) :
    z ∈ P.lowerLens N ↔ z ∈ jacobiRightLowerModelSector N :=
  jacobiPolygonGlobalLensRegion_right_disk_iff (σ := -1) P.upper.radius_lt_half
    P.lowerLeft P.lowerRight (jacobiLeftLensLowerSector N) (jacobiRightLowerModelSector N) hz

/-- The actual finite error is holomorphic off the physical six-piece
contour after the canceled jumps and both endpoint singularities are
removed. The continued value agrees with the raw branches and is
normalized at infinity. -/
theorem exists_fixed_radius_global_error {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ (P : JacobiExteriorContour r)
      (n : ℕ) {t : ℝ} (ht : 0 < t) {Ψ : ℂ → RHMatrix} {C : RHMatrix},
      ModelRH a (2*((n+1:ℕ):ℝ)^2*t) Ψ C →
      ∃ R : ℂ → RHMatrix, AnalyticOnNhd ℂ R P.errorContourᶜ ∧
        EqOn R (P.rawError ha hb ht.le n Ψ) (P.branchDomain (n+1)) ∧
        Tendsto R (cocompact ℂ) (𝓝 1) := by
  obtain ⟨δ₀,hδ₀,h₀⟩ := exists_uniform_jacobiLeftFiniteError_analytic_extension ha hb
  obtain ⟨δ₁,hδ₁,h₁⟩ := exists_uniform_jacobiRightFiniteError_analytic_extension ha hb
  refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
  intro r hr P n t ht Ψ C hModel
  let N := n+1
  let raw := P.rawError ha hb ht.le n Ψ
  obtain ⟨F₀,hA₀,hE₀⟩ := h₀ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ n ht hModel
    (P.upperLens N) (P.lowerLens N) (fun _ hz => upperLens_iff_left_disk P N hz)
    (fun _ hz => lowerLens_iff_left_disk P N hz)
  obtain ⟨F₁,hA₁,hE₁,_⟩ := h₁ r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩ n ht Ψ
    (P.upperLens N) (P.lowerLens N) (fun _ hz => P.upperLens_iff_right_disk N hz)
    (fun _ hz => P.lowerLens_iff_right_disk N hz)
  obtain ⟨Fout,hAout,hEout,_⟩ := exists_jacobiPolygonFiniteError_full_outer_extension
    ha hb ht.le n Ψ P.upper P.lower
  change AnalyticOnNhd ℂ Fout P.exteriorRegion at hAout
  let G := glueRegions r F₀ F₁ Fout
  have hD := P.glueRegions_eqOn_disks F₀ F₁ Fout
  have hOut := P.glueRegions_eqOn_exterior F₀ F₁ Fout
  have hAgree : EqOn G raw (P.branchDomain N) := by
    intro z hz
    rcases hz with (hz | hz) | hz
    · exact (hD.1 hz.1).trans (hE₀ z hz.1 hz.2)
    · exact (hD.2 hz.1).trans (hE₁ z hz.1 hz.2)
    · exact (hOut hz.1).trans (hEout z hz.1 hz.2)
  refine ⟨G,?_,hAgree,?_⟩
  · intro z hz
    rw [P.compl_errorContour_eq_regions] at hz
    rcases hz with (hz | hz) | hz
    · exact (hA₀ z hz).congr (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun _ hw => (hD.1 hw).symm)
    · exact (hA₁ z hz).congr (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun _ hw => (hD.2 hw).symm)
    · exact (hAout z hz).congr (Filter.mem_of_superset (P.isOpen_exteriorRegion.mem_nhds hz) fun _ hw => (hOut hw).symm)
  · apply (tendsto_jacobiPolygonFiniteError_cocompact ha hb ht.le n Ψ P.upper P.lower).congr'
    filter_upwards [P.eventually_mem_branchDomain_cocompact N] with z hz
    exact (hAgree hz).symm

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
