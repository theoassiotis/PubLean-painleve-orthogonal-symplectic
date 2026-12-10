import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyAnalytic
import PainleveOrthogonalSymplectic.JacobiPhysicalContourGeometry

/-! Cauchy reconstruction on the six-piece finite contour from ordinary
side traces and sub-pole growth at the exceptional points. -/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

local notation "ErrL2" => FiniteErrorContourL2 (Fin 2) Piece P.length

/-- Ordinary one-sided traces of two functions have the same additive jump. -/
def HaveCommonJump (R C : ℂ → RHMatrix) (l₁ l₂ : Filter ℂ) : Prop :=
  ∃ R₁ R₂ C₁ C₂ : RHMatrix,
    Tendsto R l₁ (𝓝 R₁) ∧ Tendsto R l₂ (𝓝 R₂) ∧
    Tendsto C l₁ (𝓝 C₁) ∧ Tendsto C l₂ (𝓝 C₂) ∧ R₁ - R₂ = C₁ - C₂

private theorem commonTraces_sub {R C : ℂ → RHMatrix} {l₁ l₂ : Filter ℂ}
    (h : HaveCommonJump R C l₁ l₂) :
    ∃ A : RHMatrix, Tendsto (fun z => R z - C z) l₁ (𝓝 A) ∧
      Tendsto (fun z => R z - C z) l₂ (𝓝 A) := by
  obtain ⟨R₁,R₂,C₁,C₂,h₁,h₂,h₃,h₄,hJ⟩ := h
  have hEq : R₂ - C₂ = R₁ - C₁ := by
    rw [sub_eq_sub_iff_add_eq_add] at hJ ⊢
    simpa [add_comm] using hJ.symm
  exact ⟨R₁ - C₁, h₁.sub h₃, hEq ▸ h₂.sub h₄⟩

/-- Subtract the actual six-piece Cauchy transform, glue the common
ordinary traces, remove the finite exceptional set, and use the limit at
infinity. The contour charts are taken locally off that finite set. -/
theorem eqOn_one_add_literalCauchy_of_traces
    (f : ErrL2) {R : ℂ → RHMatrix} {V : Set ℂ}
    (hV : V.Finite) (hVC : V ⊆ P.errorContour) (hVV : P.errorVertices ⊆ V)
    (hAnalytic : AnalyticOnNhd ℂ R P.errorContourᶜ)
    (hCircleTrace : ∀ (j : Fin 2) (p : ℂ), ‖p - center j‖ = r → p ∉ V →
      HaveCommonJump R (P.literalCauchy f)
        (𝓝[{z | r < ‖z - center j‖}] p) (𝓝[{z | ‖z - center j‖ < r}] p))
    (hSegmentTrace : ∀ (k : Piece) (p : ℂ), p ∈ P.point k '' Icc 0 (P.length k) → p ∉ V →
      HaveCommonJump R (P.literalCauchy f)
        (𝓝[{z | 0 < ((z - P.attachment k) / P.direction k).im}] p)
        (𝓝[{z | ((z - P.attachment k) / P.direction k).im < 0}] p))
    (hRvertex : ∀ p ∈ V, Tendsto (fun z => (z - p) • R z) (𝓝[P.errorContourᶜ] p) (𝓝 0))
    (hCvertex : ∀ p ∈ V, Tendsto (fun z => (z - p) • P.literalCauchy f z)
      (𝓝[P.errorContourᶜ] p) (𝓝 0))
    (hInfinity : Tendsto R (cocompact ℂ) (𝓝 1)) :
    EqOn R (fun z => 1 + P.literalCauchy f z) P.errorContourᶜ := by
  let C := P.literalCauchy f
  let D := fun z => R z - C z
  have hD : AnalyticOnNhd ℂ D P.errorContourᶜ :=
    fun z hz => (hAnalytic z hz).sub (P.analyticOnNhd_literalCauchy f z hz)
  have hLocal : ∀ p ∈ Vᶜ, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      ∃ G : ℂ → RHMatrix, AnalyticOnNhd ℂ G U ∧ EqOn G D (U ∩ P.errorContourᶜ) := by
    intro p hp
    by_cases hpE : p ∈ P.errorContour
    · have hpV : p ∉ P.errorVertices := fun h => hp (hVV h)
      rw [P.errorContour_eq_iUnion_pieceSupport] at hpE
      obtain ⟨index, hi⟩ := mem_iUnion.mp hpE
      cases index with
      | inl j =>
        obtain ⟨U,hU,hpU,hLocSphere⟩ := P.exists_isOpen_errorContour_iff_sphere (j := j) hi hpV
        have hLoc (z : ℂ) (hz : z ∈ U) : z ∈ P.errorContour ↔ ‖z - center j‖ = r := by
          simpa only [Metric.mem_sphere, dist_eq_norm] using hLocSphere z hz
        let W := U ∩ Vᶜ
        have hW : IsOpen W := hU.inter hV.isClosed.isOpen_compl
        have hSide (z : ℂ) (hz : z ∈ W) (hz' : ‖z - center j‖ ≠ r) : AnalyticAt ℂ D z :=
          hD z fun h => hz' ((hLoc z hz.1).mp h)
        have hT (z : ℂ) (hz : z ∈ W) (hz' : ‖z - center j‖ = r) :
            ∃ A : RHMatrix,
              Tendsto D (𝓝[{w | r < ‖w - center j‖}] z) (𝓝 A) ∧
              Tendsto D (𝓝[{w | ‖w - center j‖ < r}] z) (𝓝 A) :=
          commonTraces_sub (hCircleTrace j z hz' hz.2)
        obtain ⟨G,hG,hEq,_⟩ := exists_analyticOnNhd_of_matching_circle_traces
          P.upper.radius_pos hW hSide hT
        exact ⟨W,hW,⟨hpU,hp⟩,G,hG,fun z hz => hEq z hz.1 (fun h => hz.2 ((hLoc z hz.1.1).mpr h))⟩
      | inr k =>
        obtain ⟨U,hU,hpU,hLoc⟩ := P.exists_isOpen_errorContour_iff_affine_line (k := k) hi hpV
        let W := U ∩ Vᶜ
        have hW : IsOpen W := hU.inter hV.isClosed.isOpen_compl
        have hd : P.direction k ≠ 0 := norm_ne_zero_iff.mp (by rw [P.norm_direction]; norm_num)
        have hSide (z : ℂ) (hz : z ∈ W) (hz' : ((z - P.attachment k) / P.direction k).im ≠ 0) :
            AnalyticAt ℂ D z := hD z fun h => hz' ((hLoc z hz.1).1.mp h)
        obtain ⟨G,hG,hEq,_⟩ := exists_analyticOnNhd_of_matching_affine_line_traces hd hW hSide
          (fun z hz hz' => commonTraces_sub (hSegmentTrace k z (⟨_, Ioo_subset_Icc_self ((hLoc z hz.1).2), P.point_of_affine_coordinate hz'⟩) hz.2))
        exact ⟨W,hW,⟨hpU,hp⟩,G,hG,fun z hz => hEq z hz.1 (fun h => hz.2 ((hLoc z hz.1.1).1.mpr h))⟩
    · have hOpen := P.isCompact_errorContour.isClosed.isOpen_compl
      exact ⟨P.errorContourᶜ,hOpen,hpE,D,hD,fun _ _ => rfl⟩
  have hGrowth (p : ℂ) (hp : p ∈ V) :
      Tendsto (fun z => (z - p) • D z) (𝓝[P.errorContourᶜ] p) (𝓝 0) := by
    simpa only [D, C, smul_sub, sub_zero] using (hRvertex p hp).sub (hCvertex p hp)
  have hLim : Tendsto D (cocompact ℂ ⊓ 𝓟 P.errorContourᶜ) (𝓝 1) := by
    have h := hInfinity.sub (P.tendsto_literalCauchy_cocompact f)
    simpa only [D, C, sub_zero] using h.mono_left inf_le_left
  have hConst := eqOn_const_of_local_dense_extensions P.dense_compl_errorContour hV
    (compl_subset_compl.mpr hVC) hLocal hGrowth hLim
  intro z hz
  exact sub_eq_iff_eq_add.mp (hConst hz)

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
