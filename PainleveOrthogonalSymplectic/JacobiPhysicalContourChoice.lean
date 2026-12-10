import PainleveOrthogonalSymplectic.JacobiPolygonLensRegions
import PainleveOrthogonalSymplectic.JacobiPhysicalContourGeometry

/-! Choose the two matching circles and polygon arms once, simultaneously
for all positive ranks and all times. -/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

/-- The four attachment points are actual preimages of the lateral rays. -/
def HasRayAttachments (N : ℕ) : Prop :=
  jacobiLocalCoordinate N P.upperLeft ∈ rhRay 2 ∧
  jacobiLocalCoordinate N P.lowerLeft ∈ rhRay 0 ∧
  jacobiRightCoordinate N P.upperRight ∈ rhRay 0 ∧
  jacobiRightCoordinate N P.lowerRight ∈ rhRay 2

theorem exists_fixed_contour_with_ray_attachments :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∃ P : JacobiExteriorContour r, ∀ N > (0 : ℕ),
      P.HasRayAttachments N := by
  obtain ⟨δ,hδ,hA⟩ := exists_jacobi_inverse_ray_circle_attachments
  refine ⟨δ,hδ,fun r hr => ?_⟩
  obtain ⟨sLU,sLL,sRU,sRL,hLU,hLL,hRU,hRL,hu,hl,heLU,heLL,heRU,heRL⟩ := hA r hr.1 hr.2
  refine ⟨⟨_,_,_,_,hu,hl⟩, fun N hN => ?_⟩
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hRay (s : ℝ) (hs : 0 < s) (j : Fin 3) :
      (N : ℂ)^2 * ((s:ℂ)*rhRayDir j) ∈ rhRay j := by
    refine ⟨(N:ℝ)^2 * s, by positivity, ?_⟩
    push_cast
    ring
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [jacobiLocalCoordinate,heLU] using hRay sLU hLU 2
  · simpa only [jacobiLocalCoordinate,heLL] using hRay sLL hLL 0
  · simpa only [jacobiRightCoordinate,heRU] using hRay sRU hRU 0
  · simpa only [jacobiRightCoordinate,heRL] using hRay sRL hRL 2

def upperLens (N : ℕ) : Set ℂ :=
  jacobiPolygonUpperLens N r P.upperLeft P.upperRight

def lowerLens (N : ℕ) : Set ℂ :=
  jacobiPolygonLowerLens N r P.lowerLeft P.lowerRight

def circleRegular (N : ℕ) (q : Fin 2) (z : ℂ) : Prop :=
  z.im ≠ 0 ∧ z ∈ jacobiOuterDomain ∧
    (if q = 0 then jacobiLocalCoordinate N z else jacobiRightCoordinate N z) ∈ rhDomain

/-- Vertices and all real, cut, or model-ray intersections of the matching
circles. The exceptional points depend on rank and geometry only. -/
def exceptionalSet (N : ℕ) : Set ℂ :=
  P.errorVertices ∪ ⋃ q : Fin 2, {z ∈ Metric.sphere (center q) r | ¬ circleRegular N q z}

private theorem finite_real_circle (q : Fin 2) :
    {z ∈ Metric.sphere (center q) r | z.im = 0}.Finite := by
  apply ((finite_singleton (center q + (r : ℂ))).union
    (finite_singleton (center q - (r : ℂ)))).subset
  intro z hz
  have hc : (center q).im = 0 := by fin_cases q <;> simp
  have he : z - center q = ((z.re - (center q).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hz.2,hc]
  have hn : |z.re - (center q).re| = r := by
    simpa only [Metric.mem_sphere, dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs] using hz.1
  have hEq : z - center q = (r : ℂ) ∨ z - center q = -(r : ℂ) := by
    rw [he]
    by_cases h : 0 ≤ z.re - (center q).re
    · exact Or.inl (congrArg Complex.ofReal (by rwa [abs_of_nonneg h] at hn))
    · right
      rw [abs_of_neg (lt_of_not_ge h)] at hn
      exact_mod_cast (eq_neg_of_add_eq_zero_left (by linarith : (z.re - (center q).re)+r = 0))
  rcases hEq with h | h
  · exact Or.inl (mem_singleton_iff.mpr (by rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h))
  · exact Or.inr (mem_singleton_iff.mpr (sub_eq_iff_eq_add.mp h |>.trans (by ring)))

theorem exists_radius_finite_exceptionalSet :
    ∃ η > (0 : ℝ), ∀ r ∈ Ioo 0 η, ∀ (P : JacobiExteriorContour r) N,
      0 < N → (P.exceptionalSet N).Finite := by
  obtain ⟨η₀,hη₀,_,h₀⟩ := exists_jacobiLeftCircle_finite_exceptional_points
  obtain ⟨η₁,hη₁,_,h₁⟩ := exists_jacobiRightCircle_finite_exceptional_points
  refine ⟨min η₀ η₁,lt_min hη₀ hη₁,fun r hr P N hN => ?_⟩
  refine P.finite_errorVertices.union (finite_iUnion fun q => ?_)
  have hCut : {z ∈ Metric.sphere (center q) r | z ∉ jacobiOuterDomain ∨
      (if q = 0 then jacobiLocalCoordinate N z else jacobiRightCoordinate N z) ∉ rhDomain}.Finite := by
    fin_cases q
    · simpa using h₀ r hr.1 (hr.2.trans_le (min_le_left _ _)) N hN
    · simpa using h₁ r hr.1 (hr.2.trans_le (min_le_right _ _)) N hN
  apply ((finite_real_circle (r := r) q).union hCut).subset
  rintro z ⟨hz,hbad⟩
  rcases not_and_or.mp hbad with hre | hcut
  · exact Or.inl ⟨hz,not_ne_iff.mp hre⟩
  · exact Or.inr ⟨hz,not_and_or.mp hcut⟩

theorem errorVertices_subset_exceptionalSet (N : ℕ) :
    P.errorVertices ⊆ P.exceptionalSet N := subset_union_left

theorem exceptionalSet_subset_errorContour (N : ℕ) :
    P.exceptionalSet N ⊆ P.errorContour := by
  apply union_subset P.errorVertices_subset_errorContour
  intro z hz
  obtain ⟨q,hq⟩ := mem_iUnion.mp hz
  fin_cases q
  · exact Or.inl (Or.inl (by simpa using hq.1))
  · exact Or.inl (Or.inr (by simpa using hq.1))

theorem circleRegular_of_notMem_exceptionalSet {N : ℕ} (q : Fin 2) {z : ℂ}
    (hz : z ∈ Metric.sphere (center q) r) (hV : z ∉ P.exceptionalSet N) :
    circleRegular N q z := by
  by_contra h
  exact hV (Or.inr (mem_iUnion.mpr ⟨q,hz,h⟩))

/-- On a fixed admissible contour the actual error has both ordinary circle
traces at each nonexceptional circle point and the exact clockwise jump. -/
theorem exists_fixed_radius_actual_circle_traces {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∃ η > (0 : ℝ), ∀ r ∈ Ioo 0 η, ∀ (P : JacobiExteriorContour r)
      {t x : ℝ} (ht : 0 ≤ t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix),
      ModelRH a x Ψ C → P.HasRayAttachments (n+1) →
      ∀ (q : Fin 2) (z : ℂ), z ∈ Metric.sphere (center q) r → z ∉ P.exceptionalSet (n+1) →
      let R := jacobiFiniteErrorMatrix ha hb ht n r Ψ (P.upperLens (n+1)) (P.lowerLens (n+1))
      let L := if q = 0 then jacobiLocalParametrix (n+1) a b Ψ z
        else jacobiRightLocalParametrix a b (n+1) z
      ∃ Rminus Rplus : RHMatrix,
        Tendsto R (𝓝[{w | ‖w-center q‖ < r}] z) (𝓝 Rminus) ∧
        Tendsto R (𝓝[{w | r < ‖w-center q‖}] z) (𝓝 Rplus) ∧
        Rplus = Rminus * (L * (jacobiOuterParametrix a b z)⁻¹) := by
  obtain ⟨η₀,hη₀,hL⟩ := exists_jacobiPolygonFiniteError_left_circle_traces ha hb
  obtain ⟨η₁,hη₁,hR⟩ := exists_jacobiPolygonFiniteError_right_circle_traces ha hb
  refine ⟨min η₀ η₁,lt_min hη₀ hη₁,?_⟩
  intro r hr P t x ht n Ψ C hM hA q z hz hV
  have hReg := P.circleRegular_of_notMem_exceptionalSet q hz hV
  have hNorm : ‖z-center q‖ = r := by simpa only [Metric.mem_sphere,dist_eq_norm] using hz
  fin_cases q
  · have h := hL r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ ht n Ψ C hM
      P.upper P.lower hA.1 hA.2.1 (by simpa using hNorm) hReg.1 hReg.2.1
      (by simpa [circleRegular] using hReg.2.2)
    simpa [upperLens,lowerLens] using h
  · have h := hR r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ ht n Ψ
      P.upper P.lower hA.2.2.1 hA.2.2.2 (by simpa using hNorm) hReg.1 hReg.2.1
      (by simpa [circleRegular] using hReg.2.2)
    simpa [upperLens,lowerLens] using h

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
