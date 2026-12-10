import PainleveOrthogonalSymplectic.JacobiPhysicalCauchySolutionIdentification
import PainleveOrthogonalSymplectic.JacobiPhysicalGlobalError
import PainleveOrthogonalSymplectic.JacobiPhysicalNamedCircleTraces
import PainleveOrthogonalSymplectic.JacobiPhysicalArmValues

/-! Full Euclidean traces of the continued error along the physical contour. -/

open Filter Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

open private point_notMem_circle_of_pos from PainleveOrthogonalSymplectic.JacobiPhysicalContourGeometry
open private eventually_offContour_segment_side from
  PainleveOrthogonalSymplectic.JacobiPhysicalCauchySolutionIdentification
open private isOpen_jacobiOuterDomain_symbol from PainleveOrthogonalSymplectic.JacobiLeftCircleSymbol

private theorem notMem_polygon_of_circle {q : Fin 2} {z : ℂ}
    (hz : z ∈ sphere (center q) r) (hv : z ∉ P.errorVertices) : z ∉ P.polygon := by
  intro hp
  rw [P.polygon_eq_iUnion_segmentSupport] at hp
  obtain ⟨k,s,hs,rfl⟩ := mem_iUnion.mp hp
  rcases eq_or_lt_of_le hs.1 with he | hpos
  · exact hv (Or.inl ⟨k,by simp [←he,point]⟩)
  · exact (point_notMem_circle_of_pos P k q ⟨hpos,hs.2⟩) hz

include P in
private theorem circle_other_radius_lt (q : Fin 2) {z : ℂ} (hz : z ∈ sphere (center q) r) :
    r < ‖z - center (1-q)‖ := by
  have hq : ‖z-center q‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hz
  have hsum : (1:ℝ) ≤ ‖z‖ + ‖z-1‖ := by
    have h := norm_sub_le z (z-1)
    rwa [show z - (z-1) = 1 by ring,norm_one] at h
  have hr := P.upper.radius_lt_half
  fin_cases q
  · change ‖z-(0:ℂ)‖=r at hq
    change r < ‖z-1‖
    rw [sub_zero] at hq
    linarith
  · change ‖z-1‖=r at hq
    change r < ‖z-(0:ℂ)‖
    rw [sub_zero]
    linarith

private theorem eventually_circle_exterior_branch (N : ℕ) (q : Fin 2) {z : ℂ}
    (hz : z ∈ sphere (center q) r) (hv : z ∉ P.errorVertices) (ho : z ∈ jacobiOuterDomain) :
    ∀ᶠ w in 𝓝[{w | r < ‖w-center q‖}] z, w ∈ P.branchDomain N := by
  have hp := P.isCompact_polygon.isClosed.isOpen_compl.mem_nhds (P.notMem_polygon_of_circle hz hv)
  have hOther := (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
    (P.circle_other_radius_lt q hz)
  have hOuter := isOpen_jacobiOuterDomain_symbol.mem_nhds ho
  filter_upwards [mem_nhdsWithin_of_mem_nhds hp, mem_nhdsWithin_of_mem_nhds hOther,
    mem_nhdsWithin_of_mem_nhds hOuter,self_mem_nhdsWithin] with w hwp hwu hwo hSide
  refine Or.inr ⟨⟨?_,hwp⟩,hwo⟩
  fin_cases q
  · change r < ‖w-(0:ℂ)‖ at hSide
    exact ⟨by simpa only [sub_zero] using hSide,hwu⟩
  · change r < ‖w-(0:ℂ)‖ at hwu
    exact ⟨by simpa only [sub_zero] using hwu,hSide⟩

private theorem eventually_segment_branch (N : ℕ) (k : Piece) {s : ℝ}
    (hs : s ∈ Ioo 0 (P.length k)) (upper : Bool) :
    ∀ᶠ w in 𝓝[affineSegmentSide (P.attachment k) (P.direction k) upper] (P.point k s),
      w ∈ P.branchDomain N := by
  have hp := P.point_mem_full_polygon k (Ioo_subset_Icc_self hs)
  have hR (q : Fin 2) : r < ‖P.point k s-center q‖ :=
    (P.le_norm_sub_center_of_mem_polygon hp q).lt_of_ne fun h =>
      (point_notMem_circle_of_pos P k q ⟨hs.1,hs.2.le⟩)
        (by simpa only [mem_sphere,dist_eq_norm] using h.symm)
  have h0 : r < ‖P.point k s‖ := by simpa only [center_zero,sub_zero] using hR 0
  have h1 : r < ‖P.point k s-1‖ := by simpa only [center_one] using hR 1
  have hNear := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)).mem_nhds ⟨h0,h1⟩
  have hOuter := isOpen_jacobiOuterDomain_symbol.mem_nhds
    (P.point_mem_outerDomain k (Ioo_subset_Icc_self hs))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hNear,mem_nhdsWithin_of_mem_nhds hOuter,
    eventually_offContour_segment_side P k hs upper] with w hNr hO hC
  exact Or.inr ⟨⟨hNr,fun hp => hC (Or.inr hp)⟩,hO⟩

/-- On every strict arm the continuation has the raw ordinary traces. -/
theorem continued_arm_values {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (Ψ : ℂ → RHMatrix) {R : ℂ → RHMatrix}
    (hEq : EqOn R (P.rawError ha hb ht n Ψ) (P.branchDomain (n+1)))
    (k : Piece) {s : ℝ} (hs : s ∈ Ioo 0 (P.length k)) :
    let z := P.point k s
    let B := jacobiExteriorMinus ha hb ht n k.1 z
    let A := jacobiExteriorPlus ha hb ht n k.1 z
    Tendsto R (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (!P.outward k)] z) (𝓝 B) ∧
    Tendsto R (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (P.outward k)] z) (𝓝 A) ∧
    A = B * (1 + P.lensDefect (n+1) a b k s) ∧
    jacobiExteriorDensity ha hb ht n k.1 z = A - B := by
  have h := P.actual_arm_values ha hb ht n Ψ k hs
  refine ⟨h.1.congr' ?_,h.2.1.congr' ?_,h.2.2⟩
  · exact (P.eventually_segment_branch (n+1) k hs (!P.outward k)).mono fun _ hw => (hEq hw).symm
  · exact (P.eventually_segment_branch (n+1) k hs (P.outward k)).mono fun _ hw => (hEq hw).symm

/-- Off the finite exceptional set, both radial side limits of the
continued error have the exact physical circle values. -/
theorem exists_fixed_radius_continued_circle_values {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ (P : JacobiExteriorContour r)
      {t x : ℝ} (ht : 0 ≤ t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix),
      ModelRH a x Ψ C → P.HasRayAttachments (n+1) →
      ∀ {R : ℂ → RHMatrix},
        EqOn R (P.rawError ha hb ht n Ψ) (P.branchDomain (n+1)) →
      ∀ (q : Fin 2) (z : ℂ), z ∈ sphere (center q) r →
        z ∉ P.exceptionalSet (n+1) →
      let M := jacobiMatchingCircleMinus ha hb ht n Ψ q z
      let A := jacobiMatchingCirclePlus ha hb ht n q z
      let L := jacobiMatchingCircleLocal a b (n+1) Ψ q z
      let G := jacobiMatchingCircleDensity ha hb ht n Ψ q
      Tendsto R (𝓝[{w | ‖w-center q‖ < r}] z) (𝓝 M) ∧
      Tendsto R (𝓝[{w | r < ‖w-center q‖}] z) (𝓝 A) ∧
      A = M * (L * (jacobiOuterParametrix a b z)⁻¹) ∧ G z = A - M ∧
      ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H z ∧ G =ᶠ[𝓝 z] H := by
  obtain ⟨δ₀,hδ₀,h₀⟩ := exists_fixed_radius_matching_circle_values ha hb
  obtain ⟨δL,hδL,hL⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_jacobiConformalPhase.eventually_analyticAt
  obtain ⟨δR,hδR,hR⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_jacobiConformalPhaseRight.eventually_analyticAt
  refine ⟨min δ₀ (min δL δR),lt_min hδ₀ (lt_min hδL hδR),?_⟩
  intro r hr P t x ht n Ψ C hModel hAttach R hEq q z hz hv
  obtain ⟨hr₀,hrL,hrR⟩ := lt_min_iff.mp hr.2 |>.imp_right lt_min_iff.mp
  have hreg := P.circleRegular_of_notMem_exceptionalSet q hz hv
  have h := h₀ r ⟨hr.1,hr₀⟩ P ht n Ψ C hModel hAttach q z hz hreg
  have hv' : z ∉ P.errorVertices := fun hv' => hv (P.errorVertices_subset_exceptionalSet _ hv')
  have hext := P.eventually_circle_exterior_branch (n+1) q hz hv' hreg.2.1
  refine ⟨h.1.congr' ?_,h.2.1.congr' (hext.mono fun _ hw => (hEq hw).symm),h.2.2⟩
  have hCoord : ∀ᶠ w in 𝓝 z,
      (if q = 0 then jacobiLocalCoordinate (n+1) w else jacobiRightCoordinate (n+1) w) ∈ rhDomain := by
    fin_cases q
    · have hd : dist z (0:ℂ) = r := hz
      have hc : AnalyticAt ℂ (jacobiLocalCoordinate (n+1)) z :=
        analyticAt_const.mul (hL (hd ▸ hrL))
      simp only [Fin.isValue, ↓reduceIte, Fin.mk_zero, Fin.mk_one, one_ne_zero]
      exact hc.continuousAt (isOpen_rhDomain.mem_nhds (by simpa [circleRegular] using hreg.2.2))
    · have hd : dist z (1:ℂ) = r := hz
      have hc : AnalyticAt ℂ (jacobiRightCoordinate (n+1)) z :=
        analyticAt_const.mul (hR (hd ▸ hrR))
      simp only [Fin.isValue, ↓reduceIte, Fin.mk_zero, Fin.mk_one, one_ne_zero]
      exact hc.continuousAt (isOpen_rhDomain.mem_nhds (by simpa [circleRegular] using hreg.2.2))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hCoord,self_mem_nhdsWithin] with w hw hc
  apply (hEq _).symm
  fin_cases q
  · change ‖w-(0:ℂ)‖ < r at hc
    exact Or.inl (Or.inl ⟨by simpa only [mem_ball,dist_eq_norm] using hc,by simpa using hw⟩)
  · change ‖w-1‖ < r at hc
    exact Or.inl (Or.inr ⟨by simpa only [mem_ball,dist_eq_norm] using hc,by simpa using hw⟩)

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
