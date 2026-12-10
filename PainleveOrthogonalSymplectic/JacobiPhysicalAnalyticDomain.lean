import PainleveOrthogonalSymplectic.JacobiPhysicalContourChoice
import PainleveOrthogonalSymplectic.RHFiniteContourHolomorphicGlue

/-! The dense branch domain on which the literal finite Jacobi error
agrees with its analytic extension off the physical contour. -/

open Complex Filter Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

def exteriorRegion : Set ℂ := {z | r < ‖z‖ ∧ r < ‖z-1‖} ∩ P.polygonᶜ

theorem isOpen_exteriorRegion : IsOpen P.exteriorRegion :=
  ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)).inter
    P.isCompact_polygon.isClosed.isOpen_compl

open private norm_point_sub_own_center_gt from PainleveOrthogonalSymplectic.JacobiPhysicalContourGeometry

/-- Points of the polygon stay outside both open matching disks. -/
theorem le_norm_sub_center_of_mem_polygon {z : ℂ} (hz : z ∈ P.polygon) (q : Fin 2) :
    r ≤ ‖z - center q‖ := by
  rw [P.polygon_eq_iUnion_segmentSupport] at hz
  obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.mp hz
  have hu (h : q = k.2) : r ≤ ‖P.point k s - center q‖ := by
    subst q
    rcases eq_or_lt_of_le hs.1 with he | hpos
    · simpa [←he,point] using (P.attachment_radius k).ge
    · exact (norm_point_sub_own_center_gt P k hpos).le
  by_cases h : q = k.2
  · exact hu h
  · have ht : s / P.length k ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 (P.length_pos k).le, (div_le_one₀ (P.length_pos k)).mpr hs.2⟩
    rw [P.point_eq_segment]
    rcases k with ⟨b,j⟩
    cases b <;> fin_cases j <;> fin_cases q <;> try contradiction
    · exact P.lower.radius_lt_half.le.trans (by simpa [attachment,bridge] using (P.lower.distance_other_center ht).1)
    · exact P.lower.radius_lt_half.le.trans (by simpa [attachment,bridge] using (P.lower.distance_other_center ht).2)
    · exact P.upper.radius_lt_half.le.trans (by simpa [attachment,bridge] using (P.upper.distance_other_center ht).1)
    · exact P.upper.radius_lt_half.le.trans (by simpa [attachment,bridge] using (P.upper.distance_other_center ht).2)


theorem other_radius_lt_of_mem_disk (hHalf : r < 1/2) (q : Fin 2) {z : ℂ}
    (hz : z ∈ ball (center q) r) : r < ‖z - center (1-q)‖ := by
  have hball : ‖z - center q‖ < r := by simpa only [mem_ball,dist_eq_norm] using hz
  have hsum : (1:ℝ) ≤ ‖z‖ + ‖z-1‖ := by
    have h := norm_sub_le z (z-1)
    rw [show z - (z-1) = 1 by ring,norm_one] at h
    exact h
  fin_cases q
  · change ‖z - (0:ℂ)‖ < r at hball
    change r < ‖z-1‖
    rw [sub_zero] at hball
    linarith
  · change ‖z-1‖ < r at hball
    change r < ‖z-(0:ℂ)‖
    rw [sub_zero]
    linarith

theorem disk_subset_compl_errorContour (q : Fin 2) : ball (center q) r ⊆ P.errorContourᶜ := by
  intro z hz hC
  have hq : ‖z-center q‖ < r := by simpa only [mem_ball,dist_eq_norm] using hz
  have hOther := other_radius_lt_of_mem_disk P.upper.radius_lt_half q hz
  rcases hC with (h₀ | h₁) | hp
  · have he : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using h₀
    fin_cases q
    · exact (ne_of_lt (by simpa using hq : ‖z‖ < r)) he
    · change r < ‖z - center 0‖ at hOther
      exact (ne_of_gt (by simpa using hOther : r < ‖z‖)) he
  · have he : ‖z-1‖=r := by simpa only [mem_sphere,dist_eq_norm] using h₁
    fin_cases q
    · change r < ‖z - center 1‖ at hOther
      exact (ne_of_gt (by simpa using hOther : r < ‖z-1‖)) he
    · exact (ne_of_lt (by simpa using hq : ‖z-1‖ < r)) he
  · exact hq.not_ge (P.le_norm_sub_center_of_mem_polygon hp q)

theorem exteriorRegion_subset_compl_errorContour : P.exteriorRegion ⊆ P.errorContourᶜ := by
  intro z hz hC
  rcases hC with (h₀ | h₁) | hp
  · exact (ne_of_gt hz.1.1) (by simpa only [mem_sphere,dist_zero_right] using h₀)
  · exact (ne_of_gt hz.1.2) (by simpa only [mem_sphere,dist_eq_norm] using h₁)
  · exact hz.2 hp

theorem compl_errorContour_eq_regions :
    P.errorContourᶜ = (ball (0 : ℂ) r ∪ ball (1 : ℂ) r) ∪ P.exteriorRegion := by
  apply Subset.antisymm
  · intro z hz
    have h₀ : ‖z‖ ≠ r := fun h => hz (Or.inl (Or.inl (by simpa only [mem_sphere,dist_zero_right])))
    have h₁ : ‖z-1‖ ≠ r := fun h => hz (Or.inl (Or.inr (by simpa only [mem_sphere,dist_eq_norm])))
    rcases lt_or_gt_of_ne h₀ with hn₀ | hn₀
    · exact Or.inl (Or.inl (by simpa only [mem_ball,dist_zero_right]))
    rcases lt_or_gt_of_ne h₁ with hn₁ | hn₁
    · exact Or.inl (Or.inr (by simpa only [mem_ball,dist_eq_norm]))
    · exact Or.inr ⟨⟨hn₀,hn₁⟩,fun hp => hz (Or.inr hp)⟩
  · exact union_subset (union_subset
      (by simpa only [center_zero] using P.disk_subset_compl_errorContour 0)
      (by simpa only [center_one] using P.disk_subset_compl_errorContour 1))
      P.exteriorRegion_subset_compl_errorContour

/-- Off-ray raw branches in each disk and the off-cut raw branch outside. -/
def branchDomain (N : ℕ) : Set ℂ :=
  ((ball (0 : ℂ) r ∩ jacobiLocalCoordinate N ⁻¹' rhDomain) ∪
   (ball (1 : ℂ) r ∩ jacobiRightCoordinate N ⁻¹' rhDomain)) ∪
    (P.exteriorRegion ∩ jacobiOuterDomain)

theorem branchDomain_subset_compl_errorContour (N : ℕ) :
    P.branchDomain N ⊆ P.errorContourᶜ :=
  union_subset (union_subset
    (inter_subset_left.trans (by simpa only [center_zero] using P.disk_subset_compl_errorContour 0))
    (inter_subset_left.trans (by simpa only [center_one] using P.disk_subset_compl_errorContour 1)))
    (inter_subset_left.trans P.exteriorRegion_subset_compl_errorContour)

theorem dense_jacobiOuterDomain : Dense jacobiOuterDomain :=
  ((dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im).mono fun _ h => Or.inl h

/-- One sufficiently small radius makes the raw branches dense in the
plane, uniformly for every positive rank. -/
theorem exists_radius_dense_branchDomain :
    ∃ η > (0 : ℝ), ∀ r ∈ Ioo 0 η, ∀ (P : JacobiExteriorContour r) N,
      0 < N → Dense (P.branchDomain N) := by
  obtain ⟨δ,ε,hδ,hε,hLeft,hRight⟩ := exists_uniform_jacobiLocalCoordinate_inverse
  obtain ⟨η,hη,hScale⟩ := exists_ball_jacobiLocalCoordinate_norm_bounds
  let η' := min δ (min η (ε/6))
  refine ⟨η', lt_min hδ (lt_min hη (by positivity)),?_⟩
  intro r hr P N hN
  have hrδ : r < δ := hr.2.trans_le (min_le_left _ _)
  have hrη : r < η := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrε : r < ε/6 := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hC (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      z ∈ closure (ball (0 : ℂ) r ∩ jacobiLocalCoordinate N ⁻¹' rhDomain) := by
    let c := jacobiLocalCoordinate N
    let v := jacobiLocalCoordinateInverse N
    have hzn : ‖z‖ < r := by simpa only [mem_ball,dist_zero_right] using hz
    have hv : v (c z) = z := hLeft N hN z (hzn.trans hrδ)
    have hd : ‖c z‖ < ε*(N:ℝ)^2 := by
      have h := (hScale N z (hzn.trans hrη)).2
      have hp : 0 < (N:ℝ)^2 := by positivity
      exact h.trans_lt (by
        have hlt := mul_lt_mul_of_pos_right (show 6*‖z‖ < ε by linarith) hp
        linarith only [hlt, show 6*(N : ℝ)^2*‖z‖ = (6*‖z‖)*(N:ℝ)^2 by ring])
    rw [_root_.mem_closure_iff]
    intro U hU hzU
    have hTc : Tendsto v (𝓝[rhDomain] (c z)) (𝓝 z) := by
      have hvT : Tendsto v (𝓝[rhDomain] (c z)) (𝓝 (v (c z))) :=
        (analyticAt_jacobiLocalCoordinateInverse N (c z)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa only [hv] using hvT
    haveI : NeBot (𝓝[rhDomain] (c z)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain _)
    have hE : ∀ᶠ w in 𝓝[rhDomain] (c z), v w ∈ U ∩ ball (0 : ℂ) r :=
      hTc.eventually ((hU.inter isOpen_ball).mem_nhds ⟨hzU,hz⟩)
    have hF : ∀ᶠ w in 𝓝[rhDomain] (c z), ‖w‖ < ε*(N:ℝ)^2 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hd)
    obtain ⟨w,hwU,hwR,hwD⟩ := (hE.and (hF.and self_mem_nhdsWithin)).exists
    refine ⟨v w,hwU.1,hwU.2,?_⟩
    change jacobiLocalCoordinate N (jacobiLocalCoordinateInverse N w) ∈ rhDomain
    rw [(hRight N hN w hwR).2]
    exact hwD
  have hR (z : ℂ) (hz : z ∈ ball (1 : ℂ) r) :
      z ∈ closure (ball (1 : ℂ) r ∩ jacobiRightCoordinate N ⁻¹' rhDomain) := by
    let flip := fun w : ℂ => 1-w
    have hc : Continuous flip := continuous_const.sub continuous_id
    have hf (w : ℂ) : flip (flip w) = w := by dsimp [flip]; ring
    have hb (w : ℂ) : flip w ∈ ball (0:ℂ) r ↔ w ∈ ball (1:ℂ) r := by
      change dist (1-w) (0:ℂ) < r ↔ dist w (1:ℂ) < r
      rw [dist_zero_right,dist_eq_norm,norm_sub_rev]
    have h := hC (flip z) ((hb z).mpr hz)
    have hi : z ∈ closure (flip '' (ball 0 r ∩ jacobiLocalCoordinate N ⁻¹' rhDomain)) := by
      have h' : flip (flip z) ∈ closure (flip '' (ball 0 r ∩ jacobiLocalCoordinate N ⁻¹' rhDomain)) :=
        image_closure_subset_closure_image hc (mem_image_of_mem flip h)
      simpa only [hf] using h'
    apply closure_mono ?_ hi
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨(hb (flip w)).mp (by simpa only [hf] using hw.1), ?_⟩
    change jacobiRightCoordinate N (flip w) ∈ rhDomain
    rw [jacobiRightCoordinate_reflect]
    change jacobiLocalCoordinate N (flip (flip w)) ∈ rhDomain
    simpa only [hf,mem_preimage] using hw.2
  apply Dense.of_closure
  apply P.dense_compl_errorContour.mono
  intro z hz
  rw [P.compl_errorContour_eq_regions] at hz
  rcases hz with (h | h) | h
  · exact closure_mono (fun _ h => Or.inl (Or.inl h)) (hC z h)
  · exact closure_mono (fun _ h => Or.inl (Or.inr h)) (hR z h)
  · exact closure_mono (fun _ h => Or.inr h)
      (dense_jacobiOuterDomain.open_subset_closure_inter P.isOpen_exteriorRegion h)

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
