import PainleveOrthogonalSymplectic.JacobiMatchingAngularGerms
import PainleveOrthogonalSymplectic.JacobiPhysicalContourChoice
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Nonreal exceptional matching-circle points are actual model-ray crossings. -/
open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

open private point_notMem_circle_of_pos eq_circle_piece_of_mem_spheres
  from PainleveOrthogonalSymplectic.JacobiPhysicalContourGeometry

/-- Each actual attachment lies on its own circle and pulls back the stated lateral ray. -/
theorem HasRayAttachments.attachment_coordinate {r : ℝ} {P : JacobiExteriorContour r} {N : ℕ}
    (hA : P.HasRayAttachments N) (k : Piece) :
    ∃ j : Fin 3, jacobiMatchingCircleCoordinate N k.2 (P.attachment k)∈rhRay j := by
  rcases k with ⟨b,i⟩
  cases b <;> fin_cases i
  · exact ⟨0,by simpa [attachment] using hA.2.1⟩
  · exact ⟨2,by simpa [attachment] using hA.2.2.2⟩
  · exact ⟨2,by simpa [attachment] using hA.1⟩
  · exact ⟨0,by simpa [attachment] using hA.2.2.1⟩

/-- A bridge is outside both matching circles, including their endpoints. -/
theorem bridge_notMem_matching_sphere {r : ℝ} (P : JacobiExteriorContour r) (k : Piece) (q : Fin 2) :
    P.bridge k∉Metric.sphere (center q) r := by
  rw [← P.point_length k]
  exact point_notMem_circle_of_pos P k q ⟨P.length_pos k,le_rfl⟩

/-- The two matching spheres are disjoint for every admissible physical contour. -/
theorem matching_sphere_index_eq {r : ℝ} (P : JacobiExteriorContour r) {p : ℂ} {q j : Fin 2}
    (hq : p∈Metric.sphere (center q) r) (hj : p∈Metric.sphere (center j) r) : q=j :=
  eq_circle_piece_of_mem_spheres P.upper.radius_lt_half hq hj

private theorem exceptional_nonreal_coordinate_mem_ray_of_ne_zero {r : ℝ} (P : JacobiExteriorContour r)
    {N : ℕ} (hA : P.HasRayAttachments N) {q : Fin 2} {p : ℂ}
    (hp : p∈Metric.sphere (center q) r) (hIm : p.im≠0)
    (hZero : jacobiMatchingCircleCoordinate N q p≠0) (hExc : p∈P.exceptionalSet N) :
    ∃ j : Fin 3, jacobiMatchingCircleCoordinate N q p∈rhRay j := by
  rcases hExc with hVertex|hBad
  · rcases hVertex with ⟨k,rfl⟩|⟨k,rfl⟩
    · have hOwn : P.attachment k∈Metric.sphere (center k.2) r := by
        simpa only [Metric.mem_sphere,dist_eq_norm] using P.attachment_radius k
      have hq : q=k.2 := P.matching_sphere_index_eq hp hOwn
      subst q
      exact HasRayAttachments.attachment_coordinate hA k
    · exact (P.bridge_notMem_matching_sphere k q hp).elim
  · obtain ⟨j,hjSphere,hjBad⟩ := mem_iUnion.mp hBad
    have hjq : j=q := P.matching_sphere_index_eq hjSphere hp
    subst j
    have hNot : jacobiMatchingCircleCoordinate N q p∉rhDomain := by
      intro hD
      apply hjBad
      exact ⟨hIm,Or.inl hIm,by simpa [jacobiMatchingCircleCoordinate] using hD⟩
    by_contra! hNo
    exact hNot ⟨hZero,hNo⟩

/-- Choose the radius before the rank: every coordinate on either matching
sphere is nonzero, so an exceptional nonreal point belongs to a genuine
strictly positive model ray. -/
theorem exists_radius_nonreal_exceptional_model_ray :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ (P : JacobiExteriorContour r) (N : ℕ), 0<N →
      P.HasRayAttachments N → ∀ (q : Fin 2) (p : ℂ), p∈Metric.sphere (center q) r → p.im≠0 →
      p∈P.exceptionalSet N → ∃ j : Fin 3, jacobiMatchingCircleCoordinate N q p∈rhRay j := by
  obtain ⟨δ,hδ,hScale⟩ := exists_jacobiLocalCoordinate_matching_circle
  refine ⟨δ,hδ,fun r hr P N hN hA q p hp hIm hExc => ?_⟩
  apply P.exceptional_nonreal_coordinate_mem_ray_of_ne_zero hA hp hIm ?_ hExc
  have hBound : 2*r*(N:ℝ)^2 ≤ ‖jacobiMatchingCircleCoordinate N q p‖ := by
    fin_cases q
    · simpa using (hScale r hr.1 hr.2 N p (by simpa using hp)).1
    · have hp' : 1-p∈Metric.sphere (0:ℂ) r := by
        simpa [Metric.mem_sphere,dist_eq_norm,center,norm_sub_rev] using hp
      simpa [jacobiRightCoordinate_reflect] using
        (hScale r hr.1 hr.2 N (1-p) hp').1
  have hNr : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hLower : 0<2*r*(N:ℝ)^2 := mul_pos (mul_pos (by norm_num) hr.1) (pow_pos hNr 2)
  exact norm_pos_iff.mp (hLower.trans_le hBound)

/-- Direct nonreal exceptional-vertex germs for the actual canonical density,
with no model-ray premise remaining at the point. -/
theorem exists_matchingCircleDensity_nonreal_exceptional_entry_germs {a b : ℝ}
    (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ (P : JacobiExteriorContour r)
      {t x : ℝ} (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix),
      ModelRH a x Ψ C → P.HasRayAttachments (n+1) →
      ∀ (q : Fin 2) (p : ℂ), p∈Metric.sphere (center q) r → p.im≠0 →
        p∈P.exceptionalSet (n+1) → ∀ i l : Fin 2,
        ∃ θ e : ℝ, ∃ H₁ H₂ : ℂ → ℂ,
          p-center q=circleMap 0 r θ ∧ 0<e ∧
          AnalyticAt ℂ H₁ (p-center q) ∧ AnalyticAt ℂ H₂ (p-center q) ∧
          (∀ s∈Ioo (θ-e) θ, jacobiMatchingCircleDensity ha hb ht n Ψ q
            (center q+circleMap 0 r s) i l=H₁ (circleMap 0 r s)) ∧
          (∀ s∈Ioo θ (θ+e), jacobiMatchingCircleDensity ha hb ht n Ψ q
            (center q+circleMap 0 r s) i l=H₂ (circleMap 0 r s)) := by
  obtain ⟨dG,hdG,hG⟩ := exists_jacobiMatchingCircleDensity_nonreal_ray_entry_germs ha hb
  obtain ⟨dR,hdR,hR⟩ := exists_radius_nonreal_exceptional_model_ray
  refine ⟨min dG dR,lt_min hdG hdR,?_⟩
  intro r hr P t x ht n Ψ C hModel hA q p hp hIm hExc i l
  obtain ⟨j,hRay⟩ := hR r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ P (n+1) (Nat.succ_pos n) hA q p hp hIm hExc
  have hpNorm : ‖p-center q‖=r := by simpa only [Metric.mem_sphere,dist_eq_norm] using hp
  exact hG r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ ht n Ψ C hModel q p j hpNorm hIm hRay i l

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
