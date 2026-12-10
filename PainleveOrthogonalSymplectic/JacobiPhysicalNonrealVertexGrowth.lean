import PainleveOrthogonalSymplectic.JacobiPhysicalGlobalError
import PainleveOrthogonalSymplectic.JacobiPhysicalVertexGrowth
import PainleveOrthogonalSymplectic.JacobiLeftCircleSymbol

/-! Local bounds for the physical error at nonreal points. Each inverse
parametrix is needed only on the closed region where its branch can occur. -/

open Complex Filter Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

open private isOpen_jacobiOuterDomain_symbol from PainleveOrthogonalSymplectic.JacobiLeftCircleSymbol

open private analyticAt_matrix_inv_of_eventually_det_one from
  PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry

private theorem exists_eventually_bound_on_disk {r : ℝ} {p c : ℂ} {f : ℂ → RHMatrix}
    (hBound : dist p c ≤ r → IsBoundedUnder (· ≤ ·) (𝓝 p) (fun z => ‖f z‖)) :
    ∃ K : ℝ, ∀ᶠ z in 𝓝 p, z ∈ ball c r → ‖f z‖ ≤ K := by
  by_cases hp : dist p c ≤ r
  · obtain ⟨K,hK⟩ := (hBound hp).eventually_le
    exact ⟨K,hK.mono fun _ h _ => h⟩
  · refine ⟨0,?_⟩
    have hFar : ∀ᶠ z in 𝓝 p, r < dist z c :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds (lt_of_not_ge hp)
    exact hFar.mono fun _ h hz => (h.not_gt (mem_ball.mp hz)).elim

theorem exists_fixed_radius_rawError_bound_nonreal_of_right {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ (P : JacobiExteriorContour r)
      {t x : ℝ} (ht : 0 ≤ t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix),
      ModelRH a x Ψ C → ∀ (p : ℂ), p.im ≠ 0 →
      (dist p 1 ≤ r → IsBoundedUnder (· ≤ ·) (𝓝[jacobiRightCoordinate (n+1) ⁻¹' rhDomain] p)
        (fun z => ‖(jacobiRightLocalParametrix a b (n+1) z)⁻¹‖)) →
      IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p) (fun z => ‖P.rawError ha hb ht n Ψ z‖) := by
  obtain ⟨δE,hδE,_,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_jacobiConformalPhase.eventually_analyticAt
  obtain ⟨δS,hδS,hS⟩ := exists_ball_jacobiLocalCoordinate_norm_bounds
  let δ := min δE (min δC δS)
  refine ⟨δ,lt_min hδE (lt_min hδC hδS),?_⟩
  intro r hr P t x ht n Ψ C hModel p hp hRight
  obtain ⟨hrE,hrC,hrS⟩ : r < δE ∧ r < δC ∧ r < δS := by
    simpa only [δ,lt_min_iff] using hr.2
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  have hLeft (hpD : dist p 0 ≤ r) :
      IsBoundedUnder (· ≤ ·) (𝓝 p) (fun z => ‖(jacobiLocalParametrix N a b Ψ z)⁻¹‖) := by
    have hdE : p ∈ ball (0:ℂ) δE := hpD.trans_lt hrE
    have hg := (hE N hN).1 p hdE
    have hDet : ∀ᶠ z in 𝓝 p, (jacobiLocalAnalyticPrefactor N a b z).det=1 :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hdE) (hE N hN).2.1
    have hCoord : AnalyticAt ℂ (jacobiLocalCoordinate N) p :=
      analyticAt_const.mul (hC (hpD.trans_lt hrC))
    have hpNorm : ‖p‖ ≤ r := by simpa only [dist_zero_right] using hpD
    have hp₀ : p ≠ 0 := fun h => hp (by simp [h])
    have hBound := (hS N p (hpNorm.trans_lt hrS)).1
    have hξ : jacobiLocalCoordinate N p ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hBound)
    exact isBoundedUnder_norm_jacobiLocalParametrix_inv_nonreal b N hModel hp
      hg.continuousAt hDet hCoord.continuousAt hξ
  have hOuterAnalytic := analyticAt_jacobiOuterParametrix a b (Or.inl hp)
  have hOuterDet : ∀ᶠ z in 𝓝 p, (jacobiOuterParametrix a b z).det=1 :=
    Filter.mem_of_superset (isOpen_jacobiOuterDomain_symbol.mem_nhds (Or.inl hp))
      (fun _ hz => det_jacobiOuterParametrix a b hz)
  have hOuter := (analyticAt_matrix_inv_of_eventually_det_one hOuterAnalytic hOuterDet).continuousAt
  obtain ⟨L,hL⟩ := exists_eventually_bound_on_disk hLeft
  have hRightNear : ∃ K : ℝ, ∀ᶠ z in 𝓝 p,
      z ∈ ball (1:ℂ) r → jacobiRightCoordinate N z ∈ rhDomain →
        ‖(jacobiRightLocalParametrix a b N z)⁻¹‖ ≤ K := by
    by_cases hpD : dist p 1 ≤ r
    · obtain ⟨K,hK⟩ := (hRight hpD).eventually_le
      rw [eventually_nhdsWithin_iff] at hK
      exact ⟨K,hK.mono fun _ h _ hc => h hc⟩
    · have hFar : ∀ᶠ z in 𝓝 p, r < dist z 1 :=
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds (lt_of_not_ge hpD)
      exact ⟨0,hFar.mono fun _ h hz _ => (h.not_gt (mem_ball.mp hz)).elim⟩
  obtain ⟨K,hK⟩ := hRightNear
  obtain ⟨O,hO⟩ := hOuter.tendsto.norm.isBoundedUnder_le.eventually_le
  have hP : IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain N] p)
      (fun z => ‖(jacobiFiniteErrorParametrix a b r N Ψ z)⁻¹‖) := by
    refine isBoundedUnder_of_eventually_le (a := max L (max K O)) ?_
    filter_upwards [hL.filter_mono nhdsWithin_le_nhds,hK.filter_mono nhdsWithin_le_nhds,
      hO.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hzL hzK hzO hzD
    unfold jacobiFiniteErrorParametrix
    split_ifs with hL' hK'
    · exact (hzL hL').trans (le_max_left _ _)
    · have hzR : jacobiRightCoordinate N z ∈ rhDomain := by
        rcases hzD with (hzD | hzD) | hzD
        · exact (hL' hzD.1).elim
        · exact hzD.2
        · exact (hzD.1.1.2.not_gt (by simpa only [mem_ball,dist_eq_norm] using hK')).elim
      exact (hzK hK' hzR).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hzO.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact isBoundedUnder_norm_matrix_mul
    ((isBoundedUnder_norm_jacobiLensS_nonreal ha hb ht n (P.upperLens N) (P.lowerLens N) hp).mono
      nhdsWithin_le_nhds) hP

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
