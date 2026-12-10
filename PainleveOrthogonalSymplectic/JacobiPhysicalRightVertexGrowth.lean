import PainleveOrthogonalSymplectic.JacobiPhysicalNonrealVertexGrowth
import PainleveOrthogonalSymplectic.RHModelAtInfinityZero

/-! The actual right inverse parametrix stays bounded near nonreal
matching points on the coordinate branch used by the physical error. -/

open Complex Filter Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

theorem exists_fixed_radius_right_inverse_bound_nonreal (a : ℝ) {b : ℝ} (hb : -1 < b) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ (N : ℕ), 0 < N → ∀ (p : ℂ), p.im ≠ 0 →
      dist p 1 ≤ r → IsBoundedUnder (· ≤ ·) (𝓝[jacobiRightCoordinate N ⁻¹' rhDomain] p)
        (fun z => ‖(jacobiRightLocalParametrix a b N z)⁻¹‖) := by
  obtain ⟨δE,hδE,hE⟩ := exists_uniform_ball_jacobiRightPrefactor a b
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_jacobiConformalPhaseRight.eventually_analyticAt
  obtain ⟨δS,hδS,hS⟩ := exists_ball_jacobiLocalCoordinate_norm_bounds
  obtain ⟨δD,hδD,hD⟩ := Metric.eventually_nhds_iff.mp (eventually_det_jacobiRightLocal a hb)
  let δ := min δE (min δC (min δS δD))
  refine ⟨δ,lt_min hδE (lt_min hδC (lt_min hδS hδD)),?_⟩
  intro r hr N hN p hp hpD
  obtain ⟨hrE,hrC,hrS,hrD⟩ : r < δE ∧ r < δC ∧ r < δS ∧ r < δD := by
    simpa only [δ,lt_min_iff] using hr.2
  have hPref := ((hE N hN).1 p (hpD.trans_lt hrE)).continuousAt
  have hCoord : AnalyticAt ℂ (jacobiRightCoordinate N) p :=
    analyticAt_const.mul (hC (hpD.trans_lt hrC))
  have hpNorm : ‖1-p‖ ≤ r := by simpa only [dist_eq_norm,norm_sub_rev] using hpD
  have hp₁ : 1-p ≠ 0 := fun h => hp (by
    have he : (1:ℂ) = p := sub_eq_zero.mp h
    simp [← he])
  have hBound := (hS N (1-p) (hpNorm.trans_lt hrS)).1
  have hξ : jacobiRightCoordinate N p ≠ 0 := by
    rw [jacobiRightCoordinate_reflect]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hBound)
  have hp₀ : p ≠ 0 := fun h => hp (by simp [h])
  have hp₁' : p ≠ 1 := fun h => hp (by simp [h])
  have hSzego := analyticAt_jacobiRightSzegoRoot a b (Or.inr hp)
    (Or.inr (by simpa using hp))
  have hnS := jacobiRightSzegoRoot_ne_zero a b hp₀ hp₁'
  have hDiag := (analyticAt_rhDiagonal_comp (hSzego.inv hnS) hSzego).continuousAt
  have hPhi := (analyticAt_jacobiPhi (Or.inl hp)).pow N
  have hPhiDiag := (analyticAt_rhDiagonal_comp
    (hPhi.inv (pow_ne_zero N (jacobiPhi_ne_zero p))) hPhi).continuousAt
  let l := 𝓝[jacobiRightCoordinate N ⁻¹' rhDomain] p
  have hl : l ≤ 𝓝 p := nhdsWithin_le_nhds
  have hBessel := hCoord.continuousAt.tendsto.isBoundedUnder_comp
    ((besselZeroModel_modelRH hb).isBoundedUnder_norm_nhds hξ)
  have hTheta : IsBoundedUnder (· ≤ ·) l (fun z => ‖besselThetaModel b (jacobiRightCoordinate N z)‖) := by
    obtain ⟨B,hB⟩ := hBessel.eventually_le
    refine isBoundedUnder_of_eventually_le (a := B) ?_
    filter_upwards [hB.filter_mono hl,show ∀ᶠ z in l, jacobiRightCoordinate N z ∈ rhDomain
      from self_mem_nhdsWithin] with z hz hc
    simpa only [Function.comp_apply,besselZeroModel,ite_eq_left hc] using hz
  have hShear : IsBoundedUnder (· ≤ ·) l (fun _ : ℂ => ‖rhLower (-jacobiRightBesselShear b)‖) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => le_rfl)
  have hRaw : IsBoundedUnder (· ≤ ·) l (fun z => ‖jacobiRightLocalParametrix a b N z‖) :=
    isBoundedUnder_norm_matrix_mul
      (isBoundedUnder_norm_matrix_mul
        (isBoundedUnder_norm_matrix_mul (hPref.tendsto.norm.isBoundedUnder_le.mono hl)
          (isBoundedUnder_norm_matrix_mul hShear hTheta))
        (hDiag.tendsto.norm.isBoundedUnder_le.mono hl))
      (hPhiDiag.tendsto.norm.isBoundedUnder_le.mono hl)
  apply isBoundedUnder_norm_matrix_inv_of_det_one_or_zero hRaw
  have hNear : ∀ᶠ z in 𝓝 p, z ∈ ball (1:ℂ) δD :=
    isOpen_ball.mem_nhds (hpD.trans_lt hrD)
  filter_upwards [hNear.filter_mono hl,(continuous_im.continuousAt.eventually_ne hp).filter_mono hl,
    show ∀ᶠ z in l, jacobiRightCoordinate N z ∈ rhDomain from self_mem_nhdsWithin] with z hz hzi hc
  exact Or.inl (hD (mem_ball.mp hz) N hN (Or.inl hzi) hc.1)

end PainleveOrthogonalSymplectic
