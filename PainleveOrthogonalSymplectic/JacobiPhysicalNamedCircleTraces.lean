import PainleveOrthogonalSymplectic.JacobiPhysicalCircleValues

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

open private physicalLeftCircle_slit from PainleveOrthogonalSymplectic.JacobiPhysicalCircleTraces

set_option maxHeartbeats 1600000 in
theorem exists_fixed_radius_matching_circle_values {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ (P : JacobiExteriorContour r)
      {t x : ℝ} (ht : 0 ≤ t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix),
      ModelRH a x Ψ C → P.HasRayAttachments (n+1) →
      ∀ (q : Fin 2) (z : ℂ), z ∈ Metric.sphere (JacobiExteriorContour.center q) r →
        JacobiExteriorContour.circleRegular (n+1) q z →
      let R := jacobiFiniteErrorMatrix ha hb ht n r Ψ (P.upperLens (n+1)) (P.lowerLens (n+1))
      let M := jacobiMatchingCircleMinus ha hb ht n Ψ q z
      let A := jacobiMatchingCirclePlus ha hb ht n q z
      let L := jacobiMatchingCircleLocal a b (n+1) Ψ q z
      let G := jacobiMatchingCircleDensity ha hb ht n Ψ q
      Tendsto R (𝓝[{w | ‖w-JacobiExteriorContour.center q‖ < r}] z) (𝓝 M) ∧
      Tendsto R (𝓝[{w | r < ‖w-JacobiExteriorContour.center q‖}] z) (𝓝 A) ∧
      A = M * (L * (jacobiOuterParametrix a b z)⁻¹) ∧ G z = A - M ∧
      ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H z ∧ G =ᶠ[𝓝 z] H := by
  classical
  obtain ⟨δLg,hδLg,hLg⟩ := exists_jacobiPolygonLeftCircle_region_filters
  obtain ⟨δRg,hδRg,hRg⟩ := exists_jacobiPolygonRightCircle_region_filters
  obtain ⟨δE,hδE,_,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_jacobiConformalPhase.eventually_analyticAt
  obtain ⟨δRC,hδRC,hRC⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_jacobiConformalPhaseRight.eventually_analyticAt
  obtain ⟨δA,hδA,hA⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_analyticAt_jacobiRightLocal a hb).and (eventually_det_jacobiRightLocal a hb))
  let δ := min δLg (min δRg (min δE (min δC (min δRC δA))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro r hr P t x ht n Ψ C hModel hAttach q z hz hReg
  obtain ⟨hrLg,hrRg,hrE,hrC,hrRC,hrA⟩ :
      r < δLg ∧ r < δRg ∧ r < δE ∧ r < δC ∧ r < δRC ∧ r < δA := by
    simpa only [δ,lt_min_iff] using hr.2
  have hN : 0<n+1 := Nat.succ_pos n
  have hHalf := P.upper.radius_lt_half
  have hNorm : ‖z-JacobiExteriorContour.center q‖=r := by
    simpa only [Metric.mem_sphere,dist_eq_norm] using hz
  fin_cases q
  · change ‖z - JacobiExteriorContour.center 0‖ = r at hNorm
    have hzNorm : ‖z‖ = r := by simpa using hNorm
    rcases hReg with ⟨hi,ho,hd₀⟩
    have hd : jacobiLocalCoordinate (n+1) z ∈ rhDomain := by simpa using hd₀
    have hzE : z∈Metric.ball (0:ℂ) δE := by
      simpa only [Metric.mem_ball,dist_zero_right,hzNorm] using hrE
    have hCoord : AnalyticAt ℂ (jacobiLocalCoordinate (n+1)) z :=
      analyticAt_const.mul (hC (by simpa only [dist_eq_norm,sub_zero,hzNorm] using hrC))
    have hSlit := physicalLeftCircle_slit ho (hzNorm ▸ hHalf)
    have hP : AnalyticAt ℂ (jacobiLocalParametrix (n+1) a b Ψ) z :=
      ((((hE (n+1) hN).1 z hzE).mul ((hModel.analytic _ hd).comp hCoord)).mul
        (analyticAt_jacobiLocalPhysicalGauge_left (n+1) a b hSlit.1 hSlit.2))
    have hDet : (jacobiLocalParametrix (n+1) a b Ψ z).det=1 := by
      simp only [jacobiLocalParametrix,Matrix.det_mul,(hE (n+1) hN).2.1 z hzE,hModel.det_eq_one hd,
        det_jacobiLocalPhysicalGauge (n+1) a b (jacobiOuterDomain_ne_zero ho)
        (jacobiOuterDomain_ne_one ho),one_mul]
    have hSel := jacobiPhysicalLeftCircle_selection (a := a) (b := b) hHalf (n+1) Ψ hzNorm
    have hreg := hLg r ⟨hr.1,hrLg⟩ hN P.upper P.lower hAttach.1 hAttach.2.1 hzNorm hi hd
    let u := decide (z∈jacobiLeftLensUpperSector (n+1))
    let l := decide (z∈jacobiLeftLensLowerSector (n+1))
    have hT := jacobiPhysicalCircleDensity_actual_traces ha hb ht n Ψ (P.upperLens (n+1))
      (P.lowerLens (n+1)) (c := 0) (u := u) (l := l) hr.1 (by simpa using hzNorm)
      ho (fun _ => hi)
      (by simpa [JacobiExteriorContour.upperLens,JacobiExteriorContour.lowerLens,u,l] using hreg.1)
      (by simpa [JacobiExteriorContour.upperLens,JacobiExteriorContour.lowerLens,u,l] using hreg.2)
      (by simpa using hSel.1) (by simpa using hSel.2) hP hDet
    have hFlags := eventually_jacobiLeftLens_sectors hCoord.continuousAt hd
    have hEq : jacobiMatchingCircleDensity ha hb ht n Ψ 0 =ᶠ[𝓝 z]
        jacobiPhysicalCircleDensity ha hb ht n u l (jacobiLocalParametrix (n+1) a b Ψ) := by
      filter_upwards [hFlags.1,hFlags.2] with w h1 h2
      simp [jacobiMatchingCircleDensity,jacobiMatchingCircleUpperFlag,jacobiMatchingCircleLowerFlag,
        jacobiMatchingCircleLocal,u,l,h1,h2]
    have hJump := jacobiFiniteError_circle_jump (S := jacobiLensT ha hb ht n z *
        jacobiPhysicalCircleBranch (n+1) a b u l z) (O := jacobiOuterParametrix a b z) hDet
    refine ⟨?_,?_,?_,?_,⟨_,hT.2.2.1,hEq⟩⟩ <;>
      simp only [jacobiMatchingCircleMinus,jacobiMatchingCirclePlus,jacobiMatchingCircleDensity,
        jacobiMatchingCircleUpperFlag,jacobiMatchingCircleLowerFlag,jacobiMatchingCircleLocal,
        sub_zero]
    · exact hT.1
    · exact hT.2.1
    · exact hJump
    · exact hT.2.2.2
  · have hzNorm : ‖z-1‖ = r := by
      change ‖z-JacobiExteriorContour.center 1‖=r at hNorm
      simpa using hNorm
    rcases hReg with ⟨hi,ho,hd₀⟩
    have hd : jacobiRightCoordinate (n+1) z ∈ rhDomain := by simpa using hd₀
    have hCoord : ContinuousAt (jacobiRightCoordinate (n+1)) z :=
      (analyticAt_const.mul (hRC (y := z) (by simpa only [dist_eq_norm,hzNorm] using hrRC))).continuousAt
    have hLocal := hA (y := z) (by simpa only [dist_eq_norm,hzNorm] using hrA)
    have hP := hLocal.1 (n+1) hN (Or.inl hi) hd
    have hDet := hLocal.2 (n+1) hN ho hd.1
    have hSel := jacobiPhysicalRightCircle_selection (a := a) (b := b) hHalf (n+1) Ψ hzNorm
    have hreg := hRg r ⟨hr.1,hrRg⟩ hN P.upper P.lower hAttach.2.2.1 hAttach.2.2.2 hzNorm hi hd
    let u := decide (z∈jacobiRightUpperModelSector (n+1))
    let l := decide (z∈jacobiRightLowerModelSector (n+1))
    have hT := jacobiPhysicalCircleDensity_actual_traces ha hb ht n Ψ (P.upperLens (n+1))
      (P.lowerLens (n+1)) (c := 1) (u := u) (l := l) (P := jacobiRightLocalParametrix a b (n+1)) hr.1 hzNorm ho (fun _ => hi)
      (by simpa [JacobiExteriorContour.upperLens,JacobiExteriorContour.lowerLens,u,l] using hreg.1)
      (by simpa [JacobiExteriorContour.upperLens,JacobiExteriorContour.lowerLens,u,l] using hreg.2)
      hSel.1 hSel.2 hP hDet
    have hFlags := eventually_jacobiRightModelSector_mem_iff hi hCoord hd
    have hEq : jacobiMatchingCircleDensity ha hb ht n Ψ 1 =ᶠ[𝓝 z]
        jacobiPhysicalCircleDensity ha hb ht n u l (jacobiRightLocalParametrix a b (n+1)) := by
      filter_upwards [hFlags] with w hw
      simp [jacobiMatchingCircleDensity,jacobiMatchingCircleUpperFlag,jacobiMatchingCircleLowerFlag,
        jacobiMatchingCircleLocal,u,l,hw.1,hw.2]
    have hJump := jacobiFiniteError_circle_jump (S := jacobiLensT ha hb ht n z *
        jacobiPhysicalCircleBranch (n+1) a b u l z) (O := jacobiOuterParametrix a b z) hDet
    refine ⟨?_,?_,?_,?_,⟨_,hT.2.2.1,hEq⟩⟩ <;>
      simp only [jacobiMatchingCircleMinus,jacobiMatchingCirclePlus,jacobiMatchingCircleDensity,
        jacobiMatchingCircleUpperFlag,jacobiMatchingCircleLowerFlag,jacobiMatchingCircleLocal,
        JacobiExteriorContour.center_one,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    · exact hT.1
    · exact hT.2.1
    · exact hJump
    · exact hT.2.2.2

end PainleveOrthogonalSymplectic
