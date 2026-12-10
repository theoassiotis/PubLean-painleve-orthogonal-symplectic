import PainleveOrthogonalSymplectic.JacobiPhysicalContourChoice
import PainleveOrthogonalSymplectic.JacobiLeftFIKReconstruction
import PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry

/-! Proposition 1.8's exact endpoint factorization for the finite error
continued from the physical polygon and the fixed matching disks. -/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

private theorem upperLens_iff_left_disk (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r) :
    z ∈ P.upperLens N ↔ z ∈ jacobiLeftLensUpper N r := by
  simpa only [upperLens,jacobiPolygonUpperLens,jacobiLeftLensUpper,mem_inter_iff,hz,true_and] using
    jacobiPolygonGlobalLensRegion_left_disk_iff (σ := 1) P.upper.radius_lt_half
      P.upperLeft P.upperRight (jacobiLeftLensUpperSector N) (jacobiRightUpperModelSector N) hz

private theorem lowerLens_iff_left_disk (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r) :
    z ∈ P.lowerLens N ↔ z ∈ jacobiLeftLensLower N r := by
  simpa only [lowerLens,jacobiPolygonLowerLens,jacobiLeftLensLower,mem_inter_iff,hz,true_and] using
    jacobiPolygonGlobalLensRegion_left_disk_iff (σ := -1) P.upper.radius_lt_half
      P.lowerLeft P.lowerRight (jacobiLeftLensLowerSector N) (jacobiRightLowerModelSector N) hz

/-- A continuous value at the origin is determined by its agreement off
the model rays in the physical disk. The inverse coordinate transports a
dense approach through the actual model domain. -/
theorem eq_at_zero_of_agree_on_left_model_domain {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r)
    {F G : ℂ → RHMatrix} (hF : ContinuousAt F 0) (hG : ContinuousAt G 0)
    (hAgree : ∀ z ∈ Metric.ball (0 : ℂ) r, jacobiLocalCoordinate N z ∈ rhDomain → F z = G z) :
    F 0 = G 0 := by
  let v := jacobiLocalCoordinateInverse N
  let l := 𝓝[rhDomain] (0 : ℂ)
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain 0)
  have hv : Tendsto v l (𝓝 (0 : ℂ)) := by
    have h := (analyticAt_jacobiLocalCoordinateInverse N 0).continuousAt.tendsto
    simpa only [v, jacobiLocalCoordinateInverse, zero_div, jacobiPhaseInverse_zero] using
      h.mono_left (nhdsWithin_le_nhds (s := rhDomain))
  apply tendsto_nhds_unique_of_eventuallyEq (hF.tendsto.comp hv) (hG.tendsto.comp hv)
  filter_upwards [hv.eventually (Metric.ball_mem_nhds (0 : ℂ) hr),self_mem_nhdsWithin,
    (jacobiLocalCoordinate_coordinateInverse hN).filter_mono
      (nhdsWithin_le_nhds (s := rhDomain))] with z hz hDom hInv
  exact hAgree _ hz (hInv.symm ▸ hDom)

/-- The finite error continued from the actual left disk gives equation (167),
with the precise scaling and the model coefficient derivative used by the
finite correction theorem. The radius is chosen before the rank and time. -/
theorem exists_fixed_radius_standardTime_endpoint_factorization
    {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ η > (0 : ℝ), ∀ r ∈ Ioo 0 η, ∀ (P : JacobiExteriorContour r) (n : ℕ) (x : ℝ),
      ∀ hx : 0 < x,
      let t : ℝ := x/(2*((n+1:ℕ):ℝ)^2)
      let ht : (0:ℝ)≤t := div_nonneg hx.le (by positivity)
      ∃ F : ℂ → RHMatrix, AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r, jacobiLocalCoordinate (n+1) z ∈ rhDomain →
          F z = jacobiFiniteErrorMatrix ha hb ht n r (Ψ x) (P.upperLens (n+1)) (P.lowerLens (n+1)) z) ∧
        ∃ Q : RHMatrix, Q.det = 1 ∧ HasDerivAt C (rhSigma3Conjugate Q) x ∧
          jacobiFIKMatrix ha hb ht n 0 =
            rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * F 0 *
              jacobiEndpointPrefactorAtZero (n+1) a b * Q *
              rhDiagonal (jacobiEndpointGaugeAtZero (n+1) a t) (jacobiEndpointGaugeAtZero (n+1) a t)⁻¹ := by
  obtain ⟨ηE,hηE,hExt⟩ := exists_uniform_jacobiLeftFiniteError_analytic_extension ha hb
  obtain ⟨ηC,hηC,hCoord⟩ := exists_uniform_jacobiLocalCoordinate_full_cut_traces
  refine ⟨min ηE ηC,lt_min hηE hηC,?_⟩
  intro r hr P n x hx
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  let t : ℝ := x/(2*((N:ℕ):ℝ)^2)
  have ht : 0 < t := by dsimp [t]; positivity
  have hScale : 2*(N:ℝ)^2*t=x := by dsimp [t]; field_simp
  have hM : ModelRH a (2*(N:ℝ)^2*t) (Ψ x) (C x) := by
    rw [hScale]
    exact hModel x hx
  obtain ⟨F,hF,hFagree⟩ := hExt r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ n ht hM
    (P.upperLens N) (P.lowerLens N) (fun z hz => P.upperLens_iff_left_disk N hz)
    (fun z hz => P.lowerLens_iff_left_disk N hz)
  refine ⟨F,hF,hFagree,?_⟩
  let Fcut := fun w : ℝ => F (w:ℂ)
  have hFzero : ContinuousAt Fcut 0 := by
    have hReal : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
    exact ((hF 0 (Metric.mem_ball_self hr.1)).continuousAt.tendsto).comp hReal
  have hLeft (w : ℝ) (hw : w ∈ Ioo 0 r)
    (hL : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (w:ℂ), z ∈ jacobiLeftLensUpper N r) :
      ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (w:ℂ),
        z ∈ Metric.ball (0 : ℂ) r ∧ jacobiLocalCoordinate N z ∈ rhDomain ∧ z ∈ P.upperLens N := by
    have hwB : (w:ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, Real.norm_of_nonneg hw.1.le] using hw.2
    have hJ := hCoord w ⟨hw.1,hw.2.trans (hr.2.trans_le (min_le_right _ _))⟩ hN
    have hReg := hJ.1.eventually (self_mem_nhdsWithin :
      rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) false ∈
        𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) false] (-(jacobiHardEdgeRadius N w : ℂ)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hwB),hReg,hL] with z hz hD hU
    exact ⟨hz,hD.1,(P.upperLens_iff_left_disk N hz).mpr hU⟩
  have hTime : Ioo (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr.1
  apply jacobiFIK_standardTime_zero_factorization_of_local_ratio ha hb hx n hModel
    (P.upperLens N) (P.lowerLens N) (R := F) (Rcut := Fcut) hFzero
  · filter_upwards [hTime,jacobiLeftLens_interval_sides hN hr.1] with w hw hL
    exact (hLeft w hw hL.1).mono (fun _ hz => hz.2.2)
  · filter_upwards [hTime] with w hw
    have hwB : (w:ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, Real.norm_of_nonneg hw.1.le] using hw.2
    exact (hF _ hwB).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [hTime,jacobiLeftLens_interval_sides hN hr.1] with w hw hL
    filter_upwards [hLeft w hw hL.1] with z hz
    rw [hFagree z hz.1 hz.2.1]
    simp [jacobiFiniteErrorMatrix,jacobiFiniteErrorParametrix,hz.1]

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
