import PainleveOrthogonalSymplectic.JacobiPhysicalCircleDensity
import PainleveOrthogonalSymplectic.RHModelRayAnalyticBranches
import PainleveOrthogonalSymplectic.RHModelFromCircle
import PainleveOrthogonalSymplectic.RHModelAtInfinityZero

/-! Analytic density germs at nonreal intersections of a matching
circle and the pulled-back model rays. The two sides retain their own
opening factors. -/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

open private nhdsWithin_rhSide_neBot from PainleveOrthogonalSymplectic.RHModelFromCircle

open private rotated_rhRay_im from PainleveOrthogonalSymplectic.RHOriginJump

/-- Near a model ray in the principal slit plane, strict argument comparisons
identify the full ordinary sides. The plus side is the smaller argument
because the ray is oriented towards zero. -/
theorem eventually_rhSide_iff_arg_inequality {j : Fin 3} {ξ : ℂ}
    (hξ : ξ ∈ rhRay j) (hslit : ξ ∈ Complex.slitPlane) (plus : Bool) :
    ∀ᶠ z in 𝓝 ξ, z ∈ rhSide j ξ plus ↔ z ∈ rhDomain ∧
      (if plus then z.arg < rhRayAngle j else rhRayAngle j < z.arg) := by
  have harg := rhRay_arg hξ
  have hlim := (Complex.continuousAt_arg hslit).tendsto
  rw [harg] at hlim
  filter_upwards [hlim.eventually (Ioo_mem_nhds
    (show rhRayAngle j - Real.pi < rhRayAngle j by linarith [Real.pi_pos])
    (show rhRayAngle j < rhRayAngle j + Real.pi by linarith [Real.pi_pos]))] with z hz
  have hrot : (star (rhRayDir j) * (z - ξ)).im = ‖z‖ * Real.sin (z.arg - rhRayAngle j) := by
    rw [mul_sub, Complex.sub_im, rotated_rhRay_im, rhRay_im_eq_zero hξ, sub_zero]
  change (z ∈ rhDomain ∧ 0 < (if plus then -1 else 1) *
    (star (rhRayDir j) * (z - ξ)).im) ↔ _
  rw [hrot]
  refine and_congr_right fun hD => ?_
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hD.1
  have hπ₁ : -Real.pi < z.arg - rhRayAngle j := by linarith [hz.1]
  have hπ₂ : z.arg - rhRayAngle j < Real.pi := by linarith [hz.2]
  cases plus
  · simp only [Bool.false_eq_true,ite_false,one_mul,mul_pos_iff_of_pos_left hn]
    constructor
    · intro h
      by_contra! hle
      rcases hle.lt_or_eq with hl | he
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hl) hπ₁).not_gt h
      · simp only [he,sub_self,Real.sin_zero,lt_irrefl] at h
    · exact fun h => Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) hπ₂
  · simp only [ite_true,neg_one_mul,← mul_neg,mul_pos_iff_of_pos_left hn,neg_pos]
    constructor
    · intro h
      by_contra! hle
      rcases hle.lt_or_eq with hl | he
      · exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) hπ₂).not_gt h
      · simp only [he,sub_self,Real.sin_zero,lt_irrefl] at h
    · exact fun h => Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h) hπ₁

private theorem ModelRH.ray_branch_det {a x : ℝ} {Ψ H : ℂ → RHMatrix} {C : RHMatrix}
    (hModel : ModelRH a x Ψ C) {j : Fin 3} {ξ : ℂ} (hξ : ξ ∈ rhRay j)
    (hH : AnalyticAt ℂ H ξ) {b : Bool} (hEq : H =ᶠ[𝓝[rhSide j ξ b] ξ] Ψ) :
    (H ξ).det = 1 := by
  let l := 𝓝[rhSide j ξ b] ξ
  have : NeBot l := nhdsWithin_rhSide_neBot hξ b
  have hDet : Tendsto (fun z => (H z).det) l (𝓝 ((H ξ).det)) :=
    (continuous_id.matrix_det.tendsto _).comp (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply tendsto_nhds_unique_of_eventuallyEq hDet tendsto_const_nhds
  filter_upwards [hEq,self_mem_nhdsWithin] with z h hz
  rw [h]
  exact hModel.det_eq_one hz.1

/-- At a nonreal left matching point on a model ray, each side gives an
analytic density germ. The opening flags of the two sides may differ. -/
theorem exists_jacobiLeftCircleDensity_germs_at_model_ray {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ {t x : ℝ} (ht : 0 ≤ t) (n : ℕ)
      (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      ∀ {p : ℂ} {j : Fin 3}, ‖p‖ = r → p.im ≠ 0 → jacobiLocalCoordinate (n+1) p ∈ rhRay j →
      ∀ u l side : Bool, ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H p ∧
        H =ᶠ[𝓝[(jacobiLocalCoordinate (n+1)) ⁻¹'
          rhSide j (jacobiLocalCoordinate (n+1) p) side] p]
          jacobiPhysicalCircleDensity ha hb ht n u l (jacobiLocalParametrix (n+1) a b Ψ) := by
  obtain ⟨δE,hδE,_,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  refine ⟨min δE δC,lt_min hδE hδC,?_⟩
  intro r hr t x ht n Ψ C hModel p j hp hpI hpRay u l side
  let N := n+1
  let c := jacobiLocalCoordinate N
  have hN : 0 < N := Nat.succ_pos n
  have hpE : p ∈ Metric.ball (0 : ℂ) δE := by
    simpa only [Metric.mem_ball,dist_zero_right,hp] using hr.2.trans_le (min_le_left _ _)
  have hc : AnalyticAt ℂ c p := by
    apply analyticAt_const.mul (f := fun _ : ℂ => (N:ℂ)^2)
    apply hC
    simpa only [dist_zero_right,hp] using hr.2.trans_le (min_le_right _ _)
  obtain ⟨U,hU,hcU,K,hK,hK₀,hK₁⟩ := hModel.exists_analytic_branches_at_ray hpRay
  let Θ := if side then (fun z => K z * rhJump a j) else K
  have hΘ : AnalyticAt ℂ Θ (c p) := by
    cases side
    · exact hK _ hcU
    · exact (hK _ hcU).mul analyticAt_const
  have hΘeq : Θ =ᶠ[𝓝[rhSide j (c p) side] (c p)] Ψ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hcU),self_mem_nhdsWithin]
      with z hz hz'
    cases side
    · exact hK₀ ⟨hz,hz'⟩
    · exact hK₁ ⟨hz,hz'⟩
  have hΘd : (Θ (jacobiLocalCoordinate N p)).det = 1 := hModel.ray_branch_det hpRay hΘ hΘeq
  let L := jacobiLocalParametrix N a b Θ
  have hLa : AnalyticAt ℂ L p :=
    (((hE N hN).1 p hpE).mul (hΘ.comp hc)).mul (analyticAt_jacobiLocalPhysicalGauge N a b hpI)
  have hp₀ : p ≠ 0 := fun h => hpI (by simp [h])
  have hp₁ : p ≠ 1 := fun h => hpI (by simp [h])
  have hLd : (L p).det = 1 := by
    simp only [L,jacobiLocalParametrix,Matrix.det_mul,(hE N hN).2.1 p hpE,hΘd,
      det_jacobiLocalPhysicalGauge N a b hp₀ hp₁,mul_one]
  let H := jacobiPhysicalCircleDensity ha hb ht n u l L
  have hP : p ∈ jacobiOuterDomain := Or.inl hpI
  refine ⟨H,analyticAt_jacobiPhysicalCircleDensity ha hb ht n u l hP (fun _ => hpI) hLa hLd,?_⟩
  have hPull : Tendsto c (𝓝[c ⁻¹' rhSide j (c p) side] p) (𝓝[rhSide j (c p) side] (c p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  filter_upwards [hPull.eventually hΘeq] with z hz
  unfold H jacobiPhysicalCircleDensity jacobiPhysicalCircleMinus L jacobiLocalParametrix
  rw [show Θ (jacobiLocalCoordinate N z) = Ψ (jacobiLocalCoordinate N z) from hz]

/-- The right matching density uses the exact shifted zero-time Bessel
model. Its two branches at a nonreal ray intersection have analytic germs
with their respective opening flags. -/
theorem exists_jacobiRightCircleDensity_germs_at_model_ray {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
      {p : ℂ} {j : Fin 3}, ‖p-1‖ = r → p.im ≠ 0 → jacobiRightCoordinate (n+1) p ∈ rhRay j →
      ∀ u l side : Bool, ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H p ∧
        H =ᶠ[𝓝[(jacobiRightCoordinate (n+1)) ⁻¹'
          rhSide j (jacobiRightCoordinate (n+1) p) side] p]
          jacobiPhysicalCircleDensity ha hb ht n u l (jacobiRightLocalParametrix a b (n+1)) := by
  obtain ⟨δ,hδ,hE⟩ := exists_uniform_ball_jacobiRightPrefactor a b
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhaseRight.eventually_analyticAt
  refine ⟨min δ δC,lt_min hδ hδC,?_⟩
  intro r hr t ht n p j hp hpI hpRay u l side
  let N := n+1
  let c := jacobiRightCoordinate N
  have hN : 0 < N := Nat.succ_pos n
  have hpE : p ∈ Metric.ball (1 : ℂ) δ := by
    simpa only [Metric.mem_ball,dist_eq_norm,hp] using hr.2.trans_le (min_le_left _ _)
  have hc : AnalyticAt ℂ c p := by
    apply analyticAt_const.mul (f := fun _ : ℂ => (N:ℂ)^2)
    apply hC
    simpa only [dist_eq_norm,hp] using hr.2.trans_le (min_le_right _ _)
  have hModel := besselZeroModel_modelRH hb
  obtain ⟨U,hU,hcU,K,hK,hK₀,hK₁⟩ := hModel.exists_analytic_branches_at_ray hpRay
  let Θ := if side then (fun z => K z * rhJump b j) else K
  have hΘ : AnalyticAt ℂ Θ (c p) := by
    cases side
    · exact hK _ hcU
    · exact (hK _ hcU).mul analyticAt_const
  have hΘeq : Θ =ᶠ[𝓝[rhSide j (c p) side] (c p)] besselZeroModel b := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hcU),self_mem_nhdsWithin]
      with z hz hz'
    cases side
    · exact hK₀ ⟨hz,hz'⟩
    · exact hK₁ ⟨hz,hz'⟩
  have hΘd : (Θ (jacobiRightCoordinate N p)).det = 1 := hModel.ray_branch_det hpRay hΘ hΘeq
  let S := rhLower (-jacobiRightBesselShear b)
  let W := jacobiRightSzegoRoot a b
  let Φ := fun z => jacobiPhi z ^ N
  let L := fun z => jacobiRightAnalyticPrefactor a b N z * (S * Θ (c z)) *
    rhDiagonal (W z)⁻¹ (W z) * rhDiagonal (Φ z)⁻¹ (Φ z)
  have hp₀ : p ≠ 0 := fun h => hpI (by simp [h])
  have hp₁ : p ≠ 1 := fun h => hpI (by simp [h])
  have hW := analyticAt_jacobiRightSzegoRoot a b (z := p) (mem_slitPlane_iff.mpr (Or.inr hpI))
    (mem_slitPlane_iff.mpr (Or.inr (by simpa using hpI)))
  have hW₀ := jacobiRightSzegoRoot_ne_zero a b hp₀ hp₁
  have hΦ := (analyticAt_jacobiPhi (Or.inl hpI)).pow N
  have hΦ₀ := pow_ne_zero N (jacobiPhi_ne_zero p)
  have hLa : AnalyticAt ℂ L p :=
    ((((hE N hN).1 p hpE).mul (analyticAt_const.mul (hΘ.comp hc))).mul
      (analyticAt_rhDiagonal_comp (hW.inv hW₀) hW)).mul (analyticAt_rhDiagonal_comp (hΦ.inv hΦ₀) hΦ)
  have hLd : (L p).det = 1 := by
    simp [L,S,c,W,Φ,Matrix.det_mul,(hE N hN).2.1 p hpE,hΘd,
      det_rhLower,det_rhDiagonal,hW₀,hΦ₀]
  let H := jacobiPhysicalCircleDensity ha hb ht n u l L
  have hP : p ∈ jacobiOuterDomain := Or.inl hpI
  refine ⟨H,analyticAt_jacobiPhysicalCircleDensity ha hb ht n u l hP (fun _ => hpI) hLa hLd,?_⟩
  have hPull : Tendsto c (𝓝[c ⁻¹' rhSide j (c p) side] p) (𝓝[rhSide j (c p) side] (c p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  filter_upwards [hPull.eventually hΘeq,self_mem_nhdsWithin] with z hz hs
  have hDom : c z ∈ rhDomain := hs.1
  have he : Θ (c z) = besselThetaModel b (c z) := hz.trans (ite_eq_left hDom)
  unfold H jacobiPhysicalCircleDensity jacobiPhysicalCircleMinus L jacobiRightLocalParametrix
  rw [he]
  rfl

end PainleveOrthogonalSymplectic
