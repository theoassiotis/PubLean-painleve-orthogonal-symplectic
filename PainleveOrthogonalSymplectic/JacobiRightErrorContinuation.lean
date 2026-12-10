import PainleveOrthogonalSymplectic.JacobiRightFixedIntervalTrace
import PainleveOrthogonalSymplectic.JacobiFiniteLensGeometry
import Batteries.Tactic.OpenPrivate

/-! Holomorphic continuation of the actual finite Jacobi error in the right
matching disk. The scaled conformal inverse carries the three physical jump
arcs to straight model rays. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

open private exists_uniform_jacobiLocalCoordinate_im_sign analyticAt_rhLower_comp
  analyticAt_matrix_inv_of_eventually_det_one
  from PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry
open private analyticAt_jacobiLensWeight from PainleveOrthogonalSymplectic.JacobiLensOpening
open private jacobiRightSide_neBot_of_regular
  from PainleveOrthogonalSymplectic.JacobiRightFixedIntervalTrace

/-- The scaled analytic inverse used for the reflected right conformal chart. -/
def jacobiRightCoordinateInverse (N : ℕ) (ξ : ℂ) : ℂ :=
  1 - jacobiLocalCoordinateInverse N ξ

@[simp] theorem jacobiRightCoordinateInverse_zero (N : ℕ) :
    jacobiRightCoordinateInverse N 0 = 1 := by
  simp [jacobiRightCoordinateInverse, jacobiLocalCoordinateInverse]

theorem analyticAt_jacobiRightCoordinateInverse (N : ℕ) (ξ : ℂ) :
    AnalyticAt ℂ (jacobiRightCoordinateInverse N) ξ :=
  analyticAt_const.sub (analyticAt_jacobiLocalCoordinateInverse N ξ)

private theorem jacobiRightCoordinate_eq_left (N : ℕ) (z : ℂ) :
    jacobiRightCoordinate N z = jacobiLocalCoordinate N (1-z) := rfl

private theorem reflect_mem_zero_ball {z : ℂ} {R : ℝ} (hz : z ∈ Metric.ball (1 : ℂ) R) :
    (1-z) ∈ Metric.ball (0 : ℂ) R := by
  simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, norm_sub_rev] using hz

/-- The right inverse identities hold on one source disk and one scaled
model disk simultaneously for all positive ranks. -/
theorem exists_uniform_jacobiRightCoordinate_inverse :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      (∀ (N : ℕ), 0 < N → ∀ z : ℂ, ‖z-1‖ < δ →
        jacobiRightCoordinateInverse N (jacobiRightCoordinate N z) = z) ∧
      (∀ (N : ℕ), 0 < N → ∀ ξ : ℂ, ‖ξ‖ < ε*(N : ℝ)^2 →
        ‖jacobiRightCoordinateInverse N ξ-1‖ < δ ∧
        jacobiRightCoordinate N (jacobiRightCoordinateInverse N ξ) = ξ) := by
  obtain ⟨δ, ε, hδ, hε, hL, hR⟩ := exists_uniform_jacobiLocalCoordinate_inverse
  refine ⟨δ, ε, hδ, hε, fun N hN z hz => ?_, fun N hN ξ hξ => ?_⟩
  · rw [jacobiRightCoordinateInverse, jacobiRightCoordinate_eq_left,
      hL N hN (1-z) (by rwa [norm_sub_rev]), sub_sub_cancel]
  · obtain ⟨hNrm, hEq⟩ := hR N hN ξ hξ
    refine ⟨?_, ?_⟩
    · simpa only [jacobiRightCoordinateInverse, sub_right_comm, sub_self, zero_sub, norm_neg] using hNrm
    · rw [jacobiRightCoordinate_eq_left, jacobiRightCoordinateInverse, sub_sub_cancel, hEq]

private theorem exists_uniform_jacobiRightCoordinate_im_sign :
    ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball (1 : ℂ) δ, ∀ {N : ℕ}, 0 < N →
      (0 < (jacobiRightCoordinate N z).im ↔ 0 < z.im) ∧
      ((jacobiRightCoordinate N z).im < 0 ↔ z.im < 0) := by
  obtain ⟨δ, hδ, hL⟩ := exists_uniform_jacobiLocalCoordinate_im_sign
  refine ⟨δ, hδ, ?_⟩
  intro z hz N hN
  obtain ⟨hl,hu⟩ := hL (1-z) (reflect_mem_zero_ball hz) hN
  rw [jacobiRightCoordinate_eq_left]
  simpa only [Complex.sub_im, Complex.one_im, zero_sub, neg_lt_zero, neg_pos] using And.intro hu hl

private theorem exists_ball_jacobiRightCoordinate_offPhysicalCut :
    ∃ δ > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ z ∈ Metric.ball (1 : ℂ) δ,
      jacobiRightCoordinate N z ∈ rhDomain → z.im ≠ 0 ∨ 1 < z.re := by
  obtain ⟨δ, hδ, hL⟩ := exists_ball_jacobiLocalCoordinate_offPhysicalCut
  refine ⟨δ, hδ, ?_⟩
  intro N hN z hz hξ
  have hs := (hL hN (1-z) (reflect_mem_zero_ball hz) hξ).1
  have hs' : z-1 ∈ Complex.slitPlane := by simpa only [neg_sub] using hs
  rcases hs' with hp | hi
  · exact Or.inr (by simpa only [Complex.sub_re, Complex.one_re, sub_pos] using hp)
  · exact Or.inl (by simpa only [Complex.sub_im, Complex.one_im, sub_zero] using hi)

private theorem jacobiRightFiniteErrorParametrix_eq {a b R : ℝ} {N : ℕ} {Ψ : ℂ → RHMatrix}
    (hR : R < 1/2) {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) R) :
    jacobiFiniteErrorParametrix a b R N Ψ z = jacobiRightLocalParametrix a b N z := by
  have hRight : ‖z-1‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hLeft : z ∉ Metric.ball (0 : ℂ) R := by
    intro hw
    have hZ : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    have hNorm := norm_sub_norm_le (1:ℂ) z
    rw [norm_one, norm_sub_rev] at hNorm
    linarith
  simp only [jacobiFiniteErrorParametrix, hLeft, hz, ↓reduceIte]

private theorem eventually_jacobiRightModelSector_mem_iff_offRay {N : ℕ} {z : ℂ}
    (hC : ContinuousAt (jacobiRightCoordinate N) z)
    (hξ : jacobiRightCoordinate N z ∈ rhDomain)
    (hSign : (0 < (jacobiRightCoordinate N z).im ↔ 0 < z.im) ∧
      ((jacobiRightCoordinate N z).im < 0 ↔ z.im < 0)) :
    ∀ᶠ w in 𝓝 z,
      (w ∈ jacobiRightUpperModelSector N ↔ z ∈ jacobiRightUpperModelSector N) ∧
      (w ∈ jacobiRightLowerModelSector N ↔ z ∈ jacobiRightLowerModelSector N) := by
  by_cases hz : z.im = 0
  · let ξ := jacobiRightCoordinate N z
    have hi : ξ.im = 0 := by
      apply le_antisymm
      · exact le_of_not_gt (fun h => by simpa [hz] using hSign.1.mp h)
      · exact le_of_not_gt (fun h => by simpa [hz] using hSign.2.mp h)
    have hSlit : ξ ∈ Complex.slitPlane := slit_of_mem_rhDomain hξ
    have hr : 0 < ξ.re := hSlit.resolve_right (fun h => h hi)
    have hEq : (ξ.re : ℂ) = ξ := Complex.ext rfl (by simpa using hi.symm)
    have harg : ξ.arg = 0 := by rw [← hEq, Complex.arg_ofReal_of_nonneg hr.le]
    have hArg := (Complex.continuousAt_arg hSlit).tendsto.comp hC.tendsto
    change Tendsto (fun w => (jacobiRightCoordinate N w).arg) (𝓝 z) (𝓝 ξ.arg) at hArg
    rw [harg] at hArg
    have hπ := Real.pi_pos
    filter_upwards [hArg.eventually (Ioo_mem_nhds (by linarith : -2*Real.pi/3 < 0)
      (by linarith : 0 < 2*Real.pi/3))] with w hw
    have hUp : w ∉ jacobiRightUpperModelSector N := fun h => (not_lt_of_ge hw.2.le) h.2
    have hLow : w ∉ jacobiRightLowerModelSector N := fun h => (not_lt_of_ge hw.1.le) h.2
    exact ⟨iff_of_false hUp (fun h => (ne_of_gt h.1) hz),
      iff_of_false hLow (fun h => (ne_of_lt h.1) hz)⟩
  · exact eventually_jacobiRightModelSector_mem_iff hz hC hξ

/-- Off the actual right jumps the literal finite error is holomorphic on one
fixed disk for every positive rank and every nonnegative deformation time. -/
theorem exists_uniform_jacobiRightFiniteError_analyticAt_offContour {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ n : ℕ, ∀ {t : ℝ} (ht : 0 ≤ t)
      (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ),
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ upper ↔ z ∈ jacobiRightUpperModelSector (n+1)) →
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ lower ↔ z ∈ jacobiRightLowerModelSector (n+1)) →
      ∀ z ∈ Metric.ball (1 : ℂ) R, jacobiRightCoordinate (n+1) z ∈ rhDomain →
        AnalyticAt ℂ (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower) z := by
  obtain ⟨δcut, hδcut, hCut⟩ := exists_ball_jacobiRightCoordinate_offPhysicalCut
  obtain ⟨δsign, hδsign, hSign⟩ := exists_uniform_jacobiRightCoordinate_im_sign
  obtain ⟨δdata, hδdata, hData⟩ := Metric.eventually_nhds_iff.mp
    (eventually_analyticAt_jacobiRightLocal a hb |>.and ((eventually_det_jacobiRightLocal a hb).and
      analyticAt_jacobiConformalPhaseRight.eventually_analyticAt))
  let η := min (1/2) (min δcut (min δsign δdata))
  refine ⟨η, lt_min (by norm_num) (lt_min hδcut (lt_min hδsign hδdata)), ?_⟩
  intro R hR n t ht Ψ upper lower hu hl z hz hξ
  obtain ⟨hHalf, hRcut, hRsign, hRdata⟩ : R < 1/2 ∧ R < δcut ∧ R < δsign ∧ R < δdata := by
    simpa only [η,lt_min_iff] using hR.2
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  let P := jacobiRightLocalParametrix a b N
  let T := jacobiLensT ha hb ht n
  let d := jacobiLensDecay N a b
  have hBall : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (1 : ℂ) R := Metric.isOpen_ball.mem_nhds hz
  have hPhys := hCut hN z (Metric.ball_subset_ball hRcut.le hz) hξ
  have hOut : z ∈ jacobiOuterDomain := hPhys.elim Or.inl (fun h => Or.inr (Or.inr h))
  obtain ⟨hPa, _, hPhase⟩ := hData (y := z) (Metric.ball_subset_ball hRdata.le hz)
  have hP : AnalyticAt ℂ P z := hPa N hN hPhys hξ
  have hCoord : AnalyticAt ℂ (jacobiRightCoordinate N) z := analyticAt_const.mul hPhase
  have hDom := hCoord.continuousAt.tendsto.eventually (isOpen_rhDomain.mem_nhds hξ)
  have hPd : ∀ᶠ w in 𝓝 z, (P w).det = 1 := by
    filter_upwards [hBall,hDom] with w hw hξw
    have h := hCut hN w (Metric.ball_subset_ball hRcut.le hw) hξw
    exact (hData (Metric.ball_subset_ball hRdata.le hw)).2.1 N hN
      (h.elim Or.inl (fun h => Or.inr (Or.inr h))) hξw.1
  have hT : AnalyticAt ℂ T z := analyticOnNhd_jacobiLensT ha hb ht n z hOut
  have hconst := eventually_jacobiRightModelSector_mem_iff_offRay hCoord.continuousAt hξ
    (hSign z (Metric.ball_subset_ball hRsign.le hz) hN)
  have hLens : ∀ᶠ w in 𝓝 z, (w ∈ upper ↔ z ∈ upper) ∧ (w ∈ lower ↔ z ∈ lower) := by
    filter_upwards [hBall,hconst] with w hw hc
    simpa only [hu w hw,hu z hz,hl w hw,hl z hz] using hc
  have hd (hi : z.im ≠ 0) : AnalyticAt ℂ d z :=
    ((((analyticOnNhd_jacobiLensPhase z hOut).pow _).inv
      (pow_ne_zero _ (jacobiLensPhase_ne_zero hOut))).div
      (analyticAt_jacobiLensWeight a b (Or.inr hi)
        (Or.inr (by simpa using neg_ne_zero.mpr hi))) (jacobiLensWeight_ne_zero a b hOut))
  have hS : AnalyticAt ℂ (jacobiLensS ha hb ht n upper lower) z := by
    by_cases hU : z ∈ upper
    · have hi := ((hu z hz).mp hU).1
      apply (hT.mul (analyticAt_rhLower_comp (hd hi.ne').neg)).congr
      filter_upwards [hLens] with w hw
      simp [jacobiLensS,hw.1.mpr hU,T,d,N]
    · by_cases hL : z ∈ lower
      · have hi := ((hl z hz).mp hL).1
        apply (hT.mul (analyticAt_rhLower_comp (hd hi.ne))).congr
        filter_upwards [hLens] with w hw
        simp [jacobiLensS,mt hw.1.mp hU,hw.2.mpr hL,T,d,N]
      · apply hT.congr
        filter_upwards [hLens] with w hw
        simp [jacobiLensS,mt hw.1.mp hU,mt hw.2.mp hL,T]
  apply (hS.mul (analyticAt_matrix_inv_of_eventually_det_one hP hPd)).congr
  filter_upwards [hBall] with w hw
  simp only [jacobiFiniteErrorMatrix,jacobiRightFiniteErrorParametrix_eq hHalf hw,P,N,Pi.mul_apply]

/-- Match the two full side limits on each straight model ray and use local
Morera gluing on the open chart with the vertex omitted. -/
private theorem exists_analyticOnNhd_of_rhRay_traces {V : Set ℂ} (hV : IsOpen V)
    (hZero : (0 : ℂ) ∉ V) {q : ℂ → RHMatrix} (hq : AnalyticOnNhd ℂ q (V ∩ rhDomain))
    (hTraces : ∀ (j : Fin 3) ξ, ξ ∈ V → ξ ∈ rhRay j → ∃ A : RHMatrix,
      Tendsto q (𝓝[rhSide j ξ false] ξ) (𝓝 A) ∧
      Tendsto q (𝓝[rhSide j ξ true] ξ) (𝓝 A)) :
    ∃ B : ℂ → RHMatrix, AnalyticOnNhd ℂ B V ∧ ∀ ξ ∈ V ∩ rhDomain, B ξ = q ξ := by
  let W := V ∩ rhDomain
  have hW : IsOpen W := hV.inter isOpen_rhDomain
  have hFilter (ξ : ℂ) (hξ : ξ ∈ V) : 𝓝[W] ξ = 𝓝[rhDomain] ξ :=
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hV.mem_nhds hξ))
  have hClosure : V ⊆ closure W := by
    intro ξ hξ
    rw [mem_closure_iff_nhdsWithin_neBot, hFilter ξ hξ]
    exact mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain ξ)
  have hRay (ξ : ℂ) (hξ : ξ ∈ V) (hD : ξ ∉ rhDomain) : ∃ j, ξ ∈ rhRay j := by
    by_contra! h
    exact hD ⟨fun hξ₀ => hZero (hξ₀ ▸ hξ),h⟩
  have hLim (ξ : ℂ) (hξ : ξ ∈ V) : ∃ A, Tendsto q (𝓝[W] ξ) (𝓝 A) := by
    by_cases hD : ξ ∈ rhDomain
    · exact ⟨q ξ, (hq ξ ⟨hξ,hD⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    · obtain ⟨j,hj⟩ := hRay ξ hξ hD
      obtain ⟨A,hMinus,hPlus⟩ := hTraces j ξ hξ hj
      refine ⟨A, ?_⟩
      rw [hFilter ξ hξ, rhDomain_side_union_nhds hj, nhdsWithin_union]
      exact tendsto_sup.mpr ⟨hMinus,hPlus⟩
  let B := extendFrom W q
  have hBc : ContinuousOn B V := continuousOn_extendFrom hClosure hLim
  have hEq (ξ : ℂ) (hξ : ξ ∈ W) : B ξ = q ξ :=
    extendFrom_eq (hClosure hξ.1) ((hq ξ hξ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hBOff (ξ : ℂ) (hξ : ξ ∈ W) : DifferentiableAt ℂ B ξ := by
    apply (hq ξ hξ).differentiableAt.congr_of_eventuallyEq
    have he : ∀ᶠ w in 𝓝 ξ, w ∈ W := hW.mem_nhds hξ
    filter_upwards [he] with w hw using hEq w hw
  refine ⟨B, DifferentiableOn.analyticOnNhd ?_ hV, hEq⟩
  intro ξ hξ
  by_cases hD : ξ ∈ rhDomain
  · exact (hBOff ξ ⟨hξ,hD⟩).differentiableWithinAt
  · obtain ⟨j,hj⟩ := hRay ξ hξ hD
    obtain ⟨U,hU,hξU,hLine⟩ := rhRay_local_line hj
    have hglue := differentiableOn_of_continuousOn_off_affine_line (hU.inter hV)
      (hBc.mono inter_subset_right) ξ (rhRayDir j) (Complex.exp_ne_zero _)
      (fun w hw hwi => hBOff w ⟨hw.2,hLine w hw.1 hwi⟩)
    exact (hglue.differentiableAt ((hU.inter hV).mem_nhds ⟨hξU,hξ⟩)).differentiableWithinAt

private theorem jacobiRightCoordinateInverse_middle_real {N : ℕ} (hN : 0 < N)
    {ξ : ℂ} (hRay : ξ ∈ rhRay 1) {R : ℝ}
    (hz : jacobiRightCoordinateInverse N ξ ∈ Metric.ball (1 : ℂ) R)
    (hInv : jacobiRightCoordinate N (jacobiRightCoordinateInverse N ξ) = ξ) :
    ∃ w ∈ Ioo (1-R) 1, jacobiRightCoordinateInverse N ξ = (w : ℂ) := by
  obtain ⟨r,hr,he⟩ := hRay
  have he' : ξ = -(r : ℂ) := by simpa only [rhRayDir_middle,mul_neg_one] using he
  have hN2 : 0 < (N : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) _
  let y := (1 - Real.cos (Real.sqrt (r/(N:ℝ)^2))) / 2
  have hzy : jacobiRightCoordinateInverse N ξ = 1 - (y : ℂ) := by
    unfold jacobiRightCoordinateInverse jacobiLocalCoordinateInverse
    rw [he',← Complex.ofReal_natCast,← Complex.ofReal_pow,neg_div,← Complex.ofReal_div,
      jacobiPhaseInverse_negative (div_nonneg hr.le hN2.le)]
  have hy₀ : 0 < y := by
    have hnn : 0 ≤ y := div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)
    refine lt_of_le_of_ne hnn (fun h => ?_)
    have hz₁ : jacobiRightCoordinateInverse N ξ = 1 := by
      rw [hzy,← h,Complex.ofReal_zero,sub_zero]
    have hξ₀ := hInv
    rw [hz₁,jacobiRightCoordinate_one,he'] at hξ₀
    exact hr.ne' (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hξ₀.symm))
  have hyR : y < R := by
    simpa only [Metric.mem_ball,dist_eq_norm,hzy,sub_right_comm,sub_self,zero_sub,norm_neg,
      Complex.norm_real,Real.norm_of_nonneg hy₀.le] using hz
  refine ⟨1-y,⟨by linarith,by linarith⟩,?_⟩
  simpa only [Complex.ofReal_sub,Complex.ofReal_one] using hzy

private theorem jacobiRightCoordinate_lateral_case {N : ℕ} {z : ℂ} {j : Fin 3}
    (hj : j = 0 ∨ j = 2) (hRay : jacobiRightCoordinate N z ∈ rhRay j)
    (hSign : (0 < (jacobiRightCoordinate N z).im ↔ 0 < z.im) ∧
      ((jacobiRightCoordinate N z).im < 0 ↔ z.im < 0)) :
    (j = 0 ∧ 0 < z.im) ∨ (j = 2 ∧ z.im < 0) := by
  obtain ⟨u,hu,he⟩ := hRay
  rcases hj with rfl | rfl
  · refine Or.inl ⟨rfl,hSign.1.mp ?_⟩
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_pos hu jacobi_model_lens_ray_quadrants.2.1
  · refine Or.inr ⟨rfl,hSign.2.mp ?_⟩
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg hu jacobi_model_lens_ray_quadrants.2.2.2

private theorem lateral_indices {j : Fin 3} (hj : j ≠ 1) : j = 0 ∨ j = 2 := by
  fin_cases j
  · exact Or.inl rfl
  · exact (hj rfl).elim
  · exact Or.inr rfl

/-- The literal finite Jacobi error extends analytically across the three
actual contours of a fixed punctured right disk. Near the endpoint the
extension agrees with the literal ratio at every nonreal point, including
the assigned values on the lateral lips. -/
theorem exists_uniform_jacobiRightFiniteError_punctured_analytic_extension {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ n : ℕ, ∀ {t : ℝ} (ht : 0 ≤ t)
      (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ),
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ upper ↔ z ∈ jacobiRightUpperModelSector (n+1)) →
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ lower ↔ z ∈ jacobiRightLowerModelSector (n+1)) →
      ∃ F : ℂ → RHMatrix, AnalyticOnNhd ℂ F (Metric.ball (1 : ℂ) R \ {1}) ∧
        (∀ z ∈ Metric.ball (1 : ℂ) R, jacobiRightCoordinate (n+1) z ∈ rhDomain →
          F z = jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower z) ∧
        ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 → F z = jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower z := by
  obtain ⟨ηa,hηa,hA⟩ := exists_uniform_jacobiRightFiniteError_analyticAt_offContour ha hb
  obtain ⟨ηi,hηi,hITr⟩ := exists_uniform_jacobiRightFiniteError_interval_common_trace ha hb
  obtain ⟨ηl,hηl,hLTr⟩ := exists_uniform_jacobiRightFiniteError_lateral_common_trace ha hb
  obtain ⟨ηs,hηs,hSign⟩ := exists_uniform_jacobiRightCoordinate_im_sign
  obtain ⟨ηb,hηb,hB⟩ := exists_ball_jacobiLocalCoordinate_norm_bounds
  obtain ⟨ηv,ε,hηv,hε,hLeft,hRight⟩ := exists_uniform_jacobiRightCoordinate_inverse
  have hPhase := analyticAt_jacobiConformalPhaseRight
  have hDer : deriv jacobiConformalPhaseRight 1 ≠ 0 := by
    rw [hasDerivAt_jacobiConformalPhaseRight_one.deriv]
    norm_num
  obtain ⟨ηc,hηc,hCA⟩ := Metric.eventually_nhds_iff.mp
    (hPhase.eventually_analyticAt.and (hPhase.deriv.continuousAt.eventually_ne hDer))
  let η := min (1/2) (min ηa (min ηi (min ηl (min ηs (min ηb (min ηv (min ηc (ε/6))))))))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η,hη,?_⟩
  intro R hR n t ht Ψ upper lower hu hl
  obtain ⟨hHalf,haR,hi,hlR,hs,hbR,hv,hc,hεR⟩ : R < 1/2 ∧ R < ηa ∧ R < ηi ∧ R < ηl ∧
      R < ηs ∧ R < ηb ∧ R < ηv ∧ R < ηc ∧ R < ε/6 := by
    simpa only [η,lt_min_iff] using hR.2
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  have hNs : 0 < (N : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) _
  let c := jacobiRightCoordinate N
  let v := jacobiRightCoordinateInverse N
  let Q := jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower
  let V : Set ℂ := (Metric.ball (0 : ℂ) (ε*(N:ℝ)^2) ∩ v ⁻¹' Metric.ball (1 : ℂ) R) \ {0}
  let q := Q ∘ v
  have hVa (ξ : ℂ) : AnalyticAt ℂ v ξ := analyticAt_jacobiRightCoordinateInverse N ξ
  have hVo : IsOpen V := (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage
    (continuous_iff_continuousAt.mpr (fun ξ => (hVa ξ).continuousAt)))).sdiff isClosed_singleton
  have hca (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) R) : AnalyticAt ℂ c z :=
    analyticAt_const.mul (hCA (Metric.ball_subset_ball hc.le hz)).1
  have hcd (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) R) : deriv c z ≠ 0 := by
    have h := hCA (y := z) (Metric.ball_subset_ball hc.le hz)
    have hd : HasDerivAt c ((N : ℂ)^2 * deriv jacobiConformalPhaseRight z) z :=
      h.1.differentiableAt.hasDerivAt.const_mul _
    rw [hd.deriv]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')) h.2
  have hli (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) R) : v (c z) = z :=
    hLeft N hN z ((by simpa only [Metric.mem_ball,dist_eq_norm] using hz : ‖z-1‖ < R).trans hv)
  have hri (ξ : ℂ) (hξ : ξ ∈ V) : c (v ξ) = ξ :=
    (hRight N hN ξ (by simpa only [Metric.mem_ball,dist_zero_right] using hξ.1.1)).2
  have hcv (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) R \ {1}) : c z ∈ V := by
    have hn : ‖1-z‖ < R := by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz.1
    have hnb := (hB N (1-z) (hn.trans hbR)).2
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [Metric.mem_ball,dist_zero_right,show c z = jacobiLocalCoordinate N (1-z) from rfl]
      apply hnb.trans_lt
      calc
        6 * (N : ℝ)^2 * ‖1-z‖ = (6 * ‖1-z‖) * (N : ℝ)^2 := by ring
        _ < ε * (N : ℝ)^2 := mul_lt_mul_of_pos_right (by linarith) hNs
    · simpa only [mem_preimage,hli z hz.1] using hz.1
    · intro h0
      have he : c z = 0 := mem_singleton_iff.mp h0
      have h := hli z hz.1
      rw [he,show v 0 = 1 from jacobiRightCoordinateInverse_zero N] at h
      exact hz.2 (mem_singleton_iff.mpr h.symm)
  have hsign (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) R) :=
    hSign z (Metric.ball_subset_ball hs.le hz) hN
  have hqa (ξ : ℂ) (hξ : ξ ∈ V ∩ rhDomain) : AnalyticAt ℂ q ξ := by
    have hD : c (v ξ) ∈ rhDomain := by rw [hri ξ hξ.1]; exact hξ.2
    exact (hA R ⟨hR.1,haR⟩ n ht Ψ upper lower hu hl (v ξ) hξ.1.1.2 hD).comp (hVa ξ)
  have hTraces (j : Fin 3) (ξ : ℂ) (hξ : ξ ∈ V) (hRay : ξ ∈ rhRay j) :
      ∃ A : RHMatrix, Tendsto q (𝓝[rhSide j ξ false] ξ) (𝓝 A) ∧
        Tendsto q (𝓝[rhSide j ξ true] ξ) (𝓝 A) := by
    let z := v ξ
    have hz : z ∈ Metric.ball (1 : ℂ) R := hξ.1.2
    have hcz : c z = ξ := hri ξ hξ
    have hvC := (hVa ξ).continuousAt.tendsto
    have hVev (s : Bool) : ∀ᶠ w in 𝓝[rhSide j ξ s] ξ, w ∈ V :=
      (show ∀ᶠ w in 𝓝 ξ, w ∈ V from hVo.mem_nhds hξ).filter_mono nhdsWithin_le_nhds
    have hMap (s : Bool) : Tendsto v (𝓝[rhSide j ξ s] ξ) (𝓝[jacobiRightSide N j z s] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hvC.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [hVev s,self_mem_nhdsWithin] with w hVw hw
      change c (v w) ∈ rhSide j (c z) s
      simpa only [hri w hVw,hcz] using hw
    have hRay' : c z ∈ rhRay j := by rw [hcz]; exact hRay
    by_cases hj : j = 1
    · subst j
      obtain ⟨w,hw,hzw⟩ := jacobiRightCoordinateInverse_middle_real hN hRay hz hcz
      obtain ⟨A,hp,hm⟩ := hITr R ⟨hR.1,hi⟩ n ht Ψ upper lower hu hl w hw
      rw [← hzw] at hp hm
      obtain ⟨u,_,he⟩ := hRay
      have he' : ξ = -(u : ℂ) := by simpa only [rhRayDir_middle,mul_neg_one] using he
      refine ⟨A,hm.comp (tendsto_nhdsWithin_iff.mpr ⟨hvC.mono_left nhdsWithin_le_nhds,?_⟩),
        hp.comp (tendsto_nhdsWithin_iff.mpr ⟨hvC.mono_left nhdsWithin_le_nhds,?_⟩)⟩
      · filter_upwards [hVev false,self_mem_nhdsWithin] with w hVw hw
        apply (hsign (v w) hVw.1.2).2.mp
        change (c (v w)).im < 0
        rw [hri w hVw]
        have hside : w ∈ rhSide 1 ξ false := hw
        simpa [rhSide,rhRayDir_middle,he'] using hside.2
      · filter_upwards [hVev true,self_mem_nhdsWithin] with w hVw hw
        apply (hsign (v w) hVw.1.2).1.mp
        change 0 < (c (v w)).im
        rw [hri w hVw]
        have hside : w ∈ rhSide 1 ξ true := hw
        simpa [rhSide,rhRayDir_middle,he'] using hside.2
    · have hCase := jacobiRightCoordinate_lateral_case (lateral_indices hj) hRay' (hsign z hz)
      obtain ⟨A,hp,hm⟩ := hLTr R ⟨hR.1,hlR⟩ n ht Ψ upper lower hu hl j z hz hRay' hCase
      exact ⟨A,hm.comp (hMap false),hp.comp (hMap true)⟩
  have hZero : (0 : ℂ) ∉ V := fun h => h.2 rfl
  obtain ⟨B,hBa,hBq⟩ := exists_analyticOnNhd_of_rhRay_traces hVo hZero hqa hTraces
  let F := B ∘ c
  have hFa : AnalyticOnNhd ℂ F (Metric.ball (1 : ℂ) R \ {1}) := fun z hz =>
    (hBa (c z) (hcv z hz)).comp (hca z hz.1)
  have hFQ (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) R) (hD : c z ∈ rhDomain) : F z = Q z := by
    have hzn : z ∉ ({1} : Set ℂ) := by
      intro h
      have he : z = 1 := mem_singleton_iff.mp h
      exact hD.1 (he ▸ jacobiRightCoordinate_one N)
    simpa only [F,Function.comp_apply,q,hli z hz] using hBq (c z) ⟨hcv z ⟨hz,hzn⟩,hD⟩
  refine ⟨F,hFa,hFQ,?_⟩
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hR.1,
    eventually_jacobiRightFiniteError_lateral_trace_eq_value ha hb ht hR.1 hHalf n Ψ upper lower hu hl]
    with z hz hRaw hIm
  by_cases hD : c z ∈ rhDomain
  · exact hFQ z hz hD
  have hz₁ : z ≠ 1 := fun h => hIm (by simp [h])
  have hcz₀ : c z ≠ 0 := by
    intro h
    exact hz₁ ((hli z hz).symm.trans (h ▸ jacobiRightCoordinateInverse_zero N))
  obtain ⟨j,hj⟩ : ∃ j, c z ∈ rhRay j := by by_contra! h; exact hD ⟨hcz₀,h⟩
  have hj₁ : j ≠ 1 := by
    intro he; subst j
    obtain ⟨w,_,hw⟩ := jacobiRightCoordinateInverse_middle_real hN hj
      (R := R) (by change v (c z) ∈ Metric.ball (1 : ℂ) R; rwa [hli z hz])
      (by change c (v (c z)) = c z; rw [hli z hz])
    have hzw : z = (w : ℂ) := (hli z hz).symm.trans hw
    exact hIm (by simp [hzw])
  have hCase := jacobiRightCoordinate_lateral_case (lateral_indices hj₁) hj (hsign z hz)
  let l := 𝓝[jacobiRightSide N j z (decide (j = 0))] z
  have : l.NeBot := jacobiRightSide_neBot_of_regular (hca z hz) (hcd z hz) hj _
  have hT : Tendsto F l (𝓝 (F z)) :=
    (hFa z ⟨hz,hz₁⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hQ : Tendsto Q l (𝓝 (Q z)) := hRaw j hCase hj
  have hBall : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (1 : ℂ) R := Metric.isOpen_ball.mem_nhds hz
  refine tendsto_nhds_unique hT (hQ.congr' ?_)
  filter_upwards [hBall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := jacobiRightSide N j z (decide (j = 0)))] with w hw hd
  exact (hFQ w hw hd.1).symm

/-- For positive deformation time, the literal finite Jacobi error has an
analytic extension over the entire right matching disk. A single radius
works for every positive rank. The endpoint uses the separate negative,
zero and positive right-shape bounds. -/
theorem exists_uniform_jacobiRightFiniteError_analytic_extension {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ n : ℕ, ∀ {t : ℝ} (ht : 0 < t)
      (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ),
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ upper ↔ z ∈ jacobiRightUpperModelSector (n+1)) →
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ lower ↔ z ∈ jacobiRightLowerModelSector (n+1)) →
      ∃ F : ℂ → RHMatrix, AnalyticOnNhd ℂ F (Metric.ball (1 : ℂ) R) ∧
        (∀ z ∈ Metric.ball (1 : ℂ) R, jacobiRightCoordinate (n+1) z ∈ rhDomain →
          F z = jacobiFiniteErrorMatrix ha hb ht.le n R Ψ upper lower z) ∧
        ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 → F z = jacobiFiniteErrorMatrix ha hb ht.le n R Ψ upper lower z := by
  obtain ⟨η,hη,hP⟩ := exists_uniform_jacobiRightFiniteError_punctured_analytic_extension ha hb
  refine ⟨min η (1/2),lt_min hη (by norm_num),?_⟩
  intro R hR n t ht Ψ upper lower hu hl
  have hHalf : R < 1/2 := hR.2.trans_le (min_le_right _ _)
  obtain ⟨G,hGa,hGQ,hGnear⟩ := hP R ⟨hR.1,hR.2.trans_le (min_le_left _ _)⟩ n ht.le Ψ upper lower hu hl
  have hSupport : JacobiRightModelSectorSupport (n+1) upper lower := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hR.1] with z hz _
    exact ⟨hu z hz,hl z hz⟩
  obtain ⟨δ,hδ,hRaw⟩ := Metric.eventually_nhds_iff.mp hGnear
  let r := min R δ
  have hr : 0 < r := lt_min hR.1 hδ
  have hrR : r ≤ R := min_le_left _ _
  have hAnalytic : DifferentiableOn ℂ G (Metric.ball (1 : ℂ) r \ {1}) :=
    hGa.differentiableOn.mono (sdiff_subset_sdiff_left (Metric.ball_subset_ball hrR))
  have hGlue (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) r \ {1}) (hi : z.im ≠ 0) :
      G z = jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹ := by
    have hzR := Metric.ball_subset_ball hrR hz.1
    exact (hRaw (Metric.ball_subset_ball (min_le_right _ _) hz.1) hi).trans
      (by rw [jacobiFiniteErrorMatrix,jacobiRightFiniteErrorParametrix_eq hHalf hzR])
  obtain ⟨ρ,hρ,_,hRemovable⟩ := jacobiRightError_removable_of_modelSectorSupport ha hb ht n upper lower
    hSupport hr hAnalytic hGlue
  let F := Function.update G (1 : ℂ) (limUnder (𝓝[≠] (1 : ℂ)) G)
  have hFG (z : ℂ) (hz : z ≠ 1) : F z = G z := Function.update_of_ne hz _ _
  refine ⟨F,?_,?_,?_⟩
  · intro z hz
    by_cases he : z = 1
    · subst z
      exact (hRemovable.analyticOnNhd Metric.isOpen_ball) 1 (by simpa using hρ)
    · apply (hGa z ⟨hz,he⟩).congr
      have hNear : ∀ᶠ w in 𝓝 z, w ≠ 1 := isOpen_ne.mem_nhds he
      filter_upwards [hNear] with w hw using (hFG w hw).symm
  · intro z hz hD
    have he : z ≠ 1 := fun he => hD.1 (he ▸ jacobiRightCoordinate_one (n+1))
    exact (hFG z he).trans (hGQ z hz hD)
  · filter_upwards [hGnear] with z hz hi
    have hn : z ≠ 1 := fun he => hi (by simp [he])
    exact (hFG z hn).trans (hz hi)

end PainleveOrthogonalSymplectic
