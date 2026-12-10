import PainleveOrthogonalSymplectic.JacobiRightIntervalTrace
import Batteries.Tactic.OpenPrivate

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace PainleveOrthogonalSymplectic

open private rightInterval_det_limit from PainleveOrthogonalSymplectic.JacobiRightIntervalTrace

/-- The actual finite error has matching full upper and lower traces on the
whole physical interval segment in a fixed right matching disk. The radius
works simultaneously for all positive ranks and finite deformation times. -/
theorem exists_uniform_jacobiRightFiniteError_interval_common_trace {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ n : ℕ, ∀ {t : ℝ} (ht : 0 ≤ t)
      (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ),
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ upper ↔ z ∈ jacobiRightUpperModelSector (n+1)) →
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ lower ↔ z ∈ jacobiRightLowerModelSector (n+1)) →
      ∀ w ∈ Ioo (1-R) 1, ∃ Q : RHMatrix,
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
          (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 Q) ∧
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
          (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 Q) := by
  obtain ⟨v, hv, hTr⟩ := (nhdsLT_basis (1 : ℝ)).mem_iff.mp
    (eventually_jacobiRightLocal_interval_jump a hb |>.and eventually_jacobiRightModelSectors_interval_support)
  have hDet : ∀ᶠ z in 𝓝 (1 : ℂ), ∀ N : ℕ, 0 < N → z.im ≠ 0 →
      (jacobiRightLocalParametrix a b N z).det = 1 := by
    filter_upwards [eventually_det_jacobiRightLocal a hb,eventually_jacobiRightCoordinate_sides]
      with z hzDet hzSides N hN hzIm
    have hξIm : (jacobiRightCoordinate N z).im ≠ 0 := by
      rcases lt_or_gt_of_ne hzIm with hNeg | hPos
      · exact ((hzSides N hN).2 hNeg).ne
      · exact ((hzSides N hN).1 hPos).ne'
    exact hzDet N hN (Or.inl hzIm) (fun h0 => hξIm (by simp [h0]))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hDet
  let η := min (1/2) (min δ (1-v))
  refine ⟨η, lt_min (by norm_num) (lt_min hδ (sub_pos.mpr hv)), ?_⟩
  intro R hR n t ht Ψ upper lower hu hl w hw
  have hN : 0 < n+1 := Nat.succ_pos n
  have hHalf : R < 1/2 := hR.2.trans_le (min_le_left _ _)
  have hRδ : R ≤ δ := hR.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRv : R ≤ 1-v := hR.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hwv : w ∈ Ioo v 1 := ⟨by linarith [hw.1],hw.2⟩
  have hw01 : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw.1],hw.2⟩
  have hwR : (w : ℂ) ∈ Metric.ball (1 : ℂ) R := by
    rw [Metric.mem_ball,dist_eq_norm,show (1 : ℂ) = ((1:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonpos (sub_nonpos.mpr hw.2.le)]
    linarith [hw.1]
  obtain ⟨p,m,hp,hm,hJ⟩ := (hTr hwv).1 (n+1) hN
  obtain ⟨hU,hL⟩ := (hTr hwv).2 (n+1) hN
  let P := jacobiRightLocalParametrix a b (n+1)
  let lU := 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)
  let lL := 𝓝[{z : ℂ | z.im < 0}] (w : ℂ)
  have hBall : ∀ᶠ z in 𝓝 (w : ℂ), z ∈ Metric.ball (1 : ℂ) R := Metric.isOpen_ball.mem_nhds hwR
  have hEq : jacobiFiniteErrorParametrix a b R (n+1) Ψ =ᶠ[𝓝 (w : ℂ)] P := by
    filter_upwards [hBall] with z hz
    have hZR : ‖z-1‖ < R := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
    have hL : z ∉ Metric.ball (0 : ℂ) R := by
      intro h
      have hZL : ‖z‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using h
      have hNorm := norm_sub_norm_le (1:ℂ) z
      rw [norm_one,norm_sub_rev] at hNorm
      linarith
    simp only [jacobiFiniteErrorParametrix,hL,hz,↓reduceIte,P]
  have hU' : ∀ᶠ z in lU, z ∈ upper := by
    filter_upwards [hBall.filter_mono nhdsWithin_le_nhds,hU] with z hz hzu
    exact (hu z hz).mpr hzu
  have hL' : ∀ᶠ z in lL, z ∉ upper ∧ z ∈ lower := by
    filter_upwards [hBall.filter_mono nhdsWithin_le_nhds,hL] with z hz hzl
    exact ⟨mt (hu z hz).mp hzl.1,(hl z hz).mpr hzl.2⟩
  have hDU : ∀ᶠ z in lU, (P z).det=1 := by
    filter_upwards [hBall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz him
    exact hd (Metric.ball_subset_ball hRδ hz) (n+1) hN (show 0 < z.im from him).ne'
  have hDL : ∀ᶠ z in lL, (P z).det=1 := by
    filter_upwards [hBall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz him
    exact hd (Metric.ball_subset_ball hRδ hz) (n+1) hN (show z.im < 0 from him).ne
  have : lU.NeBot := nhdsWithin_upper_real_neBot w
  have : lL.NeBot := nhdsWithin_lower_real_neBot w
  exact jacobiFiniteError_interval_common_trace ha hb ht n hw01 R Ψ upper lower
    hU' hL' (hEq.filter_mono nhdsWithin_le_nhds) (hEq.filter_mono nhdsWithin_le_nhds)
    hp hm hDU hDL (rightInterval_det_limit hp hDU) (rightInterval_det_limit hm hDL) hJ

open private tendsto_rhOriginFactor_of_parts from PainleveOrthogonalSymplectic.RHOriginJump
open private eventually_arg_on_rhSide from PainleveOrthogonalSymplectic.RHOriginJump
open private continuous_rhLower analyticAt_jacobiLensWeight from PainleveOrthogonalSymplectic.JacobiLensOpening
open private tendsto_matrix_inv_of_det_one from PainleveOrthogonalSymplectic.JacobiFiniteErrorMatrix

private theorem eventually_jacobiRightLens_lateral_side_membership {N : ℕ} {j : Fin 3} {ζ : ℂ}
    (hCont : ContinuousAt (jacobiRightCoordinate N) ζ)
    (hRay : jacobiRightCoordinate N ζ ∈ rhRay j)
    (hj : (j = 0 ∧ 0 < ζ.im) ∨ (j = 2 ∧ ζ.im < 0)) :
    (∀ᶠ z in 𝓝[jacobiRightSide N j ζ true] ζ,
      z ∉ jacobiRightUpperModelSector N ∧ (z ∈ jacobiRightLowerModelSector N ↔ j = 2)) ∧
    (∀ᶠ z in 𝓝[jacobiRightSide N j ζ false] ζ,
      (z ∈ jacobiRightUpperModelSector N ↔ j = 0) ∧ z ∉ jacobiRightLowerModelSector N) := by
  let ξ := jacobiRightCoordinate N ζ
  have hξ₀ : ξ ≠ 0 := by
    obtain ⟨u,hu,he⟩ := hRay
    change ξ = _ at he
    rw [he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') (Complex.exp_ne_zero _)
  have hξS : ξ ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_, hξ₀⟩
    change (jacobiRightCoordinate N ζ).arg ≠ Real.pi
    rw [rhRay_arg hRay]
    rcases hj with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [rhRayAngle] <;> linarith [Real.pi_pos]
  have hMap (s : Bool) : Tendsto (jacobiRightCoordinate N) (𝓝[jacobiRightSide N j ζ s] ζ)
      (𝓝[rhSide j ξ s] ξ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hCont.tendsto.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have hAng (s : Bool) : ∀ᶠ z in 𝓝[jacobiRightSide N j ζ s] ζ,
      if s then (jacobiRightCoordinate N z).arg < rhRayAngle j
      else rhRayAngle j < (jacobiRightCoordinate N z).arg :=
    (hMap s).eventually (eventually_arg_on_rhSide hRay hξS s)
  rcases hj with ⟨rfl,hi⟩ | ⟨rfl,hi⟩
  · have hp : ∀ᶠ z in 𝓝 ζ, 0 < z.im := Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hi)
    constructor
    · filter_upwards [hAng true, hp.filter_mono nhdsWithin_le_nhds] with z ha hp
      have ha' : (jacobiRightCoordinate N z).arg < 2*Real.pi/3 := by simpa [rhRayAngle] using ha
      exact ⟨fun h => (not_lt_of_ge ha'.le) h.2, iff_of_false (fun h => (not_lt_of_ge hp.le) h.1) (by decide)⟩
    · filter_upwards [hAng false, hp.filter_mono nhdsWithin_le_nhds] with z ha hp
      have ha' : 2*Real.pi/3 < (jacobiRightCoordinate N z).arg := by simpa [rhRayAngle] using ha
      exact ⟨iff_of_true ⟨hp,ha'⟩ rfl, fun h => (not_lt_of_ge hp.le) h.1⟩
  · have hp : ∀ᶠ z in 𝓝 ζ, z.im < 0 := Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds hi)
    constructor
    · filter_upwards [hAng true, hp.filter_mono nhdsWithin_le_nhds] with z ha hp
      have ha' : (jacobiRightCoordinate N z).arg < -2*Real.pi/3 := by simpa [rhRayAngle] using ha
      exact ⟨fun h => (not_lt_of_ge hp.le) h.1, iff_of_true ⟨hp,ha'⟩ rfl⟩
    · filter_upwards [hAng false, hp.filter_mono nhdsWithin_le_nhds] with z ha hp
      have ha' : -2*Real.pi/3 < (jacobiRightCoordinate N z).arg := by simpa [rhRayAngle] using ha
      exact ⟨iff_of_false (fun h => (not_lt_of_ge hp.le) h.1) (by decide),
        fun h => (not_lt_of_ge ha'.le) h.2⟩

private theorem jacobiRightSide_neBot_of_regular {N : ℕ} {j : Fin 3} {ζ : ℂ}
    (hA : AnalyticAt ℂ (jacobiRightCoordinate N) ζ) (hD : deriv (jacobiRightCoordinate N) ζ ≠ 0)
    (hRay : jacobiRightCoordinate N ζ ∈ rhRay j) (s : Bool) :
    (𝓝[jacobiRightSide N j ζ s] ζ).NeBot := by
  have hmap := hA.hasStrictDerivAt.map_nhds_eq hD
  have hξ₀ : jacobiRightCoordinate N ζ ≠ 0 := by
    obtain ⟨r,hr,he⟩ := hRay
    rw [he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hcircle := nhdsWithin_rhSide_circle_neBot hRay (norm_pos_iff.mpr hξ₀) rfl s
  have hside : (𝓝[rhSide j (jacobiRightCoordinate N ζ) s] (jacobiRightCoordinate N ζ)).NeBot :=
    hcircle.mono (nhdsWithin_mono _ inter_subset_left)
  apply Filter.NeBot.of_map (m := jacobiRightCoordinate N)
  simpa only [jacobiRightSide, nhdsWithin, map_inf_principal_preimage, hmap] using hside

/-- Both lateral rays cancel in the literal finite error on a single fixed
right disk, uniformly for all positive ranks. Trace signs follow the
inward-oriented right physical lips. -/
theorem exists_uniform_jacobiRightFiniteError_lateral_common_trace {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ n : ℕ, ∀ {t : ℝ} (ht : 0 ≤ t)
      (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ),
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ upper ↔ z ∈ jacobiRightUpperModelSector (n+1)) →
      (∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ lower ↔ z ∈ jacobiRightLowerModelSector (n+1)) →
      ∀ (j : Fin 3) ζ, ζ ∈ Metric.ball (1 : ℂ) R →
        jacobiRightCoordinate (n+1) ζ ∈ rhRay j →
        ((j = 0 ∧ 0 < ζ.im) ∨ (j = 2 ∧ ζ.im < 0)) →
        ∃ Q : RHMatrix,
          Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
            (𝓝[jacobiRightSide (n+1) j ζ true] ζ) (𝓝 Q) ∧
          Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
            (𝓝[jacobiRightSide (n+1) j ζ false] ζ) (𝓝 Q) := by
  have hF := analyticAt_jacobiConformalPhaseRight
  have hFn : deriv jacobiConformalPhaseRight 1 ≠ 0 := by
    rw [hasDerivAt_jacobiConformalPhaseRight_one.deriv]
    norm_num
  obtain ⟨δF, hδF, hF⟩ := Metric.eventually_nhds_iff.mp
    (hF.eventually_analyticAt.and (hF.deriv.continuousAt.eventually_ne hFn))
  obtain ⟨δP, hδP, hPJ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_jacobiRightLocal_lens_jumps a hb)
  obtain ⟨δD, hδD, hPD⟩ := Metric.eventually_nhds_iff.mp (eventually_det_jacobiRightLocal a hb)
  let η := min (1/2) (min δF (min δP δD))
  refine ⟨η, lt_min (by norm_num) (lt_min hδF (lt_min hδP hδD)), ?_⟩
  intro R hR n t ht Ψ upper lower hU hL j ζ hz hRay hcase
  obtain ⟨hHalf,hRF,hRP,hRD⟩ : R < 1/2 ∧ R < δF ∧ R < δP ∧ R < δD := by
    simpa only [η, lt_min_iff] using hR.2
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  obtain ⟨hFa, hFd⟩ := hF (y := ζ) (Metric.ball_subset_ball hRF.le hz)
  have hCoord : AnalyticAt ℂ (jacobiRightCoordinate N) ζ := analyticAt_const.mul hFa
  have hCoordD : deriv (jacobiRightCoordinate N) ζ ≠ 0 := by
    have hd : HasDerivAt (jacobiRightCoordinate N) ((N : ℂ)^2 * deriv jacobiConformalPhaseRight ζ) ζ :=
      hFa.differentiableAt.hasDerivAt.const_mul _
    rw [hd.deriv]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')) hFd
  have hsign : ζ.im ≠ 0 := hcase.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hJ := hcase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  obtain ⟨p,m,hp,hm,hjm⟩ := hPJ (Metric.ball_subset_ball hRP.le hz) N hN j hcase hRay
  let l (s : Bool) := 𝓝[jacobiRightSide N j ζ s] ζ
  let P := jacobiRightLocalParametrix a b N
  let T := jacobiLensT ha hb ht n
  let S := jacobiLensS ha hb ht n upper lower
  let d := jacobiLensDecay N a b ζ
  have hl (s : Bool) : l s ≤ 𝓝 ζ := nhdsWithin_le_nhds
  have hGeo := eventually_jacobiRightLens_lateral_side_membership hCoord.continuousAt hRay hcase
  have hD (s : Bool) : ∀ᶠ z in l s, jacobiRightCoordinate N z ∈ rhDomain ∧
      z ∈ Metric.ball (1 : ℂ) R ∧ z.im ≠ 0 := by
    have hb : ∀ᶠ z in 𝓝 ζ, z ∈ Metric.ball (1 : ℂ) R := Metric.isOpen_ball.mem_nhds hz
    filter_upwards [self_mem_nhdsWithin (s := jacobiRightSide N j ζ s), hb.filter_mono (hl s),
      (Complex.continuous_im.continuousAt.eventually_ne hsign).filter_mono (hl s)] with z hd hb hi
    exact ⟨hd.1, hb, hi⟩
  have hdetP (s : Bool) : ∀ᶠ z in l s, (P z).det = 1 := by
    filter_upwards [hD s] with z hz
    exact hPD (Metric.ball_subset_ball hRD.le hz.2.1) N hN (Or.inl hz.2.2) hz.1.1
  have hdet {s : Bool} {M : RHMatrix} (hM : Tendsto P (l s) (𝓝 M)) : M.det = 1 := by
    have : (l s).NeBot := jacobiRightSide_neBot_of_regular hCoord hCoordD hRay s
    exact tendsto_nhds_unique ((continuous_id.matrix_det.continuousAt.tendsto).comp hM)
      (tendsto_const_nhds.congr' ((hdetP s).mono fun _ hz => hz.symm))
  have hT := (analyticOnNhd_jacobiLensT ha hb ht n ζ (Or.inl hsign)).continuousAt.tendsto
  have hDec : Tendsto (jacobiLensDecay N a b) (𝓝 ζ) (𝓝 d) := by
    have ho : ζ ∈ jacobiOuterDomain := Or.inl hsign
    have hwn : jacobiLensWeight a b ζ ≠ 0 := jacobiLensWeight_ne_zero a b ho
    have hW := (analyticAt_jacobiLensWeight a b (Or.inr hsign)
      (Or.inr (by simpa using neg_ne_zero.mpr hsign))).continuousAt.tendsto
    exact ((((analyticOnNhd_jacobiLensPhase ζ ho).continuousAt.tendsto).pow _).inv₀
      (pow_ne_zero _ (jacobiLensPhase_ne_zero ho))).div hW hwn
  have hS : ∃ Sp Sm : RHMatrix, Tendsto S (l true) (𝓝 Sp) ∧ Tendsto S (l false) (𝓝 Sm) ∧
      Sp = Sm * rhLower d := by
    rcases hJ with rfl | rfl
    · refine ⟨T ζ, T ζ * rhLower (-d), ?_, ?_, ?_⟩
      · apply (hT.mono_left (hl true)).congr'
        filter_upwards [hD true, hGeo.1] with z hd hg
        have hu := mt (hU z hd.2.1).mp hg.1
        have hlo := mt (hL z hd.2.1).mp (mt hg.2.mp (by decide))
        simp [S, jacobiLensS, hu, hlo]
      · apply ((hT.mono_left (hl false)).mul (continuous_rhLower.continuousAt.tendsto.comp
          (hDec.mono_left (hl false)).neg)).congr'
        filter_upwards [hD false, hGeo.2] with z hd hg
        have hu := (hU z hd.2.1).mpr (hg.1.mpr rfl)
        simp [S, jacobiLensS, hu, N]
      · have hcancel : rhLower (-d) * rhLower d = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [rhLower, Matrix.mul_apply, Fin.sum_univ_two]
        rw [mul_assoc, hcancel, mul_one]
    · refine ⟨T ζ * rhLower d, T ζ, ?_, ?_, rfl⟩
      · apply ((hT.mono_left (hl true)).mul (continuous_rhLower.continuousAt.tendsto.comp
          (hDec.mono_left (hl true)))).congr'
        filter_upwards [hD true, hGeo.1] with z hd hg
        have hu := mt (hU z hd.2.1).mp hg.1
        have hlo := (hL z hd.2.1).mpr (hg.2.mpr rfl)
        simp [S, jacobiLensS, hu, hlo, N]
      · apply (hT.mono_left (hl false)).congr'
        filter_upwards [hD false, hGeo.2] with z hd hg
        have hu := mt (hU z hd.2.1).mp (mt hg.1.mp (by decide))
        have hlo := mt (hL z hd.2.1).mp hg.2
        simp [S, jacobiLensS, hu, hlo]
  obtain ⟨Sp, Sm, hSp, hSm, hSJump⟩ := hS
  have hPJump : p = m * rhLower d := by
    have he : d = (jacobiRightAnalyticWeight a b ζ)⁻¹ * ((jacobiPhi ζ)^N)⁻¹^2 := by
      unfold d jacobiLensDecay
      rw [jacobiLensPhase_eq_jacobiPhi (Or.inl hsign), div_eq_mul_inv,
        show 2*N=N*2 by omega, pow_mul, inv_pow, mul_comm]
      rfl
    simpa only [he] using hjm
  have hJDet : IsUnit (rhLower d).det := by simp [rhLower, Matrix.det_fin_two]
  have hCancel : Sp * p⁻¹ = Sm * m⁻¹ := by
    rw [hSJump, hPJump]
    exact jacobiFiniteError_common_jump hJDet
  have hSel (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) R) :
      jacobiFiniteErrorParametrix a b R (n+1) Ψ z = P z := by
    have hZR : ‖z-1‖ < R := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
    have hL : z ∉ Metric.ball (0 : ℂ) R := by
      intro h
      have hZL : ‖z‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using h
      have hNorm := norm_sub_norm_le (1:ℂ) z
      rw [norm_one,norm_sub_rev] at hNorm
      linarith
    simp only [jacobiFiniteErrorParametrix,hL,hz,↓reduceIte,P,N]
  refine ⟨Sm*m⁻¹, ?_, ?_⟩
  · rw [← hCancel]
    apply (hSp.mul (tendsto_matrix_inv_of_det_one hp (hdetP true) (hdet hp))).congr'
    filter_upwards [hD true] with z hz
    simp only [jacobiFiniteErrorMatrix, hSel z hz.2.1, S, P]
  · apply (hSm.mul (tendsto_matrix_inv_of_det_one hm (hdetP false) (hdet hm))).congr'
    filter_upwards [hD false] with z hz
    simp only [jacobiFiniteErrorMatrix, hSel z hz.2.1, S, P]

private theorem rightOriginFactor_tendsto_central_ray {b : ℝ} (hb : -1 < b) {ξ : ℂ}
    (j : Fin 3) (hRay : ξ ∈ rhRay j) (hj : j = 0 ∨ j = 2) :
    ξ ∈ Complex.slitPlane ∧ Tendsto (rhOriginFactor b 0)
      (𝓝[rhSide j ξ (decide (j = 0))] ξ) (𝓝 (rhOriginFactor b 0 ξ)) := by
  have hne : ξ ≠ 0 := by
    obtain ⟨u,hu,rfl⟩ := hRay
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') (Complex.exp_ne_zero _)
  have hS : ξ ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, hne⟩
    rw [rhRay_arg hRay]
    rcases hj with rfl | rfl <;> simp [rhRayAngle] <;> linarith [Real.pi_pos]
  have hI : rhSectorFactor b ξ = 1 := by
    unfold rhSectorFactor
    rcases hj with rfl | rfl
    · have he : ξ.arg = 2*Real.pi/3 := by simpa [rhRayAngle] using rhRay_arg hRay
      rw [he, ite_eq_right (lt_irrefl _), ite_eq_right (by linarith [Real.pi_pos])]
    · have he : ξ.arg = -2*Real.pi/3 := by simpa [rhRayAngle] using rhRay_arg hRay
      rw [he, ite_eq_right (by linarith [Real.pi_pos]), ite_eq_right (lt_irrefl _)]
  have hT : rhSectorFactor b =ᶠ[𝓝[rhSide j ξ (decide (j = 0))] ξ] fun _ => 1 := by
    rcases hj with rfl | rfl
    · exact (eventually_rhSectorFactor_first b hRay hS).1
    · exact (eventually_rhSectorFactor_last b hRay hS).2
  refine ⟨hS, ?_⟩
  rw [rhOriginFactor_eq_gauge, hI]
  exact tendsto_rhOriginFactor_of_parts
    (((analyticOnNhd_rhOriginCauchy hb le_rfl) ξ hS).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((analyticAt_rhOriginGauge hS).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (rhOriginGauge_ne_zero hne) hT

/-- On each right lateral ray the assigned finite parametrix value is its
trace from the central model sector. This is an exact extension convention
for the literal matrix used in the finite error ratio. -/
theorem eventually_jacobiRightLocal_lateral_trace_eq_value (a : ℝ) {b : ℝ} (hb : -1 < b)
    (N : ℕ) :
    ∀ᶠ z in 𝓝 (1 : ℂ), ∀ (j : Fin 3), (j = 0 ∨ j = 2) → z.im ≠ 0 →
      jacobiRightCoordinate N z ∈ rhRay j →
      Tendsto (jacobiRightLocalParametrix a b N)
        (𝓝[jacobiRightSide N j z (decide (j = 0))] z)
        (𝓝 (jacobiRightLocalParametrix a b N z)) := by
  obtain ⟨A,hA,_,hEq⟩ := exists_besselThetaModel_eq_rhLocalTheta hb
  let c := jacobiRightCoordinate N
  have hCo : AnalyticAt ℂ c 1 := analyticAt_const.mul analyticAt_jacobiConformalPhaseRight
  have hNear : ∀ᶠ z in 𝓝 (1 : ℂ), c z ∈ Metric.ball 0 1 :=
    hCo.continuousAt.tendsto.eventually (by
      change _ ∈ 𝓝 (jacobiRightCoordinate N 1)
      rw [jacobiRightCoordinate_one]
      exact Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [hCo.eventually_analyticAt, hNear,
    (analyticAt_jacobiRightAnalyticPrefactor_one a b N).eventually_analyticAt] with z hzC hzA hzE
  intro j hj hIm hRay
  obtain ⟨hS,hO⟩ := rightOriginFactor_tendsto_central_ray hb j hRay hj
  let l := 𝓝[jacobiRightSide N j z (decide (j = 0))] z
  let W := jacobiRightSzegoRoot a b
  let p := fun z => jacobiPhi z ^ N
  let L := rhLower (-jacobiRightBesselShear b)
  have hOut : z ∈ jacobiOuterDomain := Or.inl hIm
  have hMap : Tendsto c l (𝓝[rhSide j (c z) (decide (j = 0))] (c z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have hW : AnalyticAt ℂ W z := analyticAt_jacobiRightSzegoRoot a b (Or.inr hIm)
    (Or.inr (by simpa using hIm))
  have hWn : W z ≠ 0 := jacobiRightSzegoRoot_ne_zero a b (jacobiOuterDomain_ne_zero hOut)
    (jacobiOuterDomain_ne_one hOut)
  have hp : AnalyticAt ℂ p z := (analyticAt_jacobiPhi (Or.inl hIm)).pow N
  have hpn : p z ≠ 0 := pow_ne_zero _ (jacobiPhi_ne_zero z)
  have hAp := (hA (c z) hzA).comp_of_eq hzC rfl
  have hB := hzE.mul ((analyticAt_const (v := L)).mul hAp)
  have hT := (((hB.continuousAt.tendsto.mono_left (show l ≤ 𝓝 z from nhdsWithin_le_nhds)).mul
    (hO.comp hMap)).mul ((analyticAt_rhDiagonal_comp (hW.inv hWn) hW).continuousAt.tendsto.mono_left
      (show l ≤ 𝓝 z from nhdsWithin_le_nhds))).mul
        ((analyticAt_rhDiagonal_comp (hp.inv hpn) hp).continuousAt.tendsto.mono_left
          (show l ≤ 𝓝 z from nhdsWithin_le_nhds))
  have he {w : ℂ} (hw : c w ∈ Metric.ball 0 1) (hs : c w ∈ Complex.slitPlane) :
      jacobiRightLocalParametrix a b N w =
        (jacobiRightAnalyticPrefactor a b N w * (L * A (c w))) * rhOriginFactor b 0 (c w) *
          rhDiagonal (W w)⁻¹ (W w) * rhDiagonal (p w)⁻¹ (p w) := by
    unfold jacobiRightLocalParametrix jacobiRightBesselModel
    change _ * (L * besselThetaModel b (c w)) * rhDiagonal (W w)⁻¹ (W w) * _ = _
    rw [hEq ⟨hw,hs⟩, rhLocalTheta]
    simp only [mul_assoc, p]
  rw [he hzA hS]
  apply hT.congr'
  have hEv : ∀ᶠ w in l, c w ∈ Metric.ball 0 1 :=
    hzC.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hzA) |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [hEv,self_mem_nhdsWithin (s := jacobiRightSide N j z (decide (j = 0)))] with w hw hws
  exact (he hw (slit_of_mem_rhDomain hws.1)).symm

/-- Near the right endpoint, the common lateral trace of the finite error
agrees with the raw ratio assigned on the lateral rays themselves. -/
theorem eventually_jacobiRightFiniteError_lateral_trace_eq_value {a b t R : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (hR : 0 < R) (hHalf : R < 1/2)
    (n : ℕ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ)
    (hu : ∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ upper ↔ z ∈ jacobiRightUpperModelSector (n+1))
    (hl : ∀ z ∈ Metric.ball (1 : ℂ) R, z ∈ lower ↔ z ∈ jacobiRightLowerModelSector (n+1)) :
    ∀ᶠ z in 𝓝 (1 : ℂ), ∀ j : Fin 3,
      ((j = 0 ∧ 0 < z.im) ∨ (j = 2 ∧ z.im < 0)) → jacobiRightCoordinate (n+1) z ∈ rhRay j →
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
        (𝓝[jacobiRightSide (n+1) j z (decide (j = 0))] z)
        (𝓝 (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower z)) := by
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  let P := jacobiRightLocalParametrix a b N
  have hSel (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) R) :
      jacobiFiniteErrorParametrix a b R (n+1) Ψ z = P z := by
    have hZR : ‖z-1‖ < R := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
    have hL : z ∉ Metric.ball (0 : ℂ) R := by
      intro h
      have hZL : ‖z‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using h
      have hNorm := norm_sub_norm_le (1:ℂ) z
      rw [norm_one,norm_sub_rev] at hNorm
      linarith
    simp only [jacobiFiniteErrorParametrix,hL,hz,↓reduceIte,P,N]
  have hC : AnalyticAt ℂ (jacobiRightCoordinate N) 1 := analyticAt_const.mul analyticAt_jacobiConformalPhaseRight
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hR, hC.eventually_analyticAt,
    eventually_jacobiRightLocal_lateral_trace_eq_value a hb N,
    (eventually_det_jacobiRightLocal a hb).eventually_nhds,
    eventually_det_jacobiRightLocal a hb] with z hz hca hTr hDet hDetAt
  intro j hj hRay
  have hIm : z.im ≠ 0 := hj.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hj' : j = 0 ∨ j = 2 := hj.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hGeo := eventually_jacobiRightLens_lateral_side_membership hca.continuousAt hRay hj
  let l := 𝓝[jacobiRightSide N j z (decide (j = 0))] z
  have hDom : ∀ᶠ w in l, jacobiRightCoordinate N w ∈ rhDomain :=
    by
      filter_upwards [self_mem_nhdsWithin (s := jacobiRightSide N j z (decide (j = 0)))] with w hw
      exact hw.1
  have hAll : ∀ᶠ w in l, w ∈ Metric.ball (1 : ℂ) R ∧ w.im ≠ 0 := by
    have hB : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (1 : ℂ) R := Metric.isOpen_ball.mem_nhds hz
    exact (hB.and (Complex.continuous_im.continuousAt.eventually_ne hIm)).filter_mono nhdsWithin_le_nhds
  have hDet' : ∀ᶠ w in l, (P w).det = 1 := by
    filter_upwards [hAll,hDom,hDet.filter_mono nhdsWithin_le_nhds] with w hw hd hdet
    exact hdet N hN (Or.inl hw.2) hd.1
  have hξn : jacobiRightCoordinate N z ≠ 0 := by
    obtain ⟨u,hu,he⟩ := hRay
    rw [he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') (Complex.exp_ne_zero _)
  have hP : Tendsto P l (𝓝 (P z)) := hTr j hj' hIm hRay
  have hP' := tendsto_matrix_inv_of_det_one hP hDet' (hDetAt N hN (Or.inl hIm) hξn)
  have hT := (analyticOnNhd_jacobiLensT ha hb ht n z (Or.inl hIm)).continuousAt.tendsto.mono_left
    (show l ≤ 𝓝 z from nhdsWithin_le_nhds)
  have hRaw : z ∉ upper ∧ z ∉ lower := by
    rcases hj with ⟨rfl,hi⟩ | ⟨rfl,hi⟩
    · have ha : (jacobiRightCoordinate N z).arg = 2*Real.pi/3 := by simpa [rhRayAngle] using rhRay_arg hRay
      exact ⟨fun h => (lt_irrefl _ (ha ▸ ((hu z hz).mp h).2)),
        fun h => (not_lt_of_ge hi.le) ((hl z hz).mp h).1⟩
    · have ha : (jacobiRightCoordinate N z).arg = -2*Real.pi/3 := by simpa [rhRayAngle] using rhRay_arg hRay
      exact ⟨fun h => (not_lt_of_ge hi.le) ((hu z hz).mp h).1,
        fun h => (lt_irrefl _ (ha ▸ ((hl z hz).mp h).2))⟩
  have hRawNear : ∀ᶠ w in l, w ∉ upper ∧ w ∉ lower := by
    rcases hj' with rfl | rfl
    · filter_upwards [hAll, hGeo.1] with w hw hg
      exact ⟨mt (hu w hw.1).mp hg.1, mt (hl w hw.1).mp (mt hg.2.mp (by decide))⟩
    · filter_upwards [hAll, hGeo.2] with w hw hg
      exact ⟨mt (hu w hw.1).mp (mt hg.1.mp (by decide)), mt (hl w hw.1).mp hg.2⟩
  have he : jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower z = jacobiLensT ha hb ht n z * (P z)⁻¹ := by
    simp [jacobiFiniteErrorMatrix,hSel z hz,jacobiLensS,hRaw.1,hRaw.2]
  rw [he]
  apply (hT.mul hP').congr'
  filter_upwards [hAll,hRawNear] with w hw hr
  simp [jacobiFiniteErrorMatrix,hSel w hw.1,jacobiLensS,hr.1,hr.2]

end PainleveOrthogonalSymplectic
