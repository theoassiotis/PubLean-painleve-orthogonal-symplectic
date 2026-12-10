import PainleveOrthogonalSymplectic.JacobiRightErrorPositive
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic
open Filter Set Asymptotics
open scoped Topology Matrix Matrix.Norms.Operator
open private norm_complex_log_le from PainleveOrthogonalSymplectic.JacobiFIKEndpoints
open private rightEndpoint_entry_le_norm from PainleveOrthogonalSymplectic.JacobiRightErrorEndpoint
namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 1200000

/-- A concrete integrable power dominates the endpoint logarithm. -/
theorem exists_right_log_half_bound : ∃ δ>(0:ℝ), ∀ r : ℝ, 0<r → r<δ → |Real.log r|≤r^(-(1/2:ℝ)) := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, |Real.log r|≤r^(-(1/2:ℝ)) := by
    filter_upwards [(isLittleO_log_rpow_nhdsGT_zero (by norm_num : -(1/2:ℝ)<0)).bound zero_lt_one,self_mem_nhdsWithin] with r hr hrPos
    simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.rpow_nonneg hrPos.le _)] using hr
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨δ,hδ,fun r hr hrd => hB ⟨?_,hr⟩⟩
  simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr] using hrd

/-- The order-zero Bessel Cauchy factor has an integrable half-power bound. -/
theorem exists_norm_rightOriginCauchy_zero_half_bound :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ ξ∈Complex.slitPlane, ‖ξ‖<δ → ‖rhOriginCauchy 0 0 ξ‖≤C*‖ξ‖^(-(1/2:ℝ)) := by
  obtain ⟨A,hA,hEq⟩ := exists_rhOriginCauchy_zero_integer 0
  obtain ⟨δL,hδL,hLog⟩ := exists_right_log_half_bound
  have hAC : ContinuousOn A (Metric.closedBall (0:ℂ) (1/2)) := fun z hz =>
    (hA z (by simpa [Metric.mem_ball,dist_zero_right] using (lt_of_le_of_lt
      (show ‖z‖≤1/2 by simpa using hz) (by norm_num : (1/2:ℝ)<1)))).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℂ) (1/2)).image_of_continuousOn hAC).isBounded.exists_norm_le
  let M := max B 1
  let k := ‖Complex.I/(2*(Real.pi:ℂ))‖
  refine ⟨min δL (1/2),M+k*(1+Real.pi)+1,lt_min hδL (by norm_num),by dsimp [M,k]; positivity,fun ξ hξ hz => ?_⟩
  have hr : 0<‖ξ‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hξ)
  have hrHalf : ‖ξ‖<1/2 := hz.trans_le (min_le_right _ _)
  have hRp : 1≤‖ξ‖^(-(1/2:ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr (hrHalf.le.trans (by norm_num)) (by norm_num)
  have hAz : ‖A ξ‖≤M := (hB _ ⟨ξ,by simpa using hrHalf.le,rfl⟩).trans (le_max_left _ _)
  have hLogZ := hLog ‖ξ‖ hr (hz.trans_le (min_le_left _ _))
  have hEqZ := hEq ξ ⟨by simpa [Metric.mem_ball,dist_zero_right] using hrHalf.trans (by norm_num : (1/2:ℝ)<1),hξ⟩
  norm_num only [Nat.cast_zero,pow_zero,mul_one] at hEqZ
  rw [hEqZ]
  have hNorm₀ := norm_sub_le (A ξ) (Complex.I/(2*(Real.pi:ℂ))*Complex.log ξ)
  rw [norm_mul] at hNorm₀
  have hNorm := hNorm₀.trans (add_le_add hAz (mul_le_mul_of_nonneg_left (norm_complex_log_le ξ) (norm_nonneg _)))
  dsimp [k] at *
  nlinarith [norm_nonneg (Complex.I/(2*(Real.pi:ℂ))),mul_le_mul_of_nonneg_left hLogZ (norm_nonneg (Complex.I/(2*(Real.pi:ℂ)))),
    mul_le_mul_of_nonneg_left hRp (show 0≤M from zero_le_one.trans (le_max_right _ _)),
    mul_le_mul_of_nonneg_left hRp (mul_nonneg (norm_nonneg (Complex.I/(2*(Real.pi:ℂ)))) Real.pi_pos.le)]


/-- Actual logarithmic FIK growth is dominated by an integrable half power. -/
theorem exists_jacobiFIK_zero_half_bound {a t : ℝ} (ha : -1<a) (ht : 0<t) (n : ℕ) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ z : ℂ, jacobiOffCut z → ‖z-1‖<δ →
      ‖jacobiFIKMatrix ha (by norm_num : -1<(0:ℝ)) ht.le n z‖≤C*‖z-1‖^(-(1/2:ℝ)) := by
  obtain ⟨δL,hδL,hLog⟩ := exists_right_log_half_bound
  obtain ⟨C,hC,hBound⟩ := exists_norm_jacobiFIKMatrix_le_log_one ha ht n
  refine ⟨min δL (1/4),2*C,lt_min hδL (by norm_num),by positivity,fun z hz hzr => ?_⟩
  have hr : 0<‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz 1 (by constructor <;> norm_num)))
  have hHalf : ‖z-1‖<1/4 := hzr.trans_le (min_le_right _ _)
  have hp : 1≤‖z-1‖^(-(1/2:ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr (hHalf.le.trans (by norm_num)) (by norm_num)
  have hLogZ := hLog ‖z-1‖ hr (hzr.trans_le (min_le_left _ _))
  apply (hBound z hz hHalf.le).trans
  nlinarith [mul_le_mul_of_nonneg_left hLogZ hC.le,mul_le_mul_of_nonneg_left hp hC.le]

/-- The actual order-zero Cauchy factor in physical right-endpoint distance. -/
theorem exists_rightOriginCauchy_zero_physical_half_bound {N : ℕ} (hN : 0<N) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ z : ℂ, ‖z-1‖<δ →
      jacobiRightCoordinate N z ∈ Complex.slitPlane →
      ‖rhOriginCauchy 0 0 (jacobiRightCoordinate N z)‖≤C*‖z-1‖^(-(1/2:ℝ)) := by
  obtain ⟨δM,K,hδM,hK,hC⟩ := exists_norm_rightOriginCauchy_zero_half_bound
  obtain ⟨δR,hδR,_,hR⟩ := exists_jacobiRight_phase_radius
  have hCont : ContinuousAt (jacobiRightCoordinate N) 1 :=
    (analyticAt_const.mul analyticAt_jacobiConformalPhaseRight).continuousAt
  have hSmall : ∀ᶠ z in 𝓝 (1:ℂ), ‖jacobiRightCoordinate N z‖<δM := by
    have h := hCont.norm.eventually (gt_mem_nhds (by simpa using hδM : ‖jacobiRightCoordinate N 1‖<δM))
    exact h
  obtain ⟨δC,hδC,hSmall⟩ := Metric.eventually_nhds_iff.mp hSmall
  let q := 2*(N:ℝ)^2
  have hq : 0<q := by dsimp [q]; positivity
  refine ⟨min δR δC,K*q^(-(1/2:ℝ)),lt_min hδR hδC,mul_pos hK (Real.rpow_pos_of_pos hq _),fun z hz hξ => ?_⟩
  have hr : 0<‖z-1‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hz1 : z=1 := sub_eq_zero.mp h
    simpa [hz1] using Complex.slitPlane_ne_zero hξ
  have hLower : q*‖z-1‖≤‖jacobiRightCoordinate N z‖ := by
    have hPhase := hR z (hz.trans_le (min_le_left _ _)).le
    rw [jacobiRightCoordinate,norm_mul,norm_pow,Complex.norm_natCast]
    dsimp [q]
    nlinarith [sq_nonneg (N:ℝ)]
  have hSmallZ := hSmall (by rw [dist_eq_norm]; exact hz.trans_le (min_le_right _ _))
  apply (hC _ hξ hSmallZ).trans
  calc
    K*‖jacobiRightCoordinate N z‖^(-(1/2:ℝ)) ≤ K*(q*‖z-1‖)^(-(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hq hr) hLower (by norm_num : -(1/2:ℝ)≤0)) hK.le
    _ = _ := by rw [Real.mul_rpow hq.le hr.le]; ring


/-- The actual order-zero regularized column product has only an
integrable half-power singularity; the bounded first column is retained. -/
theorem exists_jacobiFIK_zero_column_product_half_bound {a t : ℝ}
    (ha : -1<a) (ht : 0<t) (n : ℕ) {D C : ℝ} (hD : 0≤D) (hC : 0≤C) :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ z : ℂ, jacobiOffCut z → ‖z-1‖<δ → ∀ d c : ℂ,
      ‖d‖≤D → ‖d⁻¹‖≤D → ‖c‖≤C*‖z-1‖^(-(1/2:ℝ)) →
      ‖jacobiFIKMatrix ha (by norm_num : -1<(0:ℝ)) ht.le n z * rhDiagonal d d⁻¹ * rhUpper (-c)‖≤K*‖z-1‖^(-(1/2:ℝ)) := by
  obtain ⟨M,hM,hFirst⟩ := exists_jacobiFIK_firstColumn_bound ha (by norm_num : -1<(0:ℝ)) ht.le n
  obtain ⟨δY,G,hδY,hG,hY⟩ := exists_jacobiFIK_zero_half_bound ha ht n
  let K := M*D+M*D*C+G*D+1
  refine ⟨min δY (1/4),K,lt_min hδY (by norm_num),by dsimp [K]; positivity,fun z hz hzr d c hd hdi hc => ?_⟩
  have hr : 0<‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz 1 (by constructor <;> norm_num)))
  have hHalf : ‖z-1‖<1/4 := hzr.trans_le (min_le_right _ _)
  have hSecond (i : Fin 2) : ‖jacobiFIKMatrix ha (by norm_num : -1<(0:ℝ)) ht.le n z i 1‖≤G*‖z-1‖^(-(1/2:ℝ)) :=
    (rightEndpoint_entry_le_norm _ i 1).trans (hY z hz (hzr.trans_le (min_le_left _ _)))
  apply (rightEndpoint_negative_column_bound _ d c hM.le hG.le hD hC hr
    (hHalf.le.trans (by norm_num)) (by norm_num : -(1/2:ℝ)<0) (hFirst z hHalf.le) hSecond hd hdi hc).trans
  exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Actual order-zero right error removability from the checked half-power growth. -/
theorem jacobiRightError_removable_zero {a b t : ℝ} (ha : -1<a) (hb : -1<b)
    (hb0 : b=0) (ht : 0<t) (n : ℕ) (upper lower : Set ℂ)
    {R H : ℂ → RHMatrix} {δ₀ : ℝ} (hδ₀ : 0<δ₀)
    (hH : AnalyticAt ℂ H 1) (hHdet : (H 1).det=1)
    (hAnalytic : DifferentiableOn ℂ R (Metric.ball (1:ℂ) δ₀ \ {1}))
    (hGlue : ∀ z ∈ Metric.ball (1:ℂ) δ₀ \ {1}, z.im≠0 →
      R z = jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹)
    (hCancel : ∀ᶠ z in 𝓝 (1:ℂ), z.im≠0 →
      jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹ =
        rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹ *
          (jacobiFIKMatrix ha hb ht.le n z *
            rhDiagonal (jacobiRightEndpointBalance (n+1) a b t z) (jacobiRightEndpointBalance (n+1) a b t z)⁻¹ *
              rhUpper (-rhOriginCauchy b 0 (jacobiRightCoordinate (n+1) z))) * (H z)⁻¹) :
    ∃ δ>(0:ℝ), δ≤δ₀ ∧ DifferentiableOn ℂ
      (Function.update R 1 (limUnder (𝓝[≠] (1:ℂ)) R)) (Metric.ball (1:ℂ) δ) := by
  subst b
  have hN : 0<n+1 := Nat.succ_pos n
  obtain ⟨δD,D,hδD,hD,hBalance⟩ := exists_jacobiRightEndpointBalance_unit_bound hN a (0:ℝ) t
  obtain ⟨δC,C,hδC,hC,hCauchy⟩ := exists_rightOriginCauchy_zero_physical_half_bound hN
  obtain ⟨δY,K,hδY,hK,hProduct⟩ := exists_jacobiFIK_zero_column_product_half_bound ha ht n hD.le hC.le
  have hHinv : ContinuousAt (fun z => (H z)⁻¹) 1 :=
    (continuousAt_matrix_inv (H 1) (by rw [Ring.inverse_eq_inv',hHdet]; exact continuousAt_inv₀ one_ne_zero)).comp hH.continuousAt
  let L := ‖(H 1)⁻¹‖+1
  have hL : 0<L := by dsimp [L]; positivity
  have hHBound : ∀ᶠ z in 𝓝 (1:ℂ), ‖(H z)⁻¹‖<L :=
    hHinv.norm.eventually (gt_mem_nhds (by dsimp [L]; linarith))
  have hCond : ∀ᶠ z in 𝓝 (1:ℂ), ‖z-1‖<δD ∧ ‖z-1‖<δC ∧ ‖(H z)⁻¹‖≤L ∧
      (z.im≠0 → jacobiRightCoordinate (n+1) z ∈ Complex.slitPlane) ∧
      (z.im≠0 → jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a (0:ℝ) (n+1) z)⁻¹ =
        rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹ *
          (jacobiFIKMatrix ha hb ht.le n z *
            rhDiagonal (jacobiRightEndpointBalance (n+1) a (0:ℝ) t z) (jacobiRightEndpointBalance (n+1) a (0:ℝ) t z)⁻¹ *
              rhUpper (-rhOriginCauchy (0:ℝ) 0 (jacobiRightCoordinate (n+1) z))) * (H z)⁻¹) := by
    filter_upwards [Metric.ball_mem_nhds (1:ℂ) hδD,Metric.ball_mem_nhds (1:ℂ) hδC,
      hHBound,eventually_jacobiRightCoordinate_sides,hCancel] with z hzD hzC hzH hzSide hzCancel
    refine ⟨by simpa [Metric.mem_ball,dist_eq_norm] using hzD,
      by simpa [Metric.mem_ball,dist_eq_norm] using hzC,hzH.le,?_,hzCancel⟩
    intro hzIm
    rcases lt_or_gt_of_ne hzIm with hz | hz
    · exact Or.inr ((hzSide (n+1) hN).2 hz).ne
    · exact Or.inr ((hzSide (n+1) hN).1 hz).ne'
  obtain ⟨δG,hδG,hCond⟩ := Metric.eventually_nhds_iff.mp hCond
  let δ := min δ₀ (min δG (min (1/4) δY))
  have hδ : 0<δ := lt_min hδ₀ (lt_min hδG (lt_min (by norm_num) hδY))
  have hδLe : δ≤δ₀ := min_le_left _ _
  let Q := ‖rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹‖
  refine ⟨δ,hδ,hδLe,rightEndpoint_removable_of_nonreal_rpow_bound (b := -(1/2:ℝ)) (C := Q*K*L) hδ (by norm_num)
    (hAnalytic.mono (sdiff_subset_sdiff_left (Metric.ball_subset_ball hδLe))) ?_⟩
  intro z hz hzIm
  have hzr : ‖z-1‖<δ := by simpa [Metric.mem_ball,dist_eq_norm] using hz.1
  have hGC := hCond (by rw [dist_eq_norm]; exact hzr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hOff : jacobiOffCut z := mem_jacobiOuterDomain_iff.mp (Or.inl hzIm)
  have hB := hBalance z hGC.1 hz.2
  have hCore := hProduct z hOff (hzr.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) _ _ hB.1 hB.2 (hCauchy z hGC.2.1 (hGC.2.2.2.1 hzIm))
  rw [hGlue z ⟨Metric.ball_subset_ball hδLe hz.1,hz.2⟩ hzIm,hGC.2.2.2.2 hzIm]
  calc
    _ ≤ (Q*(K*‖z-1‖^(-(1/2:ℝ))))*L :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hCore (norm_nonneg _))) hGC.2.2.1
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hK.le (Real.rpow_nonneg (norm_nonneg _) _))))
    _ = (Q*K*L)*‖z-1‖^(-(1/2:ℝ)) := by ring


/-- The order-zero actual error is removable under only punctured holomorphic gluing and exact eventual sector coherence. -/
theorem jacobiRightError_removable_of_coherent_zero {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (hb0 : b=0) (ht : 0<t) (n : ℕ) (upper lower : Set ℂ)
    {R : ℂ → RHMatrix} {δ₀ : ℝ} (hδ₀ : 0<δ₀)
    (hAnalytic : DifferentiableOn ℂ R (Metric.ball (1:ℂ) δ₀ \ {1}))
    (hGlue : ∀ z ∈ Metric.ball (1:ℂ) δ₀ \ {1}, z.im≠0 →
      R z = jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹)
    (hCoherent : ∀ᶠ z in 𝓝 (1:ℂ), z.im≠0 →
      rhDiagonal (jacobiPhi z^(n+1))⁻¹ (jacobiPhi z^(n+1)) *
        jacobiRightOpeningFactor (n+1) a b upper lower z =
      rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
        rhSectorFactor b (jacobiRightCoordinate (n+1) z) *
        rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
        rhDiagonal (jacobiPhi z^(n+1))⁻¹ (jacobiPhi z^(n+1))) :
    ∃ δ>(0:ℝ), δ≤δ₀ ∧ DifferentiableOn ℂ
      (Function.update R 1 (limUnder (𝓝[≠] (1:ℂ)) R)) (Metric.ball (1:ℂ) δ) := by
  have hN : 0<n+1 := Nat.succ_pos n
  obtain ⟨A,hA,hAdet,hAModel⟩ := exists_besselThetaModel_eq_rhLocalTheta hb
  let H : ℂ → RHMatrix := fun z => jacobiRightAnalyticPrefactor a b (n+1) z *
    rhLower (-jacobiRightBesselShear b) * A (jacobiRightCoordinate (n+1) z)
  have hC : AnalyticAt ℂ (jacobiRightCoordinate (n+1)) 1 :=
    analyticAt_const.mul analyticAt_jacobiConformalPhaseRight
  have hHA : AnalyticAt ℂ H 1 := ((analyticAt_jacobiRightAnalyticPrefactor_one a b (n+1)).mul
    analyticAt_const).mul ((hA 0 (by simp)).comp_of_eq hC (jacobiRightCoordinate_one (n+1)))
  obtain ⟨δE,hδE,_,hEdet,_⟩ := exists_ball_jacobiRightPrefactor a b hN
  have hHdet : (H 1).det=1 := by
    simp only [H,Matrix.det_mul,det_rhLower,hEdet 1 (by simpa using hδE),
      jacobiRightCoordinate_one,hAdet 0 (by simp),mul_one]
  apply jacobiRightError_removable_zero ha hb hb0 ht n upper lower hδ₀ hHA hHdet hAnalytic hGlue
  have hT : Tendsto (jacobiRightCoordinate (n+1)) (𝓝 (1:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [jacobiRightCoordinate_one] using hC.continuousAt.tendsto
  filter_upwards [hT.eventually (Metric.ball_mem_nhds (0:ℂ) zero_lt_one),
    eventually_jacobiRightCoordinate_sides,hCoherent] with z hzBall hzSide hzCoherent hzIm
  have hξ : jacobiRightCoordinate (n+1) z ∈ Complex.slitPlane := by
    rcases lt_or_gt_of_ne hzIm with hz | hz
    · exact Or.inr ((hzSide (n+1) hN).2 hz).ne
    · exact Or.inr ((hzSide (n+1) hN).1 hz).ne'
  apply jacobiRightError_cancel_of_sector_coherence ha hb ht.le n upper lower
    (Or.inl hzIm) (Complex.slitPlane_ne_zero hξ) (H z) ?_ (hzCoherent hzIm)
  rw [jacobiRightLocalParametrix,jacobiRightBesselModel,hAModel ⟨hzBall,hξ⟩]
  simp only [H,rhLocalTheta,mul_assoc]

/-- Right endpoint removability for the full Jacobi shape range. -/
theorem jacobiRightError_removable_of_coherent {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0<t) (n : ℕ) (upper lower : Set ℂ)
    {R : ℂ → RHMatrix} {δ₀ : ℝ} (hδ₀ : 0<δ₀)
    (hAnalytic : DifferentiableOn ℂ R (Metric.ball (1:ℂ) δ₀ \ {1}))
    (hGlue : ∀ z ∈ Metric.ball (1:ℂ) δ₀ \ {1}, z.im≠0 →
      R z = jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹)
    (hCoherent : ∀ᶠ z in 𝓝 (1:ℂ), z.im≠0 →
      rhDiagonal (jacobiPhi z^(n+1))⁻¹ (jacobiPhi z^(n+1)) *
        jacobiRightOpeningFactor (n+1) a b upper lower z =
      rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
        rhSectorFactor b (jacobiRightCoordinate (n+1) z) *
        rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
        rhDiagonal (jacobiPhi z^(n+1))⁻¹ (jacobiPhi z^(n+1))) :
    ∃ δ>(0:ℝ), δ≤δ₀ ∧ DifferentiableOn ℂ
      (Function.update R 1 (limUnder (𝓝[≠] (1:ℂ)) R)) (Metric.ball (1:ℂ) δ) := by
  rcases lt_trichotomy b 0 with hn | hz | hp
  · exact jacobiRightError_removable_of_coherent_negative ha hb hn ht n upper lower hδ₀
      hAnalytic hGlue hCoherent
  · exact jacobiRightError_removable_of_coherent_zero ha hb hz ht n upper lower hδ₀
      hAnalytic hGlue hCoherent
  · exact jacobiRightError_removable_of_coherent_positive ha hb hp ht n upper lower hδ₀
      hAnalytic hGlue hCoherent

end
end PainleveOrthogonalSymplectic
