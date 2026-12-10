import PainleveOrthogonalSymplectic.JacobiRightErrorEndpoint
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Positive-shape right endpoint removability for the actual finite error. -/
open Filter Set Asymptotics
open scoped Topology Matrix Matrix.Norms.Operator
open private rightEndpoint_entry_le_norm from PainleveOrthogonalSymplectic.JacobiRightErrorEndpoint
namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 1200000

/-- The actual positive-shape Cauchy model is bounded on a right disk. -/
theorem exists_rightOriginCauchy_positive_bound {N : ℕ} (_hN : 0<N) {b : ℝ} (hb : 0<b) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ z : ℂ, ‖z-1‖<δ →
      jacobiRightCoordinate N z ∈ Complex.slitPlane →
      ‖rhOriginCauchy b 0 (jacobiRightCoordinate N z)‖≤C := by
  obtain ⟨C,hC,hBound⟩ := exists_norm_rhOriginCauchy_zero_le_of_pos hb
  have hCont : ContinuousAt (jacobiRightCoordinate N) 1 :=
    (analyticAt_const.mul analyticAt_jacobiConformalPhaseRight).continuousAt
  have hSmall : ∀ᶠ z in 𝓝 (1:ℂ), ‖jacobiRightCoordinate N z‖<1/2 :=
    hCont.norm.eventually (gt_mem_nhds (by simp : ‖jacobiRightCoordinate N 1‖<(1/2:ℝ)))
  obtain ⟨δ,hδ,hSmall⟩ := Metric.eventually_nhds_iff.mp hSmall
  exact ⟨δ,C,hδ,hC,fun z hz hξ => hBound _ hξ (hSmall (by simpa [dist_eq_norm] using hz)).le⟩

/-- Checked boundedness after right endpoint column cancellation for b>0. -/
theorem exists_jacobiFIK_positive_column_product_bound {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (hb0 : 0<b) (ht : 0<t) (n : ℕ)
    {D C : ℝ} (hD : 0≤D) (hC : 0≤C) :
    ∃ K>(0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z-1‖≤1/4 → ∀ d c : ℂ,
      ‖d‖≤D → ‖d⁻¹‖≤D → ‖c‖≤C →
      ‖jacobiFIKMatrix ha hb ht.le n z * rhDiagonal d d⁻¹ * rhUpper (-c)‖≤K := by
  obtain ⟨M,hM,hFirst⟩ := exists_jacobiFIK_firstColumn_bound ha hb ht.le n
  obtain ⟨G,hG,hY⟩ := exists_norm_jacobiFIKMatrix_le_of_pos_one ha hb hb0 ht n
  let K := M*D+(M*D*C+G*D)+1
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,fun z hz hzr d c hd hdi hc => ?_⟩
  have hSecond (i : Fin 2) : ‖jacobiFIKMatrix ha hb ht.le n z i 1‖≤G :=
    (rightEndpoint_entry_le_norm _ i 1).trans (hY z hz hzr)
  exact (rightEndpoint_norm_column_product _ d c hM.le hG.le hD hC (hFirst z hzr) hSecond hd hdi hc).trans
    (by dsimp [K]; linarith)

/-- Positive-shape counterpart of the exact error removability bridge. -/
theorem jacobiRightError_removable_positive {a b t : ℝ} (ha : -1<a) (hb : -1<b)
    (hb0 : 0<b) (ht : 0<t) (n : ℕ) (upper lower : Set ℂ)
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
  have hN : 0<n+1 := Nat.succ_pos n
  obtain ⟨δD,D,hδD,hD,hBalance⟩ := exists_jacobiRightEndpointBalance_unit_bound hN a b t
  obtain ⟨δC,C,hδC,hC,hCauchy⟩ := exists_rightOriginCauchy_positive_bound hN hb0
  obtain ⟨K,hK,hProduct⟩ := exists_jacobiFIK_positive_column_product_bound ha hb hb0 ht n hD.le hC.le
  have hHinv : ContinuousAt (fun z => (H z)⁻¹) 1 :=
    (continuousAt_matrix_inv (H 1) (by rw [Ring.inverse_eq_inv',hHdet]; exact continuousAt_inv₀ one_ne_zero)).comp hH.continuousAt
  let L := ‖(H 1)⁻¹‖+1
  have hL : 0<L := by dsimp [L]; positivity
  have hHBound : ∀ᶠ z in 𝓝 (1:ℂ), ‖(H z)⁻¹‖<L :=
    hHinv.norm.eventually (gt_mem_nhds (by dsimp [L]; linarith))
  have hCond : ∀ᶠ z in 𝓝 (1:ℂ), ‖z-1‖<δD ∧ ‖z-1‖<δC ∧ ‖(H z)⁻¹‖≤L ∧
      (z.im≠0 → jacobiRightCoordinate (n+1) z ∈ Complex.slitPlane) ∧
      (z.im≠0 → jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹ =
        rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹ *
          (jacobiFIKMatrix ha hb ht.le n z *
            rhDiagonal (jacobiRightEndpointBalance (n+1) a b t z) (jacobiRightEndpointBalance (n+1) a b t z)⁻¹ *
              rhUpper (-rhOriginCauchy b 0 (jacobiRightCoordinate (n+1) z))) * (H z)⁻¹) := by
    filter_upwards [Metric.ball_mem_nhds (1:ℂ) hδD,Metric.ball_mem_nhds (1:ℂ) hδC,
      hHBound,eventually_jacobiRightCoordinate_sides,hCancel] with z hzD hzC hzH hzSide hzCancel
    refine ⟨by simpa [Metric.mem_ball,dist_eq_norm] using hzD,
      by simpa [Metric.mem_ball,dist_eq_norm] using hzC,hzH.le,?_,hzCancel⟩
    intro hzIm
    rcases lt_or_gt_of_ne hzIm with hz | hz
    · exact Or.inr ((hzSide (n+1) hN).2 hz).ne
    · exact Or.inr ((hzSide (n+1) hN).1 hz).ne'
  obtain ⟨δG,hδG,hCond⟩ := Metric.eventually_nhds_iff.mp hCond
  let δ := min δ₀ (min δG (1/4))
  have hδ : 0<δ := lt_min hδ₀ (lt_min hδG (by norm_num))
  have hδLe : δ≤δ₀ := min_le_left _ _
  let Q := ‖rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹‖
  refine ⟨δ,hδ,hδLe,rightEndpoint_removable_of_nonreal_rpow_bound (b := 0) (C := Q*K*L) hδ (by norm_num)
    (hAnalytic.mono (sdiff_subset_sdiff_left (Metric.ball_subset_ball hδLe))) ?_⟩
  intro z hz hzIm
  have hzr : ‖z-1‖<δ := by simpa [Metric.mem_ball,dist_eq_norm] using hz.1
  have hGC := hCond (by rw [dist_eq_norm]; exact hzr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hOff : jacobiOffCut z := mem_jacobiOuterDomain_iff.mp (Or.inl hzIm)
  have hHalf : ‖z-1‖≤1/4 := (hzr.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hB := hBalance z hGC.1 hz.2
  have hCore := hProduct z hOff hHalf _ _ hB.1 hB.2 (hCauchy z hGC.2.1 (hGC.2.2.2.1 hzIm))
  simp only [Real.rpow_zero,mul_one]
  rw [hGlue z ⟨Metric.ball_subset_ball hδLe hz.1,hz.2⟩ hzIm,hGC.2.2.2.2 hzIm]
  calc
    _ ≤ (Q*K)*L :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hCore (norm_nonneg _))) hGC.2.2.1
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) hK.le))
    _ = Q*K*L := by ring


/-- The actual positive-shape right error is removable assuming only punctured
holomorphic gluing and the precise eventual opening/sector branch coherence. -/
theorem jacobiRightError_removable_of_coherent_positive {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (hb0 : 0<b) (ht : 0<t) (n : ℕ) (upper lower : Set ℂ)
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
  apply jacobiRightError_removable_positive ha hb hb0 ht n upper lower hδ₀ hHA hHdet hAnalytic hGlue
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

end
end PainleveOrthogonalSymplectic
