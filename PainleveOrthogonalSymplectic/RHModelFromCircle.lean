module

public import PainleveOrthogonalSymplectic.RHCircleGluing
public import PainleveOrthogonalSymplectic.RHOriginJump
public import PainleveOrthogonalSymplectic.RHRealTrace
import Mathlib.Tactic

/-! Gluing the interior and exterior factors of the small-time model.
The clockwise circle has the exterior as its positive side. -/

open Filter Set
open scoped Classical Topology Matrix Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic
noncomputable section

private theorem nhdsWithin_rhSide_neBot {j : Fin 3} {ξ : ℂ} (hξ : ξ ∈ rhRay j)
    (b : Bool) : (𝓝[rhSide j ξ b] ξ).NeBot := by
  obtain ⟨U, hU, hξU, hline⟩ := rhRay_local_line hξ
  let S : Set ℂ := if b then {w | w.im < 0} else {w | 0 < w.im}
  let F : ℂ → ℂ := fun w => ξ + rhRayDir j * w
  have hne : rhRayDir j ≠ 0 := Complex.exp_ne_zero _
  have hn : (𝓝[S] (0 : ℂ)).NeBot := by
    cases b
    · simpa [S] using nhdsWithin_upper_real_neBot 0
    · simpa [S] using nhdsWithin_lower_real_neBot 0
  have hF : Tendsto F (𝓝[S] (0 : ℂ)) (𝓝 ξ) := by
    have hcont : ContinuousAt F 0 := by dsimp [F]; fun_prop
    have h0 : F 0 = ξ := by simp [F]
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hside : Tendsto F (𝓝[S] (0 : ℂ)) (𝓝[rhSide j ξ b] ξ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hF, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hF.eventually (hU.mem_nhds hξU)] with w hw hwU
    have hdiv : (F w - ξ) / rhRayDir j = w := by
      dsimp [F]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
    have hstar : star (rhRayDir j) * (F w - ξ) = w := by
      change star (rhRayDir j) * (ξ + rhRayDir j * w - ξ) = w
      rw [add_sub_cancel_left, ← mul_assoc, mul_comm (star (rhRayDir j)), rhRayDir_mul_star, one_mul]
    have hwi : w.im ≠ 0 := by
      cases b
      · exact (show 0 < w.im from hw).ne'
      · exact (show w.im < 0 from hw).ne
    refine ⟨hline (F w) hwU (by rw [hdiv]; exact hwi), ?_⟩
    change 0 < (if b then -1 else 1) * (star (rhRayDir j) * (F w - ξ)).im
    rw [hstar]
    cases b <;> simpa [S] using hw
  exact hside.neBot

/-- At an intersection of a ray and the matching circle, the punctured arc
from each contour side is nontrivial. Positive radial projection preserves
the approach side. -/
theorem nhdsWithin_rhSide_circle_neBot {j : Fin 3} {ξ : ℂ} {R : ℝ}
    (hξ : ξ ∈ rhRay j) (hR : 0 < R) (hξR : ‖ξ‖ = R) (b : Bool) :
    (𝓝[rhSide j ξ b ∩ {z | ‖z‖ = R}] ξ).NeBot := by
  let : NeBot (𝓝[rhSide j ξ b] ξ) := nhdsWithin_rhSide_neBot hξ b
  let P : ℂ → ℂ := fun z => ((R / ‖z‖ : ℝ) : ℂ) * z
  have hξn : ‖ξ‖ ≠ 0 := hξR ▸ hR.ne'
  have hP : ContinuousAt P ξ := by
    apply (Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div continuous_norm.continuousAt hξn)).mul continuousAt_id
  have hPξ : P ξ = ξ := by simp [P, hξR, hR.ne']
  have hPT : Tendsto P (𝓝[rhSide j ξ b] ξ) (𝓝 ξ) := by
    have h' := hP.tendsto.mono_left (show 𝓝[rhSide j ξ b] ξ ≤ 𝓝 ξ from nhdsWithin_le_nhds)
    rwa [hPξ] at h'
  have ht : Tendsto P (𝓝[rhSide j ξ b] ξ) (𝓝[rhSide j ξ b ∩ {z | ‖z‖ = R}] ξ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hPT, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    let t := R / ‖z‖
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz.1.1
    have ht : 0 < t := div_pos hR hzn
    have hcoords : (star (rhRayDir j) * (P z - ξ)).im =
        t * (star (rhRayDir j) * (z - ξ)).im := by
      have hmul : star (rhRayDir j) * P z = (t : ℂ) * (star (rhRayDir j) * z) := by
        change star (rhRayDir j) * ((t : ℂ) * z) = _
        ring
      rw [mul_sub, mul_sub, hmul, Complex.sub_im, Complex.sub_im, rhRay_im_eq_zero hξ,
        sub_zero, sub_zero, Complex.mul_im]
      simp
    refine ⟨⟨rhDomain_mul_pos hz.1 ht, ?_⟩, ?_⟩
    · change 0 < (if b then -1 else 1) * (star (rhRayDir j) * (P z - ξ)).im
      rw [hcoords, mul_left_comm]
      exact mul_pos ht hz.2
    · change ‖(t : ℂ) * z‖ = R
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, show t = R / ‖z‖ from rfl,
        div_mul_cancel₀ _ hzn.ne']
  exact ht.neBot

/-- Ordinary boundary data for a clockwise matching-circle error problem.
The exterior coefficient is taken after normalization by the identity. -/
structure RHCircleErrorData (R : ℝ) (J inside outside : ℂ → RHMatrix) (C₁ : RHMatrix) : Prop where
  inside_analytic : AnalyticOnNhd ℂ inside {z | ‖z‖ < R}
  outside_analytic : AnalyticOnNhd ℂ outside {z | R < ‖z‖}
  inside_continuous : ContinuousOn inside {z | ‖z‖ ≤ R}
  outside_continuous : ContinuousOn outside {z | R ≤ ‖z‖}
  jump : ∀ z : ℂ, ‖z‖ = R → outside z = inside z * J z
  infinity : ∃ T B : ℝ, 0 < T ∧ 0 < B ∧ ∀ z : ℂ, T ≤ ‖z‖ →
    ‖outside z - 1 - z⁻¹ • C₁‖ ≤ B / ‖z‖ ^ 2

theorem RHCircleErrorData.outside_tendsto {R : ℝ} {J inside outside : ℂ → RHMatrix} {C₁ : RHMatrix}
    (h : RHCircleErrorData R J inside outside C₁) : Tendsto outside (cocompact ℂ) (𝓝 1) := by
  have hn := tendsto_norm_cocompact_atTop (E := ℂ)
  obtain ⟨T, B, _, _, hbound⟩ := h.infinity
  have hrem : Tendsto (fun z : ℂ => outside z - 1 - z⁻¹ • C₁) (cocompact ℂ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [hn.eventually (eventually_ge_atTop T)] with z hz
      exact hbound z hz
    · simpa only [div_eq_mul_inv, inv_pow, Pi.inv_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        (hn.inv_tendsto_atTop.pow 2).const_mul B
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α := ℂ))
  have hlim := (hrem.add (hinv.smul_const C₁)).add (tendsto_const_nhds (x := (1 : RHMatrix)))
  simp only [zero_smul, zero_add] at hlim
  exact hlim.congr (fun z => by abel)

/-- A determinant-one circle jump gives determinant one on its interior,
by scalar analytic gluing and Liouville's theorem. -/
theorem RHCircleErrorData.det_inside {R : ℝ} {J inside outside : ℂ → RHMatrix} {C₁ : RHMatrix}
    (h : RHCircleErrorData R J inside outside C₁) (hR : 0 < R)
    (hdet : ∀ z : ℂ, ‖z‖ = R → (J z).det = 1) {z : ℂ} (hz : ‖z‖ < R) :
    (inside z).det = 1 := by
  let f : ℂ → ℂ := fun z => if ‖z‖ < R then (inside z).det else (outside z).det
  have han : AnalyticOnNhd ℂ f (univ : Set ℂ) := by
    apply analyticOnNhd_ite_norm_lt_of_matching hR isOpen_univ
    · exact fun w hw => analyticAt_rhDet (h.inside_analytic w hw.2)
    · exact fun w hw => analyticAt_rhDet (h.outside_analytic w hw.2)
    · exact continuous_id.matrix_det.comp_continuousOn (h.inside_continuous.mono inter_subset_right)
    · exact continuous_id.matrix_det.comp_continuousOn (h.outside_continuous.mono inter_subset_right)
    · intro w _ hw
      rw [h.jump w hw, Matrix.det_mul, hdet w hw, mul_one]
  have hd : Differentiable ℂ f := fun w => (han w (mem_univ _)).differentiableAt
  have ht : Tendsto f (cocompact ℂ) (𝓝 1) := by
    have ht' := continuous_id.matrix_det.continuousAt.tendsto.comp h.outside_tendsto
    simp only [id_eq, Matrix.det_one] at ht'
    apply ht'.congr'
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with w hw
    exact (ite_eq_right (not_lt_of_ge hw)).symm
  have he := hd.eq_const_of_tendsto_cocompact ht
  simpa [f, hz] using congrFun he z

/-- Transfer the ordinary unit-circle solution to a circle of positive
radius. The change of variable multiplies its first coefficient by the radius. -/
theorem RHCircleErrorData.rescale {R : ℝ} {J inside outside : ℂ → RHMatrix} {C₁ : RHMatrix}
    (h : RHCircleErrorData 1 J inside outside C₁) (hR : 0 < R) :
    RHCircleErrorData R (fun z => J (z / (R : ℂ))) (fun z => inside (z / (R : ℂ)))
      (fun z => outside (z / (R : ℂ))) ((R : ℂ) • C₁) := by
  let scale : ℂ → ℂ := fun z => z / (R : ℂ)
  have hR₀ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ha (z : ℂ) : AnalyticAt ℂ scale z := analyticAt_id.div analyticAt_const hR₀
  have hc : Continuous scale := continuous_iff_continuousAt.mpr (fun z => (ha z).continuousAt)
  have hn (z : ℂ) : ‖scale z‖ = ‖z‖ / R := by
    change ‖z / (R : ℂ)‖ = _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hlt (z : ℂ) (hz : ‖z‖ < R) : ‖scale z‖ < 1 := by rw [hn]; exact (div_lt_one hR).mpr hz
  have hgt (z : ℂ) (hz : R < ‖z‖) : 1 < ‖scale z‖ := by rw [hn]; exact (one_lt_div hR).mpr hz
  have hle (z : ℂ) (hz : ‖z‖ ≤ R) : ‖scale z‖ ≤ 1 := by rw [hn]; exact (div_le_one hR).mpr hz
  have hge (z : ℂ) (hz : R ≤ ‖z‖) : 1 ≤ ‖scale z‖ := by rw [hn]; exact (one_le_div hR).mpr hz
  refine ⟨fun z hz => (h.inside_analytic _ (hlt z hz)).comp (ha z),
    fun z hz => (h.outside_analytic _ (hgt z hz)).comp (ha z),
    h.inside_continuous.comp hc.continuousOn hle, h.outside_continuous.comp hc.continuousOn hge,
    fun z hz => h.jump _ ((hle z hz.le).antisymm (hge z hz.ge)), ?_⟩
  obtain ⟨T, B, hT, hB, hb⟩ := h.infinity
  refine ⟨T * R, B * R ^ 2, mul_pos hT hR, by positivity, fun z hz => ?_⟩
  have hzT : T ≤ ‖scale z‖ := by rw [hn]; exact (le_div_iff₀ hR).mpr hz
  have hb' := hb (scale z) hzT
  have hInv : (scale z)⁻¹ • C₁ = z⁻¹ • ((R : ℂ) • C₁) := by
    change (z / (R : ℂ))⁻¹ • C₁ = _
    rw [inv_div, smul_smul, div_eq_mul_inv, mul_comm]
  rw [hInv, hn, div_pow, div_div_eq_mul_div] at hb'
  exact hb'

private theorem trace_piecewise_at_circle {j : Fin 3} {ξ : ℂ} {R : ℝ} {b : Bool}
    {I O : ℂ → RHMatrix} {m n : RHMatrix} (hξ : ξ ∈ rhRay j) (hR : 0 < R) (hξR : ‖ξ‖ = R)
    (hI : Tendsto I (𝓝[rhSide j ξ b ∩ {z | ‖z‖ ≤ R}] ξ) (𝓝 m))
    (hO : Tendsto O (𝓝[rhSide j ξ b ∩ {z | R ≤ ‖z‖}] ξ) (𝓝 n))
    (hEq : ∀ z ∈ rhDomain, ‖z‖ = R → I z = O z) :
    rhTrace (fun z => if z ∈ rhDomain then (if ‖z‖ < R then I z else O z) else 0) j ξ b m := by
  have he : m = n := by
    let l := 𝓝[rhSide j ξ b ∩ {z : ℂ | ‖z‖ = R}] ξ
    let : NeBot l := nhdsWithin_rhSide_circle_neBot hξ hR hξR b
    have hm := hI.mono_left (show l ≤ _ from nhdsWithin_mono ξ (fun w hw => ⟨hw.1, hw.2.le⟩))
    have hn := hO.mono_left (show l ≤ _ from nhdsWithin_mono ξ (fun w hw => ⟨hw.1, hw.2.ge⟩))
    apply tendsto_nhds_unique hm
    apply hn.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hEq w hw.1.1 hw.2).symm
  let S := rhSide j ξ b
  let L : Set ℂ := {z | ‖z‖ < R}
  let U : Set ℂ := {z | R ≤ ‖z‖}
  have hs : S ∩ L ∪ S ∩ U = S := by
    ext z
    simp only [mem_union, mem_inter_iff, ← and_or_left]
    exact and_iff_left_of_imp (fun _ => lt_or_ge ‖z‖ R)
  change Tendsto _ (𝓝[S] ξ) (𝓝 m)
  rw [← hs, nhdsWithin_union]
  apply Tendsto.sup
  · apply (hI.mono_left (nhdsWithin_mono ξ (fun w hw => ⟨hw.1, (show ‖w‖ < R from hw.2).le⟩))).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [ite_eq_left hw.1.1, ite_eq_left (show ‖w‖ < R from hw.2)]
  · rw [he]
    apply hO.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [ite_eq_left hw.1.1, ite_eq_right (not_lt_of_ge hw.2)]

private theorem norm_sub_one_le_of_firstTerm {M C : RHMatrix} {z : ℂ} {B : ℝ}
    (hz : 1 ≤ ‖z‖) (hB : 0 ≤ B) (h : ‖M - 1 - z⁻¹ • C‖ ≤ B / ‖z‖ ^ 2) :
    ‖M - 1‖ ≤ (B + ‖C‖) / ‖z‖ := by
  have hpos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hden : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
  calc
    _ = ‖(M - 1 - z⁻¹ • C) + z⁻¹ • C‖ := by rw [sub_add_cancel]
    _ ≤ ‖(M - 1 - z⁻¹ • C)‖ + ‖z⁻¹ • C‖ := norm_add_le _ _
    _ ≤ B / ‖z‖ + ‖C‖ / ‖z‖ := by
      exact add_le_add (h.trans (div_le_div_of_nonneg_left hB hpos hden)) (by
        rw [norm_smul, norm_inv, div_eq_mul_inv, mul_comm])
    _ = _ := (add_div _ _ _).symm

/-- Multiplying normalized exterior factors adds their first coefficients
and retains a uniform inverse-square remainder. -/
theorem norm_firstTerm_mul_le {L M C D : RHMatrix} {z : ℂ} {B E : ℝ}
    (hz : 1 ≤ ‖z‖) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hL : ‖L - 1 - z⁻¹ • C‖ ≤ B / ‖z‖ ^ 2) (hM : ‖M - 1 - z⁻¹ • D‖ ≤ E / ‖z‖ ^ 2) :
    ‖L * M - 1 - z⁻¹ • (C + D)‖ ≤ (B + E + (B + ‖C‖) * (E + ‖D‖)) / ‖z‖ ^ 2 := by
  have hdecomp : L * M - 1 - z⁻¹ • (C + D) =
      (L - 1 - z⁻¹ • C) + (M - 1 - z⁻¹ • D) + (L - 1) * (M - 1) := by
    rw [smul_add]
    noncomm_ring
  rw [hdecomp]
  calc
    _ ≤ ‖L - 1 - z⁻¹ • C‖ + ‖M - 1 - z⁻¹ • D‖ + (‖L - 1‖ * ‖M - 1‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul_le _ _))
    _ ≤ B / ‖z‖ ^ 2 + E / ‖z‖ ^ 2 + ((B + ‖C‖) / ‖z‖) * ((E + ‖D‖) / ‖z‖) :=
      add_le_add (add_le_add hL hM) (mul_le_mul_of_nonneg
        (norm_sub_one_le_of_firstTerm hz hB hL) (norm_sub_one_le_of_firstTerm hz hE hM)
        (norm_nonneg _) (by positivity))
    _ = _ := by rw [div_mul_div_comm, ← pow_two, ← add_div, ← add_div]

/-- The model is obtained by using the local factor inside the matching
circle and the zero-time solution outside it, both multiplied from the left. -/
def rhModelCircleGlue (R : ℝ) (inside outside L Θ : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  if z ∈ rhDomain then (if ‖z‖ < R then inside z * L z else outside z * Θ z) else 0

/-- Reconstruct RHP 2.1 from the normalized exterior and an ordinary solution
of the circle error problem. The matching trace equality also proves all
three ray jumps at the circle-ray intersection points. -/
theorem modelRH_of_matching_circle {a x R δ : ℝ}
    {Θ A J inside outside : ℂ → RHMatrix} {C₀ C₁ : RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hRδ : R < δ)
    (hΘ : ModelRH a 0 Θ C₀)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 δ))
    (hAdet : ∀ z ∈ Metric.ball 0 δ, (A z).det = 1)
    (hE : RHCircleErrorData R J inside outside C₁)
    (hJdet : ∀ z : ℂ, ‖z‖ = R → (J z).det = 1)
    (hJ : ∀ z ∈ rhDomain, ‖z‖ = R → J z = rhQuotient (A z * rhOriginFactor a x z) (Θ z)) :
    ModelRH a x (rhModelCircleGlue R inside outside (fun z => A z * rhOriginFactor a x z) Θ) (C₁ + C₀) := by
  let L : ℂ → RHMatrix := fun z => A z * rhOriginFactor a x z
  let I : ℂ → RHMatrix := fun z => inside z * L z
  let O : ℂ → RHMatrix := fun z => outside z * Θ z
  have hBall (z : ℂ) (hz : ‖z‖ ≤ R) : z ∈ Metric.ball 0 δ := by
    simpa [Metric.mem_ball, dist_zero_right] using hz.trans_lt hRδ
  have hL (z : ℂ) (hz : z ∈ rhDomain) (hzR : ‖z‖ ≤ R) : AnalyticAt ℂ L z :=
    (hA z (hBall z hzR)).mul (analyticOnNhd_rhOriginFactor ha hx z hz)
  have he (z : ℂ) (hz : z ∈ rhDomain) (hzR : ‖z‖ = R) : I z = O z := by
    change inside z * L z = outside z * Θ z
    rw [hE.jump z hzR, hJ z hz hzR, rhQuotient]
    change inside z * L z = inside z * (L z * (Θ z).adjugate) * Θ z
    simp only [mul_assoc, Matrix.adjugate_mul, hΘ.det_eq_one hz, one_smul, mul_one]
  have hGlue : AnalyticOnNhd ℂ (fun z => if ‖z‖ < R then I z else O z) rhDomain := by
    apply analyticOnNhd_ite_norm_lt_of_matching hR isOpen_rhDomain
    · exact fun z hz => (hE.inside_analytic z hz.2).mul (hL z hz.1 (show ‖z‖ < R from hz.2).le)
    · exact fun z hz => (hE.outside_analytic z hz.2).mul (hΘ.analytic z hz.1)
    · apply (hE.inside_continuous.mono inter_subset_right).mul
      exact fun z hz => (hL z hz.1 hz.2).continuousAt.continuousWithinAt
    · exact (hE.outside_continuous.mono inter_subset_right).mul (hΘ.analytic.continuousOn.mono inter_subset_left)
    · exact he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply (hGlue z hz).congr
    filter_upwards [isOpen_rhDomain.mem_nhds hz] with w hw
    exact (ite_eq_left hw).symm
  · intro z hz
    exact ite_eq_right hz
  · intro j ξ hξ
    have hI (b : Bool) {m : RHMatrix} (hm : rhTrace L j ξ b m) (hr : ‖ξ‖ ≤ R) :
        Tendsto I (𝓝[rhSide j ξ b ∩ {z | ‖z‖ ≤ R}] ξ) (𝓝 (inside ξ * m)) :=
      Tendsto.mul ((hE.inside_continuous ξ hr).mono inter_subset_right)
        (hm.mono_left (nhdsWithin_mono ξ inter_subset_left))
    have hO (b : Bool) {m : RHMatrix} (hm : rhTrace Θ j ξ b m) (hr : R ≤ ‖ξ‖) :
        Tendsto O (𝓝[rhSide j ξ b ∩ {z | R ≤ ‖z‖}] ξ) (𝓝 (outside ξ * m)) :=
      Tendsto.mul ((hE.outside_continuous ξ hr).mono inter_subset_right)
        (hm.mono_left (nhdsWithin_mono ξ inter_subset_left))
    rcases lt_trichotomy ‖ξ‖ R with hi | hc | ho
    · obtain ⟨m, p, hm, hp, hj⟩ := rhOriginFactor_mul_left_trace_jump ha hx
        (hA ξ (hBall ξ hi.le)).continuousAt hξ
      have hlocal (b : Bool) {v : RHMatrix} (hv : rhTrace L j ξ b v) :
          rhTrace (rhModelCircleGlue R inside outside L Θ) j ξ b (inside ξ * v) := by
        have hn : ∀ᶠ z in 𝓝[rhSide j ξ b] ξ, ‖z‖ < R :=
          (show ∀ᶠ z in 𝓝 ξ, ‖z‖ < R from
            (isOpen_lt continuous_norm continuous_const).mem_nhds hi).filter_mono nhdsWithin_le_nhds
        have hfilter : 𝓝[rhSide j ξ b] ξ ≤ 𝓝[rhSide j ξ b ∩ {z | ‖z‖ ≤ R}] ξ :=
          le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
            filter_upwards [self_mem_nhdsWithin, hn] with z hz hnz
            exact ⟨hz, hnz.le⟩))
        apply ((hI b hv hi.le).mono_left hfilter).congr'
        filter_upwards [self_mem_nhdsWithin, hn] with z hz hnz
        exact (show rhModelCircleGlue R inside outside L Θ z = I z by
          rw [rhModelCircleGlue, ite_eq_left hz.1, ite_eq_left hnz]).symm
      exact ⟨inside ξ * m, inside ξ * p, hlocal false hm, hlocal true hp, by rw [hj, mul_assoc]⟩
    · obtain ⟨m, p, hm, hp, hj⟩ := rhOriginFactor_mul_left_trace_jump ha hx
        (hA ξ (hBall ξ hc.le)).continuousAt hξ
      obtain ⟨m', p', hm', hp', _⟩ := hΘ.jumps j ξ hξ
      refine ⟨inside ξ * m, inside ξ * p, ?_, ?_, by rw [hj, mul_assoc]⟩
      · exact trace_piecewise_at_circle hξ hR hc (hI false hm hc.le) (hO false hm' hc.ge) he
      · exact trace_piecewise_at_circle hξ hR hc (hI true hp hc.le) (hO true hp' hc.ge) he
    · obtain ⟨m, p, hm, hp, hj⟩ := hΘ.jumps j ξ hξ
      have hlocal (b : Bool) {v : RHMatrix} (hv : rhTrace Θ j ξ b v) :
          rhTrace (rhModelCircleGlue R inside outside L Θ) j ξ b (outside ξ * v) := by
        have hn : ∀ᶠ z in 𝓝[rhSide j ξ b] ξ, R < ‖z‖ :=
          (show ∀ᶠ z in 𝓝 ξ, R < ‖z‖ from
            (isOpen_lt continuous_const continuous_norm).mem_nhds ho).filter_mono nhdsWithin_le_nhds
        have hfilter : 𝓝[rhSide j ξ b] ξ ≤ 𝓝[rhSide j ξ b ∩ {z | R ≤ ‖z‖}] ξ :=
          le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
            filter_upwards [self_mem_nhdsWithin, hn] with z hz hnz
            exact ⟨hz, hnz.le⟩))
        apply ((hO b hv ho.le).mono_left hfilter).congr'
        filter_upwards [self_mem_nhdsWithin, hn] with z hz hnz
        exact (show rhModelCircleGlue R inside outside L Θ z = O z by
          rw [rhModelCircleGlue, ite_eq_left hz.1, ite_eq_right hnz.not_gt]).symm
      exact ⟨outside ξ * m, outside ξ * p, hlocal false hm, hlocal true hp, by rw [hj, mul_assoc]⟩
  · obtain ⟨T, B, _, hB, hb⟩ := hE.infinity
    obtain ⟨T', B', _, hB', hb'⟩ := hΘ.infinity
    let Q := max (max T T') (max R 1)
    refine ⟨Q, B + B' + (B + ‖C₁‖) * (B' + ‖C₀‖), ?_, by positivity, fun z hz hzQ => ?_⟩
    · exact zero_lt_one.trans_le ((le_max_right R 1).trans (le_max_right _ _))
    have hzR : R ≤ ‖z‖ := (le_max_left R 1).trans ((le_max_right _ _).trans hzQ)
    have hz1 : 1 ≤ ‖z‖ := (le_max_right R 1).trans ((le_max_right _ _).trans hzQ)
    have hzT : T ≤ ‖z‖ := (le_max_left T T').trans ((le_max_left _ _).trans hzQ)
    have hzT' : T' ≤ ‖z‖ := (le_max_right T T').trans ((le_max_left _ _).trans hzQ)
    rw [rhModelCircleGlue, ite_eq_left hz, ite_eq_right (not_lt_of_ge hzR), mul_assoc]
    exact norm_firstTerm_mul_le hz1 hB.le hB'.le (hb z hzT) (hb' z hz hzT')
  · refine ⟨R, fun z => inside z * A z, hR, ?_, ?_, ?_⟩
    · intro z hz
      have hz' : ‖z‖ < R := by simpa using hz
      exact (hE.inside_analytic z hz').mul (hA z (hBall z hz'.le))
    · intro z hz
      have hz' : ‖z‖ < R := by simpa using hz
      rw [Matrix.det_mul, hE.det_inside hR hJdet hz', hAdet z (hBall z hz'.le), mul_one]
    · intro z hz
      have hz' : ‖z‖ < R := by simpa using hz.2
      rw [rhModelCircleGlue, ite_eq_left hz.1, ite_eq_left hz', mul_assoc]

end
end PainleveOrthogonalSymplectic
