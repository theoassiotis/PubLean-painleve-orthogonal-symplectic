module

public import PainleveOrthogonalSymplectic.RHModelFromCircle
public import PainleveOrthogonalSymplectic.RHModelVanishing
import all PainleveOrthogonalSymplectic.RHModelFromCircle
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic

/-! Homogeneous model gluing on the clockwise matching circle. -/

open Filter Set
open scoped Classical Topology Matrix Matrix.Norms.Operator

open private trace_piecewise_at_circle norm_sub_one_le_of_firstTerm
  from PainleveOrthogonalSymplectic.RHModelFromCircle

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- Ordinary boundary data for a homogeneous clockwise matching-circle problem.
The exterior is of order at most `1/z` at infinity. -/
structure RHCircleHomogeneousErrorData (R : ℝ) (J inside outside : ℂ → RHMatrix) : Prop where
  inside_analytic : AnalyticOnNhd ℂ inside {z | ‖z‖ < R}
  outside_analytic : AnalyticOnNhd ℂ outside {z | R < ‖z‖}
  inside_continuous : ContinuousOn inside {z | ‖z‖ ≤ R}
  outside_continuous : ContinuousOn outside {z | R ≤ ‖z‖}
  jump : ∀ z : ℂ, ‖z‖ = R → outside z = inside z * J z
  infinity : ∃ T B : ℝ, 0 < T ∧ 0 < B ∧ ∀ z : ℂ, T ≤ ‖z‖ →
    ‖outside z‖ ≤ B / ‖z‖

/-- Scale the unit-circle homogeneous solution to a circle of positive
radius, preserving the orientation and first-order exterior decay. -/
theorem RHCircleHomogeneousErrorData.rescale {R : ℝ} {J inside outside : ℂ → RHMatrix}
    (h : RHCircleHomogeneousErrorData 1 J inside outside) (hR : 0 < R) :
    RHCircleHomogeneousErrorData R (fun z => J (z / (R : ℂ))) (fun z => inside (z / (R : ℂ)))
      (fun z => outside (z / (R : ℂ))) := by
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
  refine ⟨T * R, B * R, mul_pos hT hR, mul_pos hB hR, fun z hz => ?_⟩
  have hzT : T ≤ ‖scale z‖ := by rw [hn]; exact (le_div_iff₀ hR).mpr hz
  have hb' := hb (scale z) hzT
  rwa [hn, div_div_eq_mul_div] at hb'

/-- Re-express a unit-circle pullback as homogeneous data on the physical circle. -/
theorem RHCircleHomogeneousErrorData.rescale_physical {R : ℝ} {J inside outside : ℂ → RHMatrix}
    (h : RHCircleHomogeneousErrorData 1 (fun w => J ((R : ℂ) * w)) inside outside)
    (hR : 0 < R) :
    RHCircleHomogeneousErrorData R J (fun z => inside (z / (R : ℂ)))
      (fun z => outside (z / (R : ℂ))) := by
  have hR₀ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hJ : (fun z : ℂ => J ((R : ℂ) * (z / (R : ℂ)))) = J := by
    ext1 z
    rw [mul_comm, div_mul_cancel₀ _ hR₀]
  exact hJ ▸ h.rescale hR

/-- The homogeneous circle solution gives a homogeneous model solution.
The origin factor is analytic and may be singular. -/
theorem modelRHHomogeneous_of_matching_circle {a x R δ : ℝ}
    {Θ A J inside outside : ℂ → RHMatrix} {C₀ : RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hRδ : R < δ)
    (hΘ : ModelRH a 0 Θ C₀)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 δ))
    (hE : RHCircleHomogeneousErrorData R J inside outside)
    (hJ : ∀ z ∈ rhDomain, ‖z‖ = R → J z = rhQuotient (A z * rhOriginFactor a x z) (Θ z)) :
    ModelRHHomogeneous a x
      (rhModelCircleGlue R inside outside (fun z => A z * rhOriginFactor a x z) Θ) := by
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
    rcases lt_trichotomy ‖ξ‖ R with hi | hc | ho
    · obtain ⟨m, p, hm, hp, hj⟩ := rhOriginFactor_mul_left_trace_jump ha hx
        (hA ξ (hBall ξ hi.le)).continuousAt hξ
      have hlocal (b : Bool) {v : RHMatrix} (hv : rhTrace L j ξ b v) :
          rhTrace (rhModelCircleGlue R inside outside L Θ) j ξ b (inside ξ * v) := by
        have ht : Tendsto inside (𝓝[rhSide j ξ b] ξ) (𝓝 (inside ξ)) :=
          (hE.inside_analytic ξ hi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hn : ∀ᶠ z in 𝓝[rhSide j ξ b] ξ, ‖z‖ < R :=
          (show ∀ᶠ z in 𝓝 ξ, ‖z‖ < R from
            (isOpen_lt continuous_norm continuous_const).mem_nhds hi).filter_mono nhdsWithin_le_nhds
        apply (ht.mul hv).congr'
        filter_upwards [self_mem_nhdsWithin, hn] with z hz hnz
        exact (show rhModelCircleGlue R inside outside L Θ z = I z by
          rw [rhModelCircleGlue, ite_eq_left hz.1, ite_eq_left hnz]).symm
      exact ⟨inside ξ * m, inside ξ * p, hlocal false hm, hlocal true hp, by rw [hj, mul_assoc]⟩
    · obtain ⟨m, p, hm, hp, hj⟩ := rhOriginFactor_mul_left_trace_jump ha hx
        (hA ξ (hBall ξ hc.le)).continuousAt hξ
      obtain ⟨m', p', hm', hp', _⟩ := hΘ.jumps j ξ hξ
      have hI (b : Bool) {v : RHMatrix} (hv : rhTrace L j ξ b v) :
          Tendsto I (𝓝[rhSide j ξ b ∩ {z | ‖z‖ ≤ R}] ξ) (𝓝 (inside ξ * v)) :=
        Tendsto.mul ((hE.inside_continuous ξ hc.le).mono inter_subset_right)
          (hv.mono_left (nhdsWithin_mono ξ inter_subset_left))
      have hO (b : Bool) {v : RHMatrix} (hv : rhTrace Θ j ξ b v) :
          Tendsto O (𝓝[rhSide j ξ b ∩ {z | R ≤ ‖z‖}] ξ) (𝓝 (outside ξ * v)) :=
        Tendsto.mul ((hE.outside_continuous ξ hc.ge).mono inter_subset_right)
          (hv.mono_left (nhdsWithin_mono ξ inter_subset_left))
      refine ⟨inside ξ * m, inside ξ * p, ?_, ?_, by rw [hj, mul_assoc]⟩
      · exact trace_piecewise_at_circle hξ hR hc (hI false hm) (hO false hm') he
      · exact trace_piecewise_at_circle hξ hR hc (hI true hp) (hO true hp') he
    · obtain ⟨m, p, hm, hp, hj⟩ := hΘ.jumps j ξ hξ
      have hlocal (b : Bool) {v : RHMatrix} (hv : rhTrace Θ j ξ b v) :
          rhTrace (rhModelCircleGlue R inside outside L Θ) j ξ b (outside ξ * v) := by
        have ht : Tendsto outside (𝓝[rhSide j ξ b] ξ) (𝓝 (outside ξ)) :=
          (hE.outside_analytic ξ ho).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hn : ∀ᶠ z in 𝓝[rhSide j ξ b] ξ, R < ‖z‖ :=
          (show ∀ᶠ z in 𝓝 ξ, R < ‖z‖ from
            (isOpen_lt continuous_const continuous_norm).mem_nhds ho).filter_mono nhdsWithin_le_nhds
        apply (ht.mul hv).congr'
        filter_upwards [self_mem_nhdsWithin, hn] with z hz hnz
        exact (show rhModelCircleGlue R inside outside L Θ z = O z by
          rw [rhModelCircleGlue, ite_eq_left hz.1, ite_eq_right hnz.not_gt]).symm
      exact ⟨outside ξ * m, outside ξ * p, hlocal false hm, hlocal true hp, by rw [hj, mul_assoc]⟩
  · obtain ⟨T, B, _, hB, hOut⟩ := hE.infinity
    obtain ⟨T₀, B₀, _, hB₀, hTheta⟩ := hΘ.infinity
    let Q := max (max T T₀) (max R 1)
    have hOne : (1 : ℝ) ≤ Q := (le_max_right R 1).trans (le_max_right _ _)
    refine ⟨Q, B * (B₀ + ‖C₀‖ + 1), zero_lt_one.trans_le hOne, by positivity, ?_⟩
    intro z hz hzQ
    have hzR : R ≤ ‖z‖ := (le_max_left R 1).trans ((le_max_right _ _).trans hzQ)
    have hz1 : 1 ≤ ‖z‖ := hOne.trans hzQ
    have hzT : T ≤ ‖z‖ := (le_max_left T T₀).trans ((le_max_left _ _).trans hzQ)
    have hzT₀ : T₀ ≤ ‖z‖ := (le_max_right T T₀).trans ((le_max_left _ _).trans hzQ)
    have hM : ‖Θ z * rhInfinityNormalizer z‖ ≤ B₀ + ‖C₀‖ + 1 := by
      let M := Θ z * rhInfinityNormalizer z
      have h := norm_sub_one_le_of_firstTerm hz1 hB₀.le (hTheta z hz hzT₀)
      have hOneMatrix : ‖(1 : RHMatrix)‖ ≤ 1 := norm_one.le
      calc
        ‖M‖ = ‖(M - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖M - 1‖ + ‖(1 : RHMatrix)‖ := norm_add_le _ _
        _ ≤ (B₀ + ‖C₀‖) / ‖z‖ + 1 := add_le_add h hOneMatrix
        _ ≤ B₀ + ‖C₀‖ + 1 :=
          add_le_add (div_le_self (add_nonneg hB₀.le (norm_nonneg C₀)) hz1) le_rfl
    rw [rhModelCircleGlue, ite_eq_left hz, ite_eq_right (not_lt_of_ge hzR), mul_assoc]
    calc
      _ ≤ ‖outside z‖ * ‖Θ z * rhInfinityNormalizer z‖ := norm_mul_le _ _
      _ ≤ (B / ‖z‖) * (B₀ + ‖C₀‖ + 1) :=
        mul_le_mul (hOut z hzT) hM (norm_nonneg _) (by positivity)
      _ = (B * (B₀ + ‖C₀‖ + 1)) / ‖z‖ := div_mul_eq_mul_div _ _ _
  · refine ⟨R, fun z => inside z * A z, hR, ?_, ?_⟩
    · intro z hz
      have hz' : ‖z‖ < R := by simpa using hz
      exact (hE.inside_analytic z hz').mul (hA z (hBall z hz'.le))
    · intro z hz
      have hz' : ‖z‖ < R := by simpa using hz.2
      rw [rhModelCircleGlue, ite_eq_left hz.1, ite_eq_left hz', mul_assoc]

/-- The homogeneous matching-circle solution vanishes after gluing for
every positive time and every admissible shape. -/
theorem rhModelCircleGlue_eq_zero_of_matching_circle_homogeneous {a x R δ : ℝ}
    {Θ A J inside outside : ℂ → RHMatrix} {C₀ : RHMatrix}
    (ha : -1 < a) (hx : 0 < x) (hR : 0 < R) (hRδ : R < δ)
    (hΘ : ModelRH a 0 Θ C₀)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 δ))
    (hE : RHCircleHomogeneousErrorData R J inside outside)
    (hJ : ∀ z ∈ rhDomain, ‖z‖ = R → J z = rhQuotient (A z * rhOriginFactor a x z) (Θ z)) :
    rhModelCircleGlue R inside outside (fun z => A z * rhOriginFactor a x z) Θ = 0 :=
  (modelRHHomogeneous_of_matching_circle ha hx.le hR hRδ hΘ hA hE hJ).eq_zero ha hx

private theorem eq_zero_of_mul_right_det_eq_one {X M : RHMatrix} (hM : M.det = 1)
    (h : X * M = 0) : X = 0 := by
  have h' := congrArg (fun Q : RHMatrix => Q * M.adjugate) h
  simpa only [mul_assoc, Matrix.mul_adjugate, hM, one_smul, mul_one, zero_mul] using h'

/-- An ordinary homogeneous solution of the actual matching-circle problem
vanishes on both closed radial regions. Only the known local factor `A`
is required to have determinant one. -/
theorem RHCircleHomogeneousErrorData.eq_zero_of_matching_circle {a x R δ : ℝ}
    {Θ A J inside outside : ℂ → RHMatrix} {C₀ : RHMatrix}
    (hE : RHCircleHomogeneousErrorData R J inside outside)
    (ha : -1 < a) (hx : 0 < x) (hR : 0 < R) (hRδ : R < δ)
    (hΘ : ModelRH a 0 Θ C₀)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 δ))
    (hAdet : ∀ z ∈ Metric.ball 0 δ, (A z).det = 1)
    (hJ : ∀ z ∈ rhDomain, ‖z‖ = R → J z = rhQuotient (A z * rhOriginFactor a x z) (Θ z)) :
    EqOn inside 0 {z | ‖z‖ ≤ R} ∧ EqOn outside 0 {z | R ≤ ‖z‖} := by
  let U : Set ℂ := {z | ‖z‖ < R}
  let V : Set ℂ := {z | R < ‖z‖}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hZero (z : ℂ) : rhModelCircleGlue R inside outside (fun w => A w * rhOriginFactor a x w) Θ z = 0 :=
    congrFun (rhModelCircleGlue_eq_zero_of_matching_circle_homogeneous ha hx hR hRδ hΘ hA hE hJ) z
  have hi : EqOn inside 0 (U ∩ rhDomain) := by
    intro z hz
    have hzU : ‖z‖ < R := hz.1
    have hBall : z ∈ Metric.ball 0 δ := by simpa using hzU.trans hRδ
    have hLocal : (A z * rhOriginFactor a x z).det = 1 := by
      rw [Matrix.det_mul, hAdet z hBall, det_rhOriginFactor a x hz.2.1, mul_one]
    apply eq_zero_of_mul_right_det_eq_one hLocal
    simpa only [rhModelCircleGlue, ite_eq_left hz.2, ite_eq_left hzU] using hZero z
  have ho : EqOn outside 0 (V ∩ rhDomain) := by
    intro z hz
    have hzV : R < ‖z‖ := hz.1
    apply eq_zero_of_mul_right_det_eq_one (hΘ.det_eq_one hz.2)
    simpa only [rhModelCircleGlue, ite_eq_left hz.2, ite_eq_right hzV.not_gt] using hZero z
  have hClU : closure U = {z | ‖z‖ ≤ R} := by
    have hUb : U = Metric.ball 0 R := by ext z; simp [U, Metric.mem_ball, dist_zero_right]
    rw [hUb, closure_ball (0 : ℂ) hR.ne']
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  have hClV : closure V = {z | R ≤ ‖z‖} := by
    have hVb : V = (Metric.closedBall 0 R)ᶜ := by
      ext z
      simp [V, Metric.mem_closedBall, dist_zero_right]
    rw [hVb, closure_compl, interior_closedBall (0 : ℂ) hR.ne']
    ext z
    simp [Metric.mem_ball, dist_zero_right]
  refine ⟨hi.of_subset_closure hE.inside_continuous continuousOn_const ?_ ?_,
    ho.of_subset_closure hE.outside_continuous continuousOn_const ?_ ?_⟩
  · exact fun _ hz => (show ‖_‖ < R from hz.1).le
  · rw [← hClU]
    simpa only [closure_closure] using closure_mono (dense_rhDomain.open_subset_closure_inter hU)
  · exact fun _ hz => (show R < ‖_‖ from hz.1).le
  · rw [← hClV]
    simpa only [closure_closure] using closure_mono (dense_rhDomain.open_subset_closure_inter hV)

end PainleveOrthogonalSymplectic
