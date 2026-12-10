module

public import PainleveOrthogonalSymplectic.RHOriginParameter
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The origin Cauchy factor at fixed positive time, uniformly through approaches to the cut. -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The positive-time density vanishes at the hard endpoint, for every real power. -/
theorem tendsto_rhOriginPositiveDensity_zero_right (s : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (rhOriginPositiveDensity s x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s) (2 * x) (by positivity)).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have h' : Tendsto (fun v : ℝ => v ^ s * Real.exp (-(2 * x / v))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with v hv
    change (v⁻¹) ^ (-s) * Real.exp (-(2 * x) * v⁻¹) = _
    have hv₀ : 0 ≤ v := (show 0 < v from hv).le
    rw [Real.inv_rpow hv₀, Real.rpow_neg hv₀, inv_inv, div_eq_mul_inv, neg_mul]
  have he : Tendsto (fun v : ℝ => Real.exp (-v)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous (fun v : ℝ => Real.exp (-v)) := Real.continuous_exp.comp continuous_neg
    simpa only [neg_zero, Real.exp_zero] using
      ((hc.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have heq : (fun v : ℝ => (v ^ s * Real.exp (-(2 * x / v))) * Real.exp (-v)) =
      rhOriginPositiveDensity s x := by
    funext v
    simp only [rhOriginPositiveDensity, sub_eq_add_neg, Real.exp_add]
    ring
  simpa only [heq, zero_mul] using h'.mul he

private theorem hasDerivAt_rhOriginFlatDensity (s x : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (rhOriginPositiveDensity s x)
      (s * rhOriginPositiveDensity (s - 1) x v - rhOriginPositiveDensity s x v +
        2 * x * rhOriginPositiveDensity (s - 2) x v) v := by
  have hi : HasDerivAt (fun y : ℝ => -(2 * x / y)) (2 * x / v ^ 2) v := by
    have h : HasDerivAt (fun y : ℝ => -(2 * x) * y⁻¹) (-(2 * x) * -(v ^ 2)⁻¹) v :=
      (hasDerivAt_inv hv.ne').const_mul (-(2 * x))
    have hf : (fun y : ℝ => -(2 * x) * y⁻¹) = fun y => -(2 * x / y) := by
      funext y
      rw [div_eq_mul_inv, neg_mul]
    have hd : -(2 * x) * -(v ^ 2)⁻¹ = 2 * x / v ^ 2 := by
      rw [div_eq_mul_inv, neg_mul_neg]
    rwa [hf, hd] at h
  have hE : HasDerivAt (fun y : ℝ => -y - 2 * x / y) (-1 + 2 * x / v ^ 2) v := by
    simpa only [sub_eq_add_neg] using (hasDerivAt_neg' v).fun_add hi
  have hr : HasDerivAt (fun y : ℝ => y ^ s) (s * v ^ (s - 1)) v :=
    Real.hasDerivAt_rpow_const (Or.inl hv.ne')
  convert hr.fun_mul hE.exp using 1
  · rfl
  · unfold rhOriginPositiveDensity
    rw [Real.rpow_sub hv s 2, Real.rpow_ofNat]
    ring

private theorem exists_rhOriginFlatDensity_norm_le (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ B > (0 : ℝ), ∀ v ∈ Ioc 0 1, ‖rhOriginPositiveDensity s x v‖ ≤ B := by
  have h := (Metric.tendsto_nhds.mp (tendsto_rhOriginPositiveDensity_zero_right s hx)) 1 zero_lt_one
  have h₀ : ∀ᶠ v : ℝ in 𝓝 (0 : ℝ), v ∈ Ioi (0 : ℝ) → dist (rhOriginPositiveDensity s x v) 0 < 1 :=
    eventually_nhdsWithin_iff.mp h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h₀
  let b := min (δ / 2) 1
  have hb : 0 < b := lt_min (half_pos hδ) zero_lt_one
  have hbδ : b < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hc : ContinuousOn (rhOriginPositiveDensity s x) (Icc b 1) := fun v hv =>
    (hasDerivAt_rhOriginFlatDensity s x (hb.trans_le hv.1)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), fun v hv => ?_⟩
  by_cases hJoin : b ≤ v
  · exact (hM _ ⟨v, ⟨hJoin, hv.2⟩, rfl⟩).trans (le_max_left _ _)
  · have hvb : v ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hv.1.le]
      exact (lt_of_not_ge hJoin).trans hbδ
    have hV := hball hvb (show v ∈ Ioi (0 : ℝ) from hv.1)
    rw [dist_zero_right] at hV
    exact hV.le.trans (le_max_right _ _)

private theorem exists_rhOriginFlatDensity_local_bounds (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ B > (0 : ℝ), ∃ L > (0 : ℝ),
      (∀ v ∈ Ioc 0 1, ‖rhOriginPositiveDensity s x v‖ ≤ B) ∧
      ∀ v ∈ Ioc 0 1, ‖s * rhOriginPositiveDensity (s - 1) x v - rhOriginPositiveDensity s x v +
        2 * x * rhOriginPositiveDensity (s - 2) x v‖ ≤ L := by
  obtain ⟨B, hB, hv⟩ := exists_rhOriginFlatDensity_norm_le s hx
  obtain ⟨B₁, hB₁, hv₁⟩ := exists_rhOriginFlatDensity_norm_le (s - 1) hx
  obtain ⟨B₂, hB₂, hv₂⟩ := exists_rhOriginFlatDensity_norm_le (s - 2) hx
  refine ⟨B, hB, ‖s‖ * B₁ + B + 2 * x * B₂, by positivity, hv, fun v h => ?_⟩
  calc
    _ ≤ ‖s * rhOriginPositiveDensity (s - 1) x v - rhOriginPositiveDensity s x v‖ +
          ‖2 * x * rhOriginPositiveDensity (s - 2) x v‖ := norm_add_le _ _
    _ ≤ (‖s‖ * B₁ + B) + 2 * x * B₂ := by
      rw [norm_mul (2 * x), Real.norm_of_nonneg (mul_nonneg zero_le_two hx.le)]
      apply add_le_add _ (mul_le_mul_of_nonneg_left (hv₂ v h) (by positivity))
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hv₁ v h) (norm_nonneg _)) (hv v h)

private theorem rhOriginFlatDensity_nonneg (s x : ℝ) {v : ℝ} (hv : 0 < v) :
    0 ≤ rhOriginPositiveDensity s x v :=
  mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _)

private theorem rhOriginFlatDensity_eq_mul_lower (s x : ℝ) {v : ℝ} (hv : 0 < v) :
    rhOriginPositiveDensity s x v = v * rhOriginPositiveDensity (s - 1) x v := by
  simp only [rhOriginPositiveDensity, Real.rpow_sub_one hv.ne']
  field_simp

private def flatOriginResolvent (s x : ℝ) (z : ℂ) (v : ℝ) : ℂ :=
  (rhOriginPositiveDensity s x v : ℂ) / ((v : ℂ) + z)

private theorem norm_flatOriginResolvent_le (s x : ℝ) {v c : ℝ} (hv : 0 < v)
    {z : ℂ} (hd : 0 < ‖(v : ℂ) + z‖) (hRatio : v ≤ c * ‖(v : ℂ) + z‖) :
    ‖flatOriginResolvent s x z v‖ ≤ c * rhOriginPositiveDensity (s - 1) x v := by
  rw [flatOriginResolvent, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (rhOriginFlatDensity_nonneg s x hv), rhOriginFlatDensity_eq_mul_lower s x hv,
    div_le_iff₀ hd]
  calc
    _ ≤ (c * ‖(v : ℂ) + z‖) * rhOriginPositiveDensity (s - 1) x v :=
      mul_le_mul_of_nonneg_right hRatio (rhOriginFlatDensity_nonneg (s - 1) x hv)
    _ = _ := by ring

private theorem le_norm_of_nonneg_re {v : ℝ} (hv : 0 < v) {z : ℂ} (hRe : 0 ≤ z.re) :
    v ≤ ‖(v : ℂ) + z‖ := by
  have h := Complex.abs_re_le_norm ((v : ℂ) + z)
  rw [Complex.add_re, Complex.ofReal_re, abs_of_nonneg (add_nonneg hv.le hRe)] at h
  linarith

private theorem abs_im_le_norm_ofReal_add (z : ℂ) (v : ℝ) :
    |z.im| ≤ ‖(v : ℂ) + z‖ := by
  simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using Complex.abs_im_le_norm ((v : ℂ) + z)

private theorem integrableOn_flatOriginResolvent (s : ℝ) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (flatOriginResolvent s x z) (Ioi 0) := by
  have hm : AEStronglyMeasurable (flatOriginResolvent s x z) (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.comp (measurable_rhOriginPositiveDensity s x)).div
      (Complex.continuous_ofReal.measurable.add_const z)
  by_cases hRe : 0 ≤ z.re
  · refine (integrableOn_rhOriginPositiveDensity_of_pos (s - 1) hx).mono' hm ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv₀ : 0 < v := hv
    have hd := le_norm_of_nonneg_re hv₀ hRe
    simpa only [one_mul] using norm_flatOriginResolvent_le s x hv₀ (hv₀.trans_le hd)
      (by simpa only [one_mul] using hd : v ≤ 1 * ‖(v : ℂ) + z‖)
  · have him := (Complex.mem_slitPlane_iff.mp hz).resolve_left (lt_of_not_ge hRe).not_gt
    refine ((integrableOn_rhOriginPositiveDensity_of_pos s hx).div_const |z.im|).mono' hm ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    rw [flatOriginResolvent, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (rhOriginFlatDensity_nonneg s x hv)]
    exact div_le_div_of_nonneg_left (rhOriginFlatDensity_nonneg s x hv) (abs_pos.mpr him)
      (abs_im_le_norm_ofReal_add z v)

private theorem norm_flatOriginResolvent_integral_le (s : ℝ) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Ioi 0)
    {c : ℝ} (hc : 0 ≤ c) (hRatio : ∀ v ∈ S, v ≤ c * ‖(v : ℂ) + z‖) :
    ‖∫ v : ℝ in S, flatOriginResolvent s x z v‖ ≤
      c * ∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (s - 1) x v := by
  have hL := integrableOn_rhOriginPositiveDensity_of_pos (s - 1) hx
  have hi := (integrableOn_flatOriginResolvent s hx hz).mono_set hsub
  have hLS : IntegrableOn (fun v : ℝ => c * rhOriginPositiveDensity (s - 1) x v) S :=
    (hL.mono_set hsub).const_mul c
  calc
    _ ≤ ∫ v in S, ‖flatOriginResolvent s x z v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in S, c * rhOriginPositiveDensity (s - 1) x v := by
      refine setIntegral_mono_on hi.norm hLS hS fun v hv => ?_
      have hv₀ : 0 < v := hsub hv
      have hd : 0 < ‖(v : ℂ) + z‖ := by
        rcases Complex.mem_slitPlane_iff.mp hz with hRe | hIm
        · exact hv₀.trans_le (le_norm_of_nonneg_re hv₀ hRe.le)
        · exact (abs_pos.mpr hIm).trans_le (abs_im_le_norm_ofReal_add z v)
      exact norm_flatOriginResolvent_le s x hv₀ hd (hRatio v hv)
    _ = c * ∫ v in S, rhOriginPositiveDensity (s - 1) x v := integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply setIntegral_mono_set hL _ (Eventually.of_forall fun _ hv => hsub hv)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      exact rhOriginFlatDensity_nonneg (s - 1) x hv

private theorem continuous_inv_shift {z : ℂ} (him : z.im ≠ 0) :
    Continuous (fun v : ℝ => ((v : ℂ) + z)⁻¹) :=
  (Complex.continuous_ofReal.add continuous_const).inv₀ fun v =>
    Complex.slitPlane_ne_zero (Or.inr (by simpa using him))

private theorem norm_flatResolvent_integral_const_le {z : ℂ} (him : z.im ≠ 0) {r : ℝ}
    (hr : 0 < r) (hre : r = -z.re) :
    ‖∫ v : ℝ in Ioc (r / 2) (3 * r / 2), ((v : ℂ) + z)⁻¹‖ ≤ 2 * Real.pi := by
  let p := r / 2
  let q := 3 * r / 2
  have hpq : p ≤ q := by dsimp only [p, q]; linarith
  have hs (v : ℝ) : ((v : ℂ) + z) ∈ Complex.slitPlane := Or.inr (by simpa using him)
  have hd (v : ℝ) : HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + z)) ((v : ℂ) + z)⁻¹ v :=
    ((Complex.hasDerivAt_log (hs v)).comp_add_const (v : ℂ) z).comp_ofReal
  have he : (∫ v : ℝ in Ioc p q, ((v : ℂ) + z)⁻¹) =
      Complex.log ((q : ℂ) + z) - Complex.log ((p : ℂ) + z) := by
    rw [← intervalIntegral.integral_of_le hpq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
      (fun v _ => (hd v).continuousAt.continuousWithinAt) (fun v _ => hd v)
      ((continuous_inv_shift him).intervalIntegrable _ _)
  let P := (p : ℂ) + z
  let Q := (q : ℂ) + z
  have hn : ‖Q‖ = ‖P‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp only [P, Q, p, q, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_add, hre]
    ring
  change ‖∫ v : ℝ in Ioc p q, ((v : ℂ) + z)⁻¹‖ ≤ _
  rw [he]
  change ‖Complex.log Q - Complex.log P‖ ≤ _
  have hdiff : Complex.log Q - Complex.log P = ((Q.arg - P.arg : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log, Complex.log, hn, Complex.ofReal_sub]
    ring
  rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg Q, Complex.arg_le_pi P],
    by linarith [Complex.arg_le_pi Q, Complex.neg_pi_lt_arg P]⟩

private theorem norm_flatOriginResolvent_integral_middle_le (s : ℝ) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (him : z.im ≠ 0) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (hre : r = -z.re)
    {L B : ℝ} (hL : 0 ≤ L)
    (hval : ∀ v ∈ Ioc 0 1, ‖rhOriginPositiveDensity s x v‖ ≤ B)
    (hdiff : ∀ v ∈ Ioc 0 1, ‖s * rhOriginPositiveDensity (s - 1) x v - rhOriginPositiveDensity s x v +
      2 * x * rhOriginPositiveDensity (s - 2) x v‖ ≤ L) :
    ‖∫ v : ℝ in Ioc (r / 2) (3 * r / 2), flatOriginResolvent s x z v‖ ≤ L + 2 * Real.pi * B := by
  let S := Ioc (r / 2) (3 * r / 2)
  let W := rhOriginPositiveDensity s x
  let F := flatOriginResolvent s x z
  let V (v : ℝ) := ((v : ℂ) + z)⁻¹
  let D (v : ℝ) := (((W v - W r : ℝ)) : ℂ) / ((v : ℂ) + z)
  have hpos : ∀ v ∈ Icc (r / 2) (3 * r / 2), v ∈ Ioc (0 : ℝ) 1 := fun v hv =>
    ⟨(half_pos hr).trans_le hv.1, by linarith [hv.2]⟩
  have hrMem : r ∈ Icc (r / 2) (3 * r / 2) := ⟨by linarith, by linarith⟩
  have hF : IntegrableOn F S :=
    (integrableOn_flatOriginResolvent s hx (Or.inr him)).mono_set (fun v hv => (half_pos hr).trans hv.1)
  have hV : IntegrableOn V S :=
    (continuous_inv_shift him).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (v : ℝ) : D v = F v - (W r : ℂ) * V v := by
    simp only [D, F, V, flatOriginResolvent, W, Complex.ofReal_sub, div_eq_mul_inv, sub_mul]
  have hD : IntegrableOn D S :=
    (hF.sub (hV.const_mul _)).congr_fun (fun v _ => (he v).symm) measurableSet_Ioc
  have hSplit : (∫ v in S, F v) = (∫ v in S, D v) + (W r : ℂ) * ∫ v in S, V v := by
    rw [← integral_const_mul, ← integral_add hD (hV.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioc fun v _ => by rw [he, sub_add_cancel]
  have hDpoint (v : ℝ) (hv : v ∈ S) : ‖D v‖ ≤ L := by
    have hv' : v ∈ Icc (r / 2) (3 * r / 2) := Ioc_subset_Icc_self hv
    have hDWithin (t : ℝ) (ht : t ∈ Icc (r / 2) (3 * r / 2)) :=
      (hasDerivAt_rhOriginFlatDensity s x (hpos t ht).1).hasDerivWithinAt (s := Icc (r / 2) (3 * r / 2))
    have hLip := (convex_Icc (r / 2) (3 * r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDWithin (fun t ht => hdiff t (hpos t ht)) hrMem hv'
    have hsep := Complex.abs_re_le_norm ((v : ℂ) + z)
    have hp : v + z.re = v - r := by rw [hre]; ring
    rw [Complex.add_re, Complex.ofReal_re, hp] at hsep
    dsimp only [D]
    rw [norm_div, Complex.norm_real, div_le_iff₀ ((abs_pos.mpr him).trans_le (abs_im_le_norm_ofReal_add z v))]
    exact hLip.trans (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hsep) hL)
  have hDInorm : ‖∫ v in S, D v‖ ≤ L := by
    have hfinite : volume S ≠ ⊤ := by dsimp only [S]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    calc
      _ ≤ ∫ v in S, ‖D v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _v : ℝ in S, L :=
        setIntegral_mono_on hD.norm (integrableOn_const hfinite) measurableSet_Ioc hDpoint
      _ = r * L := by
        rw [setIntegral_const]
        change volume.real (Ioc (r / 2) (3 * r / 2)) • L = _
        rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ 3 * r / 2 - r / 2),
          smul_eq_mul]
        ring
      _ ≤ L := mul_le_of_le_one_left hL (by linarith)
  rw [show (∫ v : ℝ in Ioc (r / 2) (3 * r / 2), flatOriginResolvent s x z v) =
    (∫ v in S, F v) from rfl, hSplit]
  refine (norm_add_le _ _).trans (add_le_add hDInorm ?_)
  rw [norm_mul, Complex.norm_real, mul_comm (2 * Real.pi) B]
  exact mul_le_mul (hval r (hpos r hrMem)) (norm_flatResolvent_integral_const_le him hr hre)
    (norm_nonneg _) ((norm_nonneg _).trans (hval r (hpos r hrMem)))

/-- The reflected scalar integral is uniformly bounded near the endpoint at positive time. -/
theorem exists_norm_rhOriginPositiveIntegral_le_near_zero (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ C > (0 : ℝ), ∀ z ∈ Complex.slitPlane, ‖z‖ ≤ 1 / 2 → ‖rhOriginPositiveIntegral s x z‖ ≤ C := by
  obtain ⟨B, hB, L, hL, hval, hdiff⟩ := exists_rhOriginFlatDensity_local_bounds s hx
  let M := ∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (s - 1) x v
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun _ hv =>
    rhOriginFlatDensity_nonneg (s - 1) x hv
  let C := 3 * M + (L + 2 * Real.pi * B) + 1
  have hC : 0 < C := by dsimp only [C]; positivity [Real.pi_pos]
  refine ⟨C, hC, fun z hz hnorm => ?_⟩
  change ‖∫ v : ℝ in Ioi 0, flatOriginResolvent s x z v‖ ≤ C
  by_cases hR : 0 ≤ z.re
  · have hb := norm_flatOriginResolvent_integral_le s hx hz measurableSet_Ioi (subset_rfl) zero_le_one
      (fun v hv => by simpa only [one_mul] using le_norm_of_nonneg_re (v := v) hv hR)
    have hB₀ : 0 ≤ 2 * Real.pi * B := by positivity [Real.pi_pos]
    exact hb.trans (by dsimp only [C]; linarith)
  let r := -z.re
  have hr : 0 < r := neg_pos.mpr (lt_of_not_ge hR)
  have hr' : r ≤ 1 / 2 := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hnorm)
  have him : z.im ≠ 0 := (Complex.mem_slitPlane_iff.mp hz).resolve_left (lt_of_not_ge hR).not_gt
  let S := Ioc (r / 2) (3 * r / 2)
  have hS : S ⊆ Ioi 0 := fun _ hv => (half_pos hr).trans hv.1
  have hRatio (v : ℝ) (hv : v ∈ Ioi 0 \ S) : v ≤ (3 : ℝ) * ‖(v : ℂ) + z‖ := by
    have hsep := Complex.abs_re_le_norm ((v : ℂ) + z)
    have hRe : v + z.re = v - r := by dsimp only [r]; ring
    rw [Complex.add_re, Complex.ofReal_re, hRe] at hsep
    have hg : v ≤ 3 * |v - r| := by
      rcases not_and_or.mp hv.2 with hLo | hHi
      · have hvLo : v ≤ r / 2 := le_of_not_gt hLo
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hvHi : 3 * r / 2 < v := lt_of_not_ge hHi
        rw [abs_of_nonneg (by linarith)]
        linarith
    exact hg.trans (mul_le_mul_of_nonneg_left hsep (by norm_num))
  have hout := norm_flatOriginResolvent_integral_le s hx hz (measurableSet_Ioi.diff measurableSet_Ioc)
    (sdiff_subset : Ioi 0 \ S ⊆ Ioi 0) (by norm_num : (0 : ℝ) ≤ 3) hRatio
  have hmid := norm_flatOriginResolvent_integral_middle_le s hx him hr hr' rfl hL.le hval hdiff
  let F := flatOriginResolvent s x z
  have hF : IntegrableOn F (Ioi 0) := integrableOn_flatOriginResolvent s hx hz
  have he : (∫ v in Ioi 0, F v) = (∫ v in Ioi 0 \ S, F v) + ∫ v in S, F v := by
    calc
      _ = ∫ v in (Ioi 0 \ S) ∪ S, F v := by rw [sdiff_union_of_subset hS]
      _ = _ := setIntegral_union disjoint_sdiff_left measurableSet_Ioc
        (hF.mono_set sdiff_subset) (hF.mono_set hS)
  change ‖∫ v in Ioi 0, F v‖ ≤ C
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hout hmid).trans (le_add_of_nonneg_right zero_le_one))

/-- At zero the denominator lowers the power of the reflected density by one. -/
theorem rhOriginPositiveIntegral_at_zero_eq (s x : ℝ) :
    rhOriginPositiveIntegral s x 0 =
      Complex.ofReal (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (s - 1) x v) := by
  have he : (∫ v : ℝ in Ioi 0, (rhOriginPositiveDensity (s - 1) x v : ℂ)) =
      Complex.ofReal (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (s - 1) x v) := integral_complex_ofReal
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv₀ : 0 < v := hv
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀.ne'
  change (rhOriginPositiveDensity s x v : ℂ) / ((v : ℂ) + 0) =
    (rhOriginPositiveDensity (s - 1) x v : ℂ)
  rw [rhOriginFlatDensity_eq_mul_lower s x hv₀, Complex.ofReal_mul, add_zero, mul_comm, mul_div_cancel_right₀ _ hvC]

/-- The endpoint value in the normalization and orientation of equation (30). -/
theorem rhOriginCauchy_at_zero_eq (s x : ℝ) :
    rhOriginCauchy s x 0 = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      Complex.ofReal (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (s - 1) x v) := by
  rw [rhOriginCauchy_eq_positiveIntegral, neg_zero, Complex.exp_zero, rhOriginPositiveIntegral_at_zero_eq]

/-- The resolvent identity at the hard endpoint. Its remainder is bounded uniformly through the cut. -/
theorem rhOriginPositiveIntegral_eq_at_zero_sub (s : ℝ) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    rhOriginPositiveIntegral s x z = rhOriginPositiveIntegral s x 0 - z * rhOriginPositiveIntegral (s - 1) x z := by
  let V := rhOriginPositiveDensity (s - 1) x
  let F := flatOriginResolvent (s - 1) x z
  have hV : Integrable (fun v : ℝ => (V v : ℂ)) (volume.restrict (Ioi 0)) :=
    (integrableOn_rhOriginPositiveDensity_of_pos (s - 1) hx).ofReal
  have hF : Integrable F (volume.restrict (Ioi 0)) := integrableOn_flatOriginResolvent (s - 1) hx hz
  have hM : (∫ v : ℝ in Ioi 0, (V v : ℂ)) = Complex.ofReal (∫ v : ℝ in Ioi 0, V v) :=
    integral_complex_ofReal
  rw [rhOriginPositiveIntegral_at_zero_eq, ← hM]
  change (∫ v : ℝ in Ioi 0, flatOriginResolvent s x z v) = (∫ v : ℝ in Ioi 0, (V v : ℂ)) -
    z * ∫ v : ℝ in Ioi 0, F v
  rw [← integral_const_mul, ← integral_sub hV (hF.const_mul z)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv' : 0 < v := hv
  have hslit : (v : ℂ) + z ∈ Complex.slitPlane := by
    rcases Complex.mem_slitPlane_iff.mp hz with hRe | hIm
    · exact Or.inl (by simpa only [Complex.add_re, Complex.ofReal_re] using add_pos hv' hRe)
    · exact Or.inr (by simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using hIm)
  have hne := Complex.slitPlane_ne_zero hslit
  simp only [flatOriginResolvent, F, V, rhOriginFlatDensity_eq_mul_lower s x hv', Complex.ofReal_mul]
  field_simp
  ring

/-- The actual Cauchy factor differs from its value at the endpoint by (O(lVert zVert)).
The estimate holds on the full slit plane near zero. -/
theorem exists_norm_rhOriginCauchy_sub_zero_le_mul_norm (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ C > (0 : ℝ), ∀ z ∈ Complex.slitPlane, ‖z‖ ≤ 1 / 2 →
      ‖rhOriginCauchy s x z - rhOriginCauchy s x 0‖ ≤ C * ‖z‖ := by
  obtain ⟨B, hB, hI⟩ := exists_norm_rhOriginPositiveIntegral_le_near_zero s hx
  obtain ⟨B', hB', hI'⟩ := exists_norm_rhOriginPositiveIntegral_le_near_zero (s - 1) hx
  let K := 2 * (Real.pi : ℂ) * Complex.I
  have hK : 0 < ‖K‖ := norm_pos_iff.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  refine ⟨(2 * B + B') / ‖K‖, by positivity, fun z hz hnorm => ?_⟩
  let F := rhOriginPositiveIntegral s x
  have hrec : F z - F 0 = -(z * rhOriginPositiveIntegral (s - 1) x z) := by
    change rhOriginPositiveIntegral s x z - F 0 = _
    rw [rhOriginPositiveIntegral_eq_at_zero_sub s hx hz]
    dsimp only [F]
    ring
  have hFd : ‖F z - F 0‖ ≤ ‖z‖ * B' := by
    rw [hrec, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left (hI' z hz hnorm) (norm_nonneg _)
  have hE := Complex.norm_exp_sub_one_le (x := -z)
    (by rw [norm_neg]; exact hnorm.trans (by norm_num))
  rw [norm_neg] at hE
  have he : rhOriginCauchy s x z - rhOriginCauchy s x 0 =
      -(((Complex.exp (-z) - 1) * F z + (F z - F 0)) / K) := by
    rw [rhOriginCauchy_eq_positiveIntegral s x z, rhOriginCauchy_eq_positiveIntegral s x 0,
      neg_zero, Complex.exp_zero]
    dsimp only [F, K]
    ring
  rw [he, norm_neg, norm_div]
  calc
    _ ≤ ((2 * ‖z‖) * B + ‖z‖ * B') / ‖K‖ := by
      apply div_le_div_of_nonneg_right _ hK.le
      refine (norm_add_le _ _).trans (add_le_add ?_ hFd)
      rw [norm_mul]
      exact mul_le_mul hE (hI z hz hnorm) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The full slit-plane limit at the origin, with the value given by the actual convergent integral. -/
theorem continuousWithinAt_rhOriginCauchy_zero (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousWithinAt (rhOriginCauchy s x) Complex.slitPlane (0 : ℂ) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_rhOriginCauchy_sub_zero_le_mul_norm s hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (1 / 2) (ε / C), lt_min (by norm_num) (div_pos hε hC), fun z hz hd => ?_⟩
  rw [dist_zero_right] at hd
  rw [dist_eq_norm]
  exact (hbound z hz (hd.le.trans (min_le_left _ _))).trans_lt
    (by simpa only [mul_comm C] using (lt_div_iff₀ hC).mp (hd.trans_le (min_le_right _ _)))

/-- Uniform boundedness on the full slit plane near zero, including approach to the cut. -/
theorem exists_norm_rhOriginCauchy_le_near_zero (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ C > (0 : ℝ), ∀ z ∈ Complex.slitPlane, ‖z‖ ≤ 1 / 2 → ‖rhOriginCauchy s x z‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_rhOriginCauchy_sub_zero_le_mul_norm s hx
  refine ⟨C + ‖rhOriginCauchy s x 0‖, by positivity, fun z hz hnorm => ?_⟩
  calc
    _ = ‖(rhOriginCauchy s x z - rhOriginCauchy s x 0) + rhOriginCauchy s x 0‖ := by rw [sub_add_cancel]
    _ ≤ C * ‖z‖ + ‖rhOriginCauchy s x 0‖ := (norm_add_le _ _).trans (add_le_add (hbound z hz hnorm) le_rfl)
    _ ≤ _ := add_le_add (mul_le_of_le_one_right hC.le (hnorm.trans (by norm_num))) le_rfl

end

end PainleveOrthogonalSymplectic
