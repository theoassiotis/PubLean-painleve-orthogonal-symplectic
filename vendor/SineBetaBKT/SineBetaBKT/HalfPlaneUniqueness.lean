module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.PSeries

/-! Finite Jensen bounds for the half-plane uniqueness argument in §4. -/

@[expose] public section

set_option autoImplicit false

open Filter Function MeasureTheory MeromorphicAt MeromorphicOn Metric Real Set
open scoped BigOperators Topology

namespace SineBetaBKT

/-- A finite subcollection of Jensen's zero-divisor terms is bounded by the logarithmic
oscillation of a bounded holomorphic function. The finite set may contain arbitrary points:
points outside the disk or with zero divisor contribute zero. -/
theorem finite_jensen_bound
    {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 |R|))
    (hbound : ∀ z ∈ sphere 0 |R|, ‖f z‖ ≤ M) (s : Finset ℂ) :
    ∑ z ∈ s, (divisor f (closedBall 0 |R|) z : ℝ) * log (R * ‖z‖⁻¹) ≤
      log M - (divisor f (closedBall 0 |R|) 0 : ℝ) * log R -
        log ‖meromorphicTrailingCoeffAt f 0‖ := by
  classical
  let w : ℂ → ℝ := fun z =>
    (divisor f (closedBall 0 |R|) z : ℝ) * log (R * ‖z‖⁻¹)
  have hw_nonneg : ∀ z, 0 ≤ w z := by
    intro z
    by_cases hz : z ∈ closedBall 0 |R|
    · by_cases hz0 : z = 0
      · simp [w, hz0]
      · apply mul_nonneg (by exact_mod_cast hf.divisor_nonneg z)
        apply log_nonneg
        rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hz0)]
        simpa only [mem_closedBall, dist_zero_right, abs_of_pos hR] using hz
    · simp only [w, locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,
        Int.cast_zero, zero_mul, le_refl]
  have hw_finite : HasFiniteSupport w :=
    ((divisor f (closedBall 0 |R|)).finiteSupport (isCompact_closedBall ..)).subset (by
      intro z hz
      contrapose! hz
      simp only [mem_support, not_not] at hz ⊢
      simp [w, hz])
  have hsum : (∑ z ∈ s, w z) ≤ ∑ᶠ z, w z := by
    let t := hw_finite.toFinset ∪ s
    rw [finsum_eq_finsetSum_of_support_subset w (s := t) (by
      intro z hz
      exact Finset.mem_union_left s (hw_finite.mem_toFinset.mpr hz))]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun z _ _ => hw_nonneg z)
  have hjensen := hf.meromorphicOn.circleAverage_log_norm (R := R) hR.ne'
  simp only [zero_sub, norm_neg] at hjensen
  have havg : circleAverage (fun z => log ‖f z‖) 0 R ≤ log M := by
    apply circleAverage_mono_on_of_le_circle
    · exact (hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    · intro z hz
      obtain (h | h) := eq_zero_or_norm_pos (f z)
      · simpa [h] using log_nonneg hM
      · exact log_le_log h (hbound z hz)
  change (∑ z ∈ s, w z) ≤ _
  change circleAverage (fun z => log ‖f z‖) 0 R = (∑ᶠ z, w z) +
    (divisor f (closedBall 0 |R|) 0 : ℝ) * log R +
    log ‖meromorphicTrailingCoeffAt f 0‖ at hjensen
  linarith

/-- The nonvanishing-center form of the finite Jensen bound. -/
theorem finite_jensen_divisor_bound
    {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 |R|)) (hzero : f 0 ≠ 0)
    (hbound : ∀ z ∈ sphere 0 |R|, ‖f z‖ ≤ M) (s : Finset ℂ) :
    ∑ z ∈ s, (divisor f (closedBall 0 |R|) z : ℝ) * log (R * ‖z‖⁻¹) ≤
      log M - log ‖f 0‖ := by
  have hz : (0 : ℂ) ∈ closedBall 0 |R| := by simp
  have horder := (hf 0 hz).analyticOrderAt_eq_zero.mpr hzero
  simpa only [hf.divisor_apply hz, horder, ENat.map_zero, WithTop.untop₀_zero,
    Nat.cast_zero, WithTop.coe_zero, Int.cast_zero, zero_mul, sub_zero,
    (hf 0 hz).meromorphicTrailingCoeffAt_of_ne_zero hzero] using
      finite_jensen_bound hR hM hf hbound s

/-- A nonzero analytic function on the disk has finite order at every disk point. -/
theorem disk_analyticOrderAt_ne_top
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hnonzero : ∃ p ∈ ball (0 : ℂ) 1, f p ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : analyticOrderAt f z ≠ ⊤ := by
  intro htop
  obtain ⟨p, hp, hfp⟩ := hnonzero
  exact hfp (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball hz
    (analyticOrderAt_eq_top.mp htop) hp)

/-- Every zero of a nonzero analytic disk function contributes at least one to the divisor. -/
theorem one_le_disk_divisor_of_zero
    {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hnonzero : ∃ p ∈ ball (0 : ℂ) 1, f p ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall 0 |R|) (hzero : f z = 0) :
    (1 : ℤ) ≤ divisor f (closedBall 0 |R|) z := by
  have hsub : closedBall (0 : ℂ) |R| ⊆ ball 0 1 :=
    closedBall_subset_ball (by simpa only [abs_of_pos hR] using hR1)
  have hfR := hf.mono hsub
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (disk_analyticOrderAt_ne_top hf hnonzero (hsub hz))
  have hn0 : n ≠ 0 := by
    intro hn0
    have hne := (hf z (hsub hz)).analyticOrderAt_ne_zero.mpr hzero
    apply hne
    rw [← hn, hn0]
    rfl
  rw [hfR.divisor_apply hz, ← hn, ENat.map_natCast, WithTop.untop₀_coe]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0

/-- Finite actual zeros satisfy Jensen's inequality, without assuming the center is nonzero. -/
theorem finite_disk_zero_jensen_bound
    {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hR1 : R < 1) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hnonzero : ∃ p ∈ ball (0 : ℂ) 1, f p ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (s : Finset ℂ)
    (hs : ∀ z ∈ s, z ≠ 0 ∧ ‖z‖ ≤ R ∧ f z = 0) :
    ∑ z ∈ s, log (R * ‖z‖⁻¹) ≤ log M -
      ((((analyticOrderAt f 0).map (Nat.cast : ℕ → ℤ)).untop₀ : ℤ) : ℝ) * log R -
        log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have hsub : closedBall (0 : ℂ) |R| ⊆ ball 0 1 :=
    closedBall_subset_ball (by simpa only [abs_of_pos hR] using hR1)
  have hfR := hf.mono hsub
  have hcompare : (∑ z ∈ s, log (R * ‖z‖⁻¹)) ≤
      ∑ z ∈ s, (divisor f (closedBall 0 |R|) z : ℝ) * log (R * ‖z‖⁻¹) := by
    apply Finset.sum_le_sum
    intro z hz
    have hsz := hs z hz
    have hzball : z ∈ closedBall 0 |R| := by
      simpa only [mem_closedBall, dist_zero_right, abs_of_pos hR] using hsz.2.1
    have hm : (1 : ℝ) ≤ (divisor f (closedBall 0 |R|) z : ℝ) := by
      exact_mod_cast one_le_disk_divisor_of_zero hR hR1 hf hnonzero hzball hsz.2.2
    have hlog : 0 ≤ log (R * ‖z‖⁻¹) := by
      apply log_nonneg
      rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hsz.1)]
      exact hsz.2.1
    nlinarith
  have hmain := finite_jensen_bound hR hM hfR
    (fun z hz => hbound z (hsub (sphere_subset_closedBall hz))) s
  rw [hfR.divisor_apply (by simp : (0 : ℂ) ∈ closedBall 0 |R|)] at hmain
  exact hcompare.trans hmain

/-- Every finite collection of distinct noncentral zeros of a nonzero bounded holomorphic disk
function has a uniformly bounded logarithmic sum. -/
theorem disk_finite_zero_log_bound
    {f : ℂ → ℂ} {M : ℝ} (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hnonzero : ∃ p ∈ ball (0 : ℂ) 1, f p ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (s : Finset ℂ)
    (hs : ∀ z ∈ s, z ≠ 0 ∧ ‖z‖ < 1 ∧ f z = 0) :
    ∑ z ∈ s, -log ‖z‖ ≤ log M - log ‖meromorphicTrailingCoeffAt f 0‖ := by
  let n : ℝ := ((((analyticOrderAt f 0).map (Nat.cast : ℕ → ℤ)).untop₀ : ℤ) : ℝ)
  have hcont : ContinuousAt
      (fun R : ℝ => (∑ z ∈ s, log (R * ‖z‖⁻¹)) + n * log R) 1 := by
    apply ContinuousAt.add
    · apply tendsto_finsetSum s
      intro z hz
      apply ContinuousAt.log (continuousAt_id.mul continuousAt_const)
      simp only [Pi.mul_apply, id_eq, one_mul, ne_eq, inv_eq_zero, norm_eq_zero]
      exact (hs z hz).1
    · exact continuousAt_const.mul (continuousAt_log one_ne_zero)
  have hlim : Tendsto (fun R : ℝ => (∑ z ∈ s, log (R * ‖z‖⁻¹)) + n * log R)
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ z ∈ s, -log ‖z‖)) := by
    simpa only [one_mul, log_inv, log_one, mul_zero, add_zero] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  have hsmall : ∀ᶠ R in 𝓝[<] (1 : ℝ), R < 1 := self_mem_nhdsWithin
  have hpositive : ∀ᶠ R in 𝓝[<] (1 : ℝ), 0 < R :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ R in 𝓝[<] (1 : ℝ), ∀ z ∈ s, ‖z‖ < R := by
    apply (eventually_all_finset s).mpr
    intro z hz
    exact (eventually_gt_nhds (hs z hz).2.1).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, hpositive, hall] with R hR1 hR hRs
  have h := finite_disk_zero_jensen_bound hR hR1 hM hf hnonzero hbound s
    (fun z hz => ⟨(hs z hz).1, (hRs z hz).le, (hs z hz).2.2⟩)
  dsimp only [n]
  linarith

/-- The finite Blaschke defect sum is uniformly bounded for a nonzero bounded disk function. -/
theorem disk_finite_zero_defect_bound
    {f : ℂ → ℂ} {M : ℝ} (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hnonzero : ∃ p ∈ ball (0 : ℂ) 1, f p ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (s : Finset ℂ)
    (hs : ∀ z ∈ s, z ≠ 0 ∧ ‖z‖ < 1 ∧ f z = 0) :
    ∑ z ∈ s, (1 - ‖z‖) ≤ log M - log ‖meromorphicTrailingCoeffAt f 0‖ := by
  apply le_trans (Finset.sum_le_sum (fun z hz => ?_))
    (disk_finite_zero_log_bound hM hf hnonzero hbound s hs)
  have h := log_le_sub_one_of_pos (norm_pos_iff.mpr (hs z hz).1)
  linarith

/-- The Blaschke necessary condition, proved from the finite Jensen bound: the radial defects
of an injective sequence of noncentral zeros of a nonzero bounded disk function are summable. -/
theorem disk_summable_zero_defects
    {f : ℂ → ℂ} {M : ℝ} (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hnonzero : ∃ p ∈ ball (0 : ℂ) 1, f p ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    {a : ℕ → ℂ} (ha : Injective a)
    (ha_zero : ∀ n, a n ≠ 0 ∧ ‖a n‖ < 1 ∧ f (a n) = 0) :
    Summable (fun n => 1 - ‖a n‖) := by
  classical
  apply summable_of_sum_range_le (fun n => sub_nonneg.mpr (ha_zero n).2.1.le)
    (c := log M - log ‖meromorphicTrailingCoeffAt f 0‖)
  intro N
  have h := disk_finite_zero_defect_bound hM hf hnonzero hbound
    ((Finset.range N).image a) (by
      intro z hz
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
      exact ha_zero n)
  rwa [Finset.sum_image (fun i _ j _ hij => ha hij)] at h

/-- A bounded analytic disk function vanishing at the Cayley images of the integers `5,6,…`
is identically zero on the disk. -/
theorem disk_eq_zero_of_integer_cayley_zeros
    {f : ℂ → ℂ} {M : ℝ} (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (hzero : ∀ n : ℕ, f ((((n : ℝ) + 1) / ((n : ℝ) + 3) : ℝ) : ℂ) = 0) :
    EqOn f 0 (ball 0 1) := by
  classical
  intro z hz
  by_contra hnot
  have hnonzero : ∃ p ∈ ball (0 : ℂ) 1, f p ≠ 0 := ⟨z, hz, hnot⟩
  let a : ℕ → ℂ := fun n => ((((n : ℝ) + 1) / ((n : ℝ) + 3) : ℝ) : ℂ)
  have hpos (n : ℕ) : 0 < ((n : ℝ) + 1) / ((n : ℝ) + 3) := by positivity
  have hnorm (n : ℕ) : ‖a n‖ = ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos n)]
  have ha : Injective a := by
    intro n m hnm
    have heq : ((n : ℝ) + 1) / ((n : ℝ) + 3) =
        ((m : ℝ) + 1) / ((m : ℝ) + 3) := Complex.ofReal_injective hnm
    have hcross := (div_eq_div_iff (by positivity : (n : ℝ) + 3 ≠ 0)
      (by positivity : (m : ℝ) + 3 ≠ 0)).mp heq
    have hnmreal : (n : ℝ) = (m : ℝ) := by nlinarith
    exact_mod_cast hnmreal
  have hsum := disk_summable_zero_defects hM hf hnonzero hbound ha (fun n => by
    refine ⟨?_, ?_, hzero n⟩
    · apply norm_pos_iff.mp
      rw [hnorm]
      exact hpos n
    · rw [hnorm]
      exact (div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 3)).mpr (by linarith))
  have hharmonic : Summable (fun n : ℕ => 1 / ((n : ℝ) + 3)) := by
    convert hsum.div_const 2 using 1
    ext n
    rw [hnorm]
    field_simp
    ring
  apply not_summable_one_div_natCast
  apply (summable_nat_add_iff 3).mp
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hharmonic

/-- Cayley coordinate taking the half-plane `re a > 3` to the unit disk. -/
noncomputable def halfPlaneToDisk (a : ℂ) : ℂ := (a - 4) / (a - 2)

/-- Inverse Cayley coordinate centered at the half-plane point `4`. -/
noncomputable def diskToHalfPlane (w : ℂ) : ℂ := (4 - 2 * w) / (1 - w)

theorem norm_halfPlaneToDisk_lt_one {a : ℂ} (ha : 3 < a.re) :
    ‖halfPlaneToDisk a‖ < 1 := by
  have hden : a - 2 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith
  have hsq : ‖a - 4‖ ^ 2 < ‖a - 2‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero]
    nlinarith
  have hnorm : ‖a - 4‖ < ‖a - 2‖ := by nlinarith [norm_nonneg (a - 4), norm_nonneg (a - 2)]
  simpa only [halfPlaneToDisk, norm_div] using
    (div_lt_one (norm_pos_iff.mpr hden)).mpr hnorm

theorem diskToHalfPlane_re_gt_three {w : ℂ} (hw : ‖w‖ < 1) :
    3 < (diskToHalfPlane w).re := by
  have hden : 1 - w ≠ 0 := by
    intro h
    have heq : w = 1 := (sub_eq_zero.mp h).symm
    simp only [heq, norm_one, lt_self_iff_false] at hw
  have hdenpos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hden
  have hwsq : w.re * w.re + w.im * w.im < 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg w]
  rw [diskToHalfPlane, Complex.div_re, ← add_div, lt_div_iff₀ hdenpos]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.one_re, Complex.sub_im, Complex.mul_im, Complex.one_im,
    zero_mul, sub_zero, Complex.normSq_apply] at *
  nlinarith

theorem diskToHalfPlane_halfPlaneToDisk {a : ℂ} (ha : 3 < a.re) :
    diskToHalfPlane (halfPlaneToDisk a) = a := by
  have hden : a - 2 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith
  unfold diskToHalfPlane halfPlaneToDisk
  field_simp
  ring

/-- An analytic bounded function on `re a > 3` is determined by its values at natural
integers `4,5,…`. This is the Blaschke special case used in Proposition 4.2. -/
theorem halfPlane_eq_zero_of_bounded_nat_zeros
    {F : ℂ → ℂ} {M : ℝ}
    (hF : AnalyticOnNhd ℂ F {a : ℂ | 3 < a.re})
    (hbound : ∀ a : ℂ, 3 < a.re → ‖F a‖ ≤ M)
    (hzero : ∀ m : ℕ, 4 ≤ m → F (m : ℂ) = 0) :
    EqOn F 0 {a : ℂ | 3 < a.re} := by
  let G : ℂ → ℂ := fun w => F (diskToHalfPlane w)
  have hinner : AnalyticOnNhd ℂ diskToHalfPlane (ball 0 1) := by
    intro w hw
    have hwnorm : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    have hden : 1 - w ≠ 0 := by
      intro h
      have heq : w = 1 := (sub_eq_zero.mp h).symm
      simp only [heq, norm_one, lt_self_iff_false] at hwnorm
    unfold diskToHalfPlane
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) hden
  have hG : AnalyticOnNhd ℂ G (ball 0 1) :=
    hF.comp hinner (fun w hw => diskToHalfPlane_re_gt_three (by
      simpa only [mem_ball, dist_zero_right] using hw))
  have hGzero : EqOn G 0 (ball 0 1) := by
    apply disk_eq_zero_of_integer_cayley_zeros (le_max_left 1 M) hG
      (fun w hw => le_trans (hbound _ (diskToHalfPlane_re_gt_three (by
        simpa only [mem_ball, dist_zero_right] using hw))) (le_max_right 1 M))
    intro n
    have hn3 : (n : ℂ) + 3 ≠ 0 := by
      exact_mod_cast (by positivity : (n : ℝ) + 3 ≠ 0)
    have hvalue : diskToHalfPlane ((((n : ℝ) + 1) / ((n : ℝ) + 3) : ℝ) : ℂ) =
        ((n + 5 : ℕ) : ℂ) := by
      push_cast
      unfold diskToHalfPlane
      field_simp
      ring
    change F (diskToHalfPlane _) = 0
    rw [hvalue]
    exact hzero (n + 5) (by omega)
  intro a ha
  have hw : halfPlaneToDisk a ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right] using norm_halfPlaneToDisk_lt_one ha
  have h := hGzero hw
  change F (diskToHalfPlane (halfPlaneToDisk a)) = 0 at h
  rwa [diskToHalfPlane_halfPlaneToDisk ha] at h

/-- Holomorphic formulation of the half-plane integer uniqueness lemma. -/
theorem halfPlane_eq_zero_of_differentiableOn_bounded_nat_zeros
    {F : ℂ → ℂ} {M : ℝ}
    (hF : DifferentiableOn ℂ F {a : ℂ | 3 < a.re})
    (hbound : ∀ a : ℂ, 3 < a.re → ‖F a‖ ≤ M)
    (hzero : ∀ m : ℕ, 4 ≤ m → F (m : ℂ) = 0) :
    EqOn F 0 {a : ℂ | 3 < a.re} := by
  exact halfPlane_eq_zero_of_bounded_nat_zeros
    (hF.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) hbound hzero

end SineBetaBKT
