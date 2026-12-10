module

public import SineBetaBKT.CircularPalmBulkTests
public import SineBetaBKT.CircularPalmAnchoredCountLimit
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Direct anchored mean limits from the ordinary circular factorial-test
limit. The finite Campbell identity determines the compact-test limit without
any anchored limiting configuration. A reverse rank change and compact interval
ramps then give the actual retained-rank mean counts for all real endpoints. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators CompactlySupported Topology

namespace SineBetaBKT.CircularPalm

private theorem integrable_anchored_testSum (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) (f : ℝ →C_c ℝ) :
    Integrable (fun θ => ∑ j : Fin n, f (c*θ j)) (anchoredMeasure n β) := by
  let _ : IsFiniteMeasure (anchoredMeasure n β) := anchoredMeasure_isFinite n hβ
  apply integrable_finsetSum
  intro j _
  exact (integrable_const ‖f.toBoundedContinuousFunction‖).mono'
    (f.continuous.comp (continuous_const.mul (continuous_apply j))).aestronglyMeasurable
    (ae_of_all _ fun θ => f.toBoundedContinuousFunction.norm_coe_le_norm (c*θ j))

private theorem exists_compact_cap (f : ℝ →C_c ℝ) :
    ∃ M : ℝ, 0 < M ∧ (∀ r, f r ≠ 0 → |r| ≤ M) ∧
      ∃ cap : ℝ →C_c ℝ, (∀ r, 0 ≤ cap r) ∧ (∀ r, |r| ≤ 2*M → cap r = 1) := by
  obtain ⟨B,hB⟩ := f.hasCompactSupport.bddAbove_image continuous_abs.continuousOn
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨cap,hOne,_,hSupport,hRange⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc : IsCompact (Icc (-(2*M)) (2*M)))
    (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
  refine ⟨M,hM,?_,⟨⟨cap,hSupport⟩,fun r => (hRange r).1,?_
    ⟩⟩
  · intro r hr
    exact (hB (mem_image_of_mem _ (subset_tsupport _ hr))).trans (le_max_right _ _)
  · intro r hr
    exact hOne (abs_le.mp hr)

/-- Reverse rank change for actual anchored label tests. -/
theorem retained_compact_test_tendsto_of_successor
    {β : ℝ} (hβ : 0 < β) (A : (ℝ →C_c ℝ) → ℝ)
    (hLim : ∀ f : ℝ →C_c ℝ, (∀ r, 0 ≤ f r) →
      Tendsto (fun n : ℕ => ∫ θ, ∑ j : Fin n, f (((n:ℝ)+1)*θ j) ∂anchoredMeasure n β)
        atTop (𝓝 (A f)))
    (f : ℝ →C_c ℝ) (hf : ∀ r, 0 ≤ f r) :
    Tendsto (fun n : ℕ => ∫ θ, ∑ j : Fin n, f ((n:ℝ)*θ j) ∂anchoredMeasure n β)
      atTop (𝓝 (A f)) := by
  obtain ⟨M,hM,hs,cap,hcap,hOne⟩ := exists_compact_cap f
  let I (n : ℕ) (c : ℝ) := ∫ θ, ∑ j : Fin n, f (c*θ j) ∂anchoredMeasure n β
  let J (n : ℕ) := ∫ θ, ∑ j : Fin n, cap (((n:ℝ)+1)*θ j) ∂anchoredMeasure n β
  have hcap_lim := hLim cap hcap
  let K : ℝ := 1+|A cap|
  have hK : 0 < K := by dsimp [K]; positivity
  have hJ : ∀ᶠ n in atTop, J n ≤ K := by
    filter_upwards [(Metric.tendsto_nhds.1 hcap_lim) 1 zero_lt_one] with n hn
    rw [Real.dist_eq] at hn
    change |J n-(A cap)| < 1 at hn
    dsimp only [K]
    linarith [(abs_lt.mp hn).2, le_abs_self (A cap)]
  have hDiff : Tendsto (fun n : ℕ => I n (n:ℝ)-I n ((n:ℝ)+1)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let η := ε/(K+1)
    have hη : 0 < η := div_pos hε (by positivity)
    have huc := (isCompact_Icc : IsCompact (Icc (-(2*M)) (2*M))).uniformContinuousOn_of_continuous
      f.continuous.continuousOn
    obtain ⟨δ,hδ,hδf⟩ := (Metric.uniformContinuousOn_iff.1 huc) η hη
    have hRate : Tendsto (fun n : ℕ => (2*M)*((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero, Nat.cast_add,Nat.cast_one] using
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).const_mul (2*M)
    have hSmall : ∀ᶠ n : ℕ in atTop, (2*M)*((n:ℝ)+1)⁻¹ < δ := hRate.eventually (eventually_lt_nhds hδ)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hSmall, hJ] with n hn hSmallN hJn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnp : 0 < ((n:ℝ)+1) := by positivity
    let dilation := 1-((n:ℝ)+1)⁻¹
    have hi : ((n:ℝ)+1)⁻¹ ≤ 1/2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      linarith
    have hDilationLo : 1/2 ≤ dilation := by dsimp [dilation]; linarith
    have hDilationHi : dilation ≤ 1 := by dsimp [dilation]; linarith [inv_nonneg.mpr hnp.le]
    have he (r : ℝ) : ‖f (dilation*r)-f r‖ ≤ η*cap r := by
      by_cases hr : |r| ≤ 2*M
      · have h₁ : r ∈ Icc (-(2*M)) (2*M) := abs_le.mp (hr)
        have hDilationAbs : |dilation*r| = dilation*|r| := by rw [abs_mul, abs_of_nonneg (by linarith)]
        have h₂ : dilation*r ∈ Icc (-(2*M)) (2*M) := abs_le.mp (by
          rw [hDilationAbs]
          exact (mul_le_mul_of_nonneg_left hr (by linarith)).trans
            (by nlinarith [mul_le_mul_of_nonneg_right hDilationHi (show 0 ≤ 2*M by positivity)]))
        have hd : dist (dilation*r) r < δ := by
          rw [Real.dist_eq, show dilation*r-r = -(((n:ℝ)+1)⁻¹*r) by dsimp [dilation]; ring,
            abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hnp)]
          exact (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hnp.le)).trans_lt
            (by simpa only [mul_comm] using hSmallN)
        rw [hOne r hr, mul_one]
        exact (hδf _ h₂ _ h₁ hd).le
      · have h₁ : f r = 0 := by
          by_contra hz
          exact hr ((hs r hz).trans (by linarith))
        have hs' : M < |dilation*r| := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          nlinarith [abs_nonneg r, mul_le_mul_of_nonneg_left hDilationLo (abs_nonneg r)]
        have h₂ : f (dilation*r) = 0 := by
          by_contra hz
          exact (not_le_of_gt hs') (hs _ hz)
        simpa only [h₁,h₂,sub_zero,norm_zero] using mul_nonneg hη.le (hcap r)
    have hsc (r : ℝ) : (n:ℝ)*r = dilation*(((n:ℝ)+1)*r) := by
      dsimp [dilation]
      field_simp [hnp.ne']
      ring
    have hL1 := integrable_anchored_testSum n hβ (n:ℝ) f
    have hL2 := integrable_anchored_testSum n hβ ((n:ℝ)+1) f
    have hEnv := (integrable_anchored_testSum n hβ ((n:ℝ)+1) cap).const_mul η
    have hpt (θ : Fin n → ℝ) :
        ‖(∑ j : Fin n, f ((n:ℝ)*θ j))-(∑ j : Fin n, f (((n:ℝ)+1)*θ j))‖ ≤
          η*(∑ j : Fin n, cap (((n:ℝ)+1)*θ j)) := by
      simp_rw [hsc]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => he (((n:ℝ)+1)*θ j))
    have hI : ‖I n (n:ℝ)-I n ((n:ℝ)+1)‖ ≤ η*J n := by
      change ‖(∫ θ, ∑ j : Fin n, f ((n:ℝ)*θ j) ∂anchoredMeasure n β) -
          (∫ θ, ∑ j : Fin n, f (((n:ℝ)+1)*θ j) ∂anchoredMeasure n β)‖ ≤ _
      rw [← integral_sub hL1 hL2, ← integral_const_mul]
      exact norm_integral_le_of_norm_le hEnv (ae_of_all _ hpt)
    have hηK : η*K < ε := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (show 0 < K+1 by positivity)]
      nlinarith
    simpa only [dist_zero_right] using (hI.trans (mul_le_mul_of_nonneg_left hJn hη.le)).trans_lt hηK
  have hOrig : Tendsto (fun n : ℕ => I n ((n:ℝ)+1)) atTop (𝓝 (A f)) :=
    hLim f hf
  have h := hDiff.add hOrig
  have he (n : ℕ) : (I n (n:ℝ)-I n ((n:ℝ)+1))+I n ((n:ℝ)+1) =
      ∫ θ, ∑ j : Fin n, f ((n:ℝ)*θ j) ∂anchoredMeasure n β := by
    rw [sub_add_cancel]
  simpa only [he, zero_add] using h


/-- The retained-rank compact mean limit follows from ordinary pair tests. -/
theorem retained_compact_test_tendsto_of_factorial
    {β : ℝ} (hβ : 0 < β) {ρ : ℝ × ℝ → ℝ}
    (hρ : Continuous ρ) (hpair : HasCircularFactorialTestLimit β ρ)
    (f : ℝ →C_c ℝ) (hf : ∀ r, 0 ≤ f r) :
    Tendsto (fun n : ℕ => ∫ θ, ∑ j : Fin n,
      f ((n:ℝ)*θ j) ∂anchoredMeasure n β)
      atTop (𝓝 ((2*Real.pi)*(∫ r, f r*rawPairDensity (2*Real.pi) ρ (0,r)))) := by
  apply retained_compact_test_tendsto_of_successor hβ _ ?_ f hf
  intro g hg
  simpa only [Nat.cast_add,Nat.cast_one] using
    anchored_compact_test_tendsto_of_factorial hβ hρ hpair g hg

private def countRamp (b x y : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  min 1 (max 0 (b+(n+1:ℝ)*(r-x))) * min 1 (max 0 (b+(n+1:ℝ)*(y-r)))

private theorem countRamp_continuous (b x y : ℝ) (n : ℕ) :
    Continuous (countRamp b x y n) := by unfold countRamp; fun_prop

private theorem countRamp_range (b x y : ℝ) (n : ℕ) (r : ℝ) :
    countRamp b x y n r ∈ Icc (0:ℝ) 1 := by
  unfold countRamp
  have h₁ := le_min zero_le_one (le_max_left 0 (b+(n+1:ℝ)*(r-x)))
  have h₂ := le_min zero_le_one (le_max_left 0 (b+(n+1:ℝ)*(y-r)))
  exact ⟨mul_nonneg h₁ h₂, by
    simpa using mul_le_mul (min_le_left 1 _) (min_le_left 1 _) h₂ zero_le_one⟩

private theorem countRamp_zero_off {b : ℝ} (hb : b ≤ 1) (x y : ℝ) (n : ℕ) {r : ℝ}
    (hr : r ∉ Icc (x-1) (y+1)) : countRamp b x y n r = 0 := by
  unfold countRamp
  rcases not_and_or.mp hr with hx | hy
  · have h : b+(n+1:ℝ)*(r-x) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (show r-x ≤ -1 by linarith) (show (0:ℝ) ≤ n+1 by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [max_eq_left h,min_eq_right zero_le_one,zero_mul]
  · have h : b+(n+1:ℝ)*(y-r) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (show y-r ≤ -1 by linarith) (show (0:ℝ) ≤ n+1 by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [max_eq_left h,min_eq_right zero_le_one,mul_zero]

private def countTest (b x y : ℝ) (hb : b ≤ 1) (n : ℕ) : ℝ →C_c ℝ :=
  ⟨⟨countRamp b x y n,countRamp_continuous b x y n⟩,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (Function.support_subset_iff'.mpr (fun _ => countRamp_zero_off hb x y n))⟩

private theorem countRamp_sandwich (x y : ℝ) (n : ℕ) (r : ℝ) :
    countRamp 0 x y n r ≤ (Ioc x y).indicator (fun _ => (1:ℝ)) r ∧
    (Ioc x y).indicator (fun _ => (1:ℝ)) r ≤ countRamp 1 x y n r := by
  by_cases hr : r ∈ Ioc x y
  · rw [indicator_of_mem hr]
    refine ⟨(countRamp_range 0 x y n r).2, ?_⟩
    have h₁ : 1 ≤ 1+(n+1:ℝ)*(r-x) := by nlinarith [hr.1,Nat.cast_nonneg (α := ℝ) n]
    have h₂ : 1 ≤ 1+(n+1:ℝ)*(y-r) := by nlinarith [hr.2,Nat.cast_nonneg (α := ℝ) n]
    simp only [countRamp,max_eq_right (zero_le_one.trans h₁),max_eq_right (zero_le_one.trans h₂),
      min_eq_left h₁,min_eq_left h₂,mul_one,le_refl]
  · rw [indicator_of_notMem hr]
    refine ⟨?_,(countRamp_range 1 x y n r).1⟩
    rcases not_and_or.mp hr with hx | hy
    · have h : (n+1:ℝ)*(r-x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp only [countRamp,zero_add,max_eq_left h,min_eq_right zero_le_one,zero_mul,le_refl]
    · have h : (n+1:ℝ)*(y-r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp only [countRamp,zero_add,max_eq_left h,min_eq_right zero_le_one,mul_zero,le_refl]

private theorem eventually_countRamp {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (x y r : ℝ) (hx : r ≠ x) (hy : r ≠ y) :
    ∀ᶠ n : ℕ in atTop, countRamp b x y n r = (Ioc x y).indicator (fun _ => (1:ℝ)) r := by
  have hn (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ (n+1:ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)).mono
      fun n h => by linarith
  by_cases hxr : r < x
  · filter_upwards [hn ((x-r)⁻¹)] with n ha
    have hm : 1 ≤ (n+1:ℝ)*(x-r) := by
      simpa only [inv_mul_cancel₀ (sub_pos.mpr hxr).ne'] using
        mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hxr.le)
    have hz : b+(n+1:ℝ)*(r-x) ≤ 0 := by nlinarith [hb.2]
    rw [indicator_of_notMem (show r ∉ Ioc x y from fun h => (not_lt_of_ge hxr.le) h.1)]
    simp only [countRamp,max_eq_left hz,min_eq_right zero_le_one,zero_mul]
  · have hxr' : x < r := lt_of_le_of_ne (le_of_not_gt hxr) hx.symm
    by_cases hyr : r < y
    · filter_upwards [hn ((r-x)⁻¹), hn ((y-r)⁻¹)] with n ha hc
      have hm : 1 ≤ b+(n+1:ℝ)*(r-x) := by
        have := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hxr'.le)
        rw [inv_mul_cancel₀ (sub_pos.mpr hxr').ne'] at this
        linarith [hb.1]
      have hm' : 1 ≤ b+(n+1:ℝ)*(y-r) := by
        have := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hyr.le)
        rw [inv_mul_cancel₀ (sub_pos.mpr hyr).ne'] at this
        linarith [hb.1]
      rw [indicator_of_mem (show r ∈ Ioc x y from ⟨hxr',hyr.le⟩)]
      simp only [countRamp,max_eq_right (zero_le_one.trans hm),max_eq_right (zero_le_one.trans hm'),
        min_eq_left hm,min_eq_left hm',mul_one]
    · have hyr' : y < r := lt_of_le_of_ne (le_of_not_gt hyr) hy.symm
      filter_upwards [hn ((r-y)⁻¹)] with n ha
      have hm : 1 ≤ (n+1:ℝ)*(r-y) := by
        simpa only [inv_mul_cancel₀ (sub_pos.mpr hyr').ne'] using
          mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hyr'.le)
      have hz : b+(n+1:ℝ)*(y-r) ≤ 0 := by nlinarith [hb.2]
      rw [indicator_of_notMem (show r ∉ Ioc x y from fun h => (not_le_of_gt hyr') h.2)]
      simp only [countRamp,max_eq_left hz,min_eq_right zero_le_one,mul_zero]

private theorem integral_countTest_tendsto {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (x y : ℝ) {R : ℝ → ℝ} (hR : Continuous R) :
    Tendsto (fun n => ∫ r, countTest b x y hb.2 n r * R r) atTop
      (𝓝 (∫ r in Ioc x y, R r)) := by
  let B := (Icc (x-1) (y+1)).indicator (fun r => |R r|)
  have hBI : Integrable B := by
    exact (hR.abs.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hbound (n : ℕ) (r : ℝ) : ‖countTest b x y hb.2 n r * R r‖ ≤ B r := by
    by_cases hr : r ∈ Icc (x-1) (y+1)
    · change ‖countRamp b x y n r * R r‖ ≤ B r
      rw [show B r = |R r| from indicator_of_mem hr _,norm_mul,Real.norm_eq_abs,
        abs_of_nonneg (countRamp_range b x y n r).1,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (countRamp_range b x y n r).2
    · have hz : countTest b x y hb.2 n r = 0 := countRamp_zero_off hb.2 x y n hr
      simp only [hz,zero_mul,norm_zero,B,indicator_of_notMem hr,le_refl]
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n r => countTest b x y hb.2 n r * R r) B
    (fun n => ((countTest b x y hb.2 n).continuous.mul hR).aestronglyMeasurable) hBI
    (fun n => ae_of_all _ (hbound n)) (f := (Ioc x y).indicator R) ?_
  · simpa only [integral_indicator measurableSet_Ioc] using ht
  · filter_upwards [(volume : Measure ℝ).ae_ne x,(volume : Measure ℝ).ae_ne y] with r hx hy
    have hv := (tendsto_nhds_of_eventually_eq (eventually_countRamp hb x y r hx hy)).mul_const (R r)
    change Tendsto (fun n => countRamp b x y n r * R r) atTop
      (𝓝 ((Ioc x y).indicator R r))
    by_cases hr : r ∈ Ioc x y
    · simpa only [indicator_of_mem hr,one_mul] using hv
    · simpa only [indicator_of_notMem hr,zero_mul] using hv

private theorem integrable_anchored_intervalSum (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (c x y : ℝ) : Integrable (fun θ => ∑ j : Fin n,
      (Ioc x y).indicator (fun _ => (1:ℝ)) (c*θ j)) (anchoredMeasure n β) := by
  let _ : IsFiniteMeasure (anchoredMeasure n β) := anchoredMeasure_isFinite n hβ
  apply integrable_finsetSum
  intro j _
  apply (integrable_const (1:ℝ)).mono'
  · exact ((measurable_const.indicator measurableSet_Ioc).comp
      (measurable_const.mul (measurable_pi_apply j))).aestronglyMeasurable
  · exact ae_of_all _ fun θ => by
      by_cases h : c*θ j ∈ Ioc x y <;> simp [h]

/-- Actual finite anchored mean interval counts converge directly from ordinary
factorial test convergence, at the retained dilation, for all real endpoints. -/
theorem anchored_interval_label_tendsto_of_factorial
    {β : ℝ} (hβ : 0 < β) {ρ : ℝ × ℝ → ℝ}
    (hρ : Continuous ρ) (hpair : HasCircularFactorialTestLimit β ρ) (x y : ℝ) :
    Tendsto (fun n : ℕ => ∫ θ, ∑ j : Fin n,
      (Ioc x y).indicator (fun _ => (1:ℝ)) ((n:ℝ)*θ j) ∂anchoredMeasure n β)
      atTop (𝓝 ((2*Real.pi)*(∫ r in Ioc x y, rawPairDensity (2*Real.pi) ρ (0,r)))) := by
  let R := fun r => rawPairDensity (2*Real.pi) ρ (0,r)
  have hR : Continuous R := (continuous_rawPairDensity (2*Real.pi) hρ).comp
    (continuous_const.prodMk continuous_id)
  let A := (2*Real.pi)*(∫ r in Ioc x y, R r)
  let J := fun n : ℕ => ∫ θ, ∑ j : Fin n,
    (Ioc x y).indicator (fun _ => (1:ℝ)) ((n:ℝ)*θ j) ∂anchoredMeasure n β
  have hLim (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) :=
    (integral_countTest_tendsto hb x y hR).const_mul (2*Real.pi)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε2 : 0 < ε/2 := half_pos hε
  obtain ⟨q,hq⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 (hLim 0 ⟨le_refl _,zero_le_one⟩)) (ε/2) hε2)
  obtain ⟨q',hq'⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 (hLim 1 ⟨zero_le_one,le_refl _⟩)) (ε/2) hε2)
  let q₀ := max q q'
  let f₀ := countTest 0 x y zero_le_one q₀
  let f₁ := countTest 1 x y (le_refl _) q₀
  have ht₀ := retained_compact_test_tendsto_of_factorial hβ hρ hpair f₀
    (fun r => (countRamp_range 0 x y q₀ r).1)
  have ht₁ := retained_compact_test_tendsto_of_factorial hβ hρ hpair f₁
    (fun r => (countRamp_range 1 x y q₀ r).1)
  filter_upwards [(Metric.tendsto_nhds.1 ht₀) (ε/2) hε2,
      (Metric.tendsto_nhds.1 ht₁) (ε/2) hε2] with n hn₀ hn₁
  have hmono : (∫ θ, ∑ j : Fin n, f₀ ((n:ℝ)*θ j) ∂anchoredMeasure n β) ≤ J n ∧
      J n ≤ (∫ θ, ∑ j : Fin n, f₁ ((n:ℝ)*θ j) ∂anchoredMeasure n β) := by
    constructor
    · exact integral_mono (integrable_anchored_testSum n hβ n f₀)
        (integrable_anchored_intervalSum n hβ n x y)
        (fun θ => Finset.sum_le_sum fun j _ => (countRamp_sandwich x y q₀ ((n:ℝ)*θ j)).1)
    · exact integral_mono (integrable_anchored_intervalSum n hβ n x y)
        (integrable_anchored_testSum n hβ n f₁)
        (fun θ => Finset.sum_le_sum fun j _ => (countRamp_sandwich x y q₀ ((n:ℝ)*θ j)).2)
  have hl := hq q₀ (le_max_left _ _)
  have hu := hq' q₀ (le_max_right _ _)
  rw [Real.dist_eq] at hl hu hn₀ hn₁ ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hl).1,(abs_lt.mp hn₀).1,hmono.1],
    by linarith [(abs_lt.mp hu).2,(abs_lt.mp hn₁).2,hmono.2]⟩


/-- Direct convergence of the actual retained-rank anchored interval mean.
The only limiting input is the ordinary two-point factorial-test limit. -/
theorem anchored_interval_mean_tendsto_of_factorial
    {β : ℝ} (hβ : 0 < β) {ρ : ℝ × ℝ → ℝ}
    (hρ : Continuous ρ) (hpair : HasCircularFactorialTestLimit β ρ) (x y : ℝ) :
    Tendsto (fun n : ℕ => ∫ θ,
      realCount x y (anchoredRawConfiguration n θ) ∂anchoredMeasure n β)
      atTop (𝓝 ((2*Real.pi)*(∫ r in Ioc x y, rawPairDensity (2*Real.pi) ρ (0,r)))) := by
  apply (anchored_interval_label_tendsto_of_factorial hβ hρ hpair x y).congr'
  exact Eventually.of_forall fun n => integral_congr_ae
    ((anchoredMeasure_ae_injective n hβ).mono fun θ hθ =>
      (realCount_anchoredRawConfiguration hθ x y).symm)

end SineBetaBKT.CircularPalm
