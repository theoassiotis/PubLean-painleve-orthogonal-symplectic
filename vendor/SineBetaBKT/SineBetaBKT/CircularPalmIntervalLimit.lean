module

public import SineBetaBKT.CircularPalmBulkTests
public import SineBetaBKT.PhasePalmDensityFromCounts
public import SineBetaBKT.ConfigurationFactorialTests

/-! Pass compact spectral tests to half-open interval counts. Compact support
and local finiteness give eventual exactness of each configuration count,
including the right endpoint. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal CompactlySupported Topology
open SineBetaBKT.PhasePalmCount

namespace SineBetaBKT.CircularPalm

local notation "L" => (2*Real.pi)

private def intervalRamp (x y : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  min 1 (max 0 ((n+1:ℝ)*(r-x))) * min 1 (max 0 (1+(n+1:ℝ)*(y-r)))

private theorem intervalRamp_continuous (x y : ℝ) (n : ℕ) :
    Continuous (intervalRamp x y n) := by unfold intervalRamp; fun_prop

private theorem intervalRamp_range (x y : ℝ) (n : ℕ) (r : ℝ) :
    intervalRamp x y n r ∈ Icc (0:ℝ) 1 := by
  unfold intervalRamp
  have h₁ := le_max_left 0 ((n+1:ℝ)*(r-x))
  have h₂ := le_max_left 0 (1+(n+1:ℝ)*(y-r))
  refine ⟨mul_nonneg (le_min zero_le_one h₁) (le_min zero_le_one h₂), ?_⟩
  simpa only [one_mul] using
    mul_le_mul (min_le_left 1 _) (min_le_left 1 _) (le_min zero_le_one h₂) zero_le_one

private theorem intervalRamp_zero_off (x y : ℝ) (n : ℕ) {r : ℝ}
    (hr : r ∉ Icc x (y+1)) : intervalRamp x y n r = 0 := by
  unfold intervalRamp
  have hn : (0:ℝ) ≤ n+1 := by positivity
  have h := not_and_or.mp (show ¬(x ≤ r ∧ r ≤ y+1) from hr)
  rcases h with hx | hy
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (not_le.mp hx).le)),
      min_eq_right zero_le_one, zero_mul]
  · have hy' : y-r ≤ -1 := by linarith [not_le.mp hy]
    have hm := mul_le_mul_of_nonneg_left hy' hn
    have h0 : 1+(n+1:ℝ)*(y-r) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [max_eq_left h0, min_eq_right zero_le_one, mul_zero]

private def intervalTest (x y : ℝ) (n : ℕ) : ℝ →C_c ℝ :=
  ⟨⟨intervalRamp x y n,intervalRamp_continuous x y n⟩,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (Function.support_subset_iff'.mpr (fun _ => intervalRamp_zero_off x y n))⟩

private theorem eventually_intervalTest (x y r : ℝ) :
    ∀ᶠ n : ℕ in atTop, intervalTest x y n r = (Ioc x y).indicator (fun _ => (1:ℝ)) r := by
  have hn (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ (n+1:ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)).mono
      fun n h => by linarith
  by_cases hx : r ≤ x
  · apply Eventually.of_forall
    intro n
    change intervalRamp x y n r = _
    have hO : r ∉ Ioc x y := fun h => (not_lt_of_ge hx) h.1
    rw [indicator_of_notMem hO, intervalRamp,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)),
      min_eq_right zero_le_one, zero_mul]
  · have hx' : 0 < r-x := sub_pos.mpr (not_le.mp hx)
    by_cases hy : r ≤ y
    · filter_upwards [hn ((r-x)⁻¹)] with n ha
      change intervalRamp x y n r = _
      have hm : 1 ≤ (n+1:ℝ)*(r-x) := by
        simpa only [inv_mul_cancel₀ hx'.ne'] using mul_le_mul_of_nonneg_right ha hx'.le
      have hg : 1 ≤ 1+(n+1:ℝ)*(y-r) := by
        linarith [mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) (sub_nonneg.mpr hy)]
      have hmem : r ∈ Ioc x y := ⟨not_le.mp hx,hy⟩
      rw [indicator_of_mem hmem, intervalRamp, max_eq_right (zero_le_one.trans hm),
        max_eq_right (zero_le_one.trans hg), min_eq_left hm, min_eq_left hg, one_mul]
    · have hy' : 0 < r-y := sub_pos.mpr (not_le.mp hy)
      filter_upwards [hn ((r-y)⁻¹)] with n ha
      change intervalRamp x y n r = _
      have hm : 1 ≤ (n+1:ℝ)*(r-y) := by
        simpa only [inv_mul_cancel₀ hy'.ne'] using mul_le_mul_of_nonneg_right ha hy'.le
      have hg : 1+(n+1:ℝ)*(y-r) ≤ 0 := by
        have he : (n+1:ℝ)*(y-r) = -((n+1:ℝ)*(r-y)) := by ring
        rw [he]
        linarith
      have hO : r ∉ Ioc x y := fun h => hy h.2
      rw [indicator_of_notMem hO, intervalRamp, max_eq_left hg, min_eq_right zero_le_one, mul_zero]

private theorem point_test_summable (c : Configuration) (f : ℝ →C_c ℝ) :
    Summable (fun r : c.val => f (r:ℝ)) := by
  apply summable_of_hasFiniteSupport
  have h := (c.property _ f.hasCompactSupport).preimage
    (f := ((↑) : c.val → ℝ)) Subtype.val_injective.injOn
  apply h.subset
  intro r hr
  exact ⟨r.property,subset_tsupport _ hr⟩

private theorem point_test_nonneg (c : Configuration) (f : ℝ →C_c ℝ)
    (hf : ∀ r, 0 ≤ f r) : 0 ≤ pointSum f c :=
  tsum_nonneg fun r => hf r

private theorem point_test_le (c : Configuration) (f g : ℝ →C_c ℝ)
    (h : ∀ r, f r ≤ g r) : pointSum f c ≤ pointSum g c :=
  (point_test_summable c f).tsum_le_tsum (fun r => h r) (point_test_summable c g)

/-- Half-open interval count as the sum over the points of a configuration. -/
theorem interval_count_tsum (c : Configuration) (x y : ℝ) :
    (∑' r : c.val, (Ioc x y).indicator (fun _ => (1:ℝ≥0∞)) r) = intervalCount x y c := by
  let S : Set c.val := {p | (p:ℝ) ∈ Ioc x y}
  let J := c.val ∩ Ioc x y
  have hJ : J.Finite := (c.property _ isCompact_Icc).subset (inter_subset_inter_right _ Ioc_subset_Icc_self)
  have hEquiv : BijOn ((↑) : c.val → ℝ) S J := by
    refine ⟨fun p hp => ⟨p.property,hp⟩, Subtype.val_injective.injOn, ?_⟩
    rintro _ ⟨hc,hy⟩
    exact ⟨⟨_,hc⟩,hy,rfl⟩
  have hS : S.Finite := (hJ.preimage (f := ((↑) : c.val → ℝ)) Subtype.val_injective.injOn).subset
    (fun p hp => ⟨p.property,hp⟩)
  have hCount := hEquiv.ncard_eq
  calc
    _ = ∑' r : S, (1:ℝ≥0∞) := by
      rw [tsum_subtype S (fun _ => (1:ℝ≥0∞))]
      apply tsum_congr
      intro r
      by_cases hr : (r:ℝ) ∈ Ioc x y
      · rw [indicator_of_mem hr, indicator_of_mem (show r ∈ S from hr)]
      · rw [indicator_of_notMem hr, indicator_of_notMem (show r ∉ S from hr)]
    _ = _ := by
      rw [ENNReal.tsum_set_one, ← hS.cast_ncard_eq,hCount]
      simp only [intervalCount, ENat.toENNReal_coe, J]

private theorem eventually_pointSum_interval (c : Configuration) (x y : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (pointSum (intervalTest x y n) c) = intervalCount x y c := by
  let K := Icc x (y+1)
  let S : Set c.val := {r | (r:ℝ) ∈ K}
  have hS : S.Finite := (c.property K isCompact_Icc).preimage
    (f := ((↑) : c.val → ℝ)) Subtype.val_injective.injOn |>.subset (fun p hp => ⟨p.property,hp⟩)
  filter_upwards [hS.eventually_all.mpr (fun p _ => eventually_intervalTest x y (p:ℝ))] with n hn
  let f := fun p : c.val => intervalTest x y n (p:ℝ)
  have hf (p : c.val) : 0 ≤ f p := (intervalRamp_range x y n p).1
  change ENNReal.ofReal (∑' p, f p) = _
  rw [ENNReal.ofReal_tsum_of_nonneg hf (point_test_summable c (intervalTest x y n)), ← interval_count_tsum]
  apply tsum_congr
  intro p
  change ENNReal.ofReal (intervalTest x y n (p:ℝ)) = _
  by_cases hp : p ∈ S
  · rw [hn p hp]
    by_cases he : (p:ℝ) ∈ Ioc x y
    · simp only [indicator_of_mem he, ENNReal.ofReal_one]
    · simp only [indicator_of_notMem he, ENNReal.ofReal_zero]
  · have hn' : (p:ℝ) ∉ Ioc x y := fun he => hp ⟨he.1.le,he.2.trans (le_add_of_nonneg_right zero_le_one)⟩
    rw [indicator_of_notMem hn']
    change ENNReal.ofReal (intervalRamp x y n p) = 0
    rw [intervalRamp_zero_off x y n hp, ENNReal.ofReal_zero]

/-- The ordered half-open interval count is measurable in the vague
configuration space. -/
theorem measurable_intervalCount (x y : ℝ) :
    Measurable (intervalCount x y) := by
  apply measurable_of_tendsto_metrizable
    (f := fun n c => ENNReal.ofReal (pointSum (intervalTest x y n) c))
    (fun n => (continuous_pointSum (intervalTest x y n)).measurable.ennreal_ofReal)
  exact tendsto_pi_nhds.2 fun c => tendsto_nhds_of_eventually_eq (eventually_pointSum_interval c x y)

/-- A compact-test identity against a continuous nonnegative density gives
the exact interval count identity, with the right endpoint included. -/
theorem lintegral_intervalCount_of_compact_tests
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : Ω → Configuration) {R : ℝ → ℝ} (hR : Continuous R) (hRn : ∀ r, 0 ≤ R r)
    (hTest : ∀ f : ℝ →C_c ℝ, (∀ r, 0 ≤ f r) →
      Integrable (fun w => pointSum f (C w)) μ ∧
      (∫ w, pointSum f (C w) ∂μ) = ∫ r, f r*R r)
    (x y : ℝ) :
    (∫⁻ w, intervalCount x y (C w) ∂μ) = ENNReal.ofReal (∫ r in Ioc x y, R r) := by
  let K := Icc x (y+1)
  obtain ⟨g, hg, _, hgc, hgne⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc : IsCompact K) (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
  let cap : ℝ →C_c ℝ := ⟨g,hgc⟩
  have hcap (r : ℝ) : 0 ≤ cap r := (hgne r).1
  have hle (n : ℕ) (r : ℝ) : intervalTest x y n r ≤ cap r := by
    by_cases hr : r ∈ K
    · rw [show cap r = 1 from hg hr]
      exact (intervalRamp_range x y n r).2
    · change intervalRamp x y n r ≤ cap r
      rw [intervalRamp_zero_off x y n hr]
      exact hcap r
  have hM (n : ℕ) := hTest (intervalTest x y n) (fun r => (intervalRamp_range x y n r).1)
  have hN (n : ℕ) : 0 ≤ᵐ[μ] (fun w => pointSum (intervalTest x y n) (C w)) := ae_of_all _
    (fun w => point_test_nonneg (C w) _ (fun r => (intervalRamp_range x y n r).1))
  have hc : Integrable (fun w => pointSum cap (C w)) μ := (hTest cap hcap).1
  have hv : ∫⁻ w, ENNReal.ofReal (pointSum cap (C w)) ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hc (ae_of_all _ fun w => point_test_nonneg (C w) cap hcap)]
    exact ENNReal.ofReal_ne_top
  have hm (n : ℕ) : AEMeasurable (fun w => ENNReal.ofReal (pointSum (intervalTest x y n) (C w))) μ :=
    (hM n).1.aemeasurable.ennreal_ofReal
  have hμ := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ)
    (fun w => ENNReal.ofReal (pointSum cap (C w))) (Eventually.of_forall hm)
    (Eventually.of_forall fun n => ae_of_all _ fun w => ENNReal.ofReal_le_ofReal (point_test_le (C w) _ _ (hle n)))
    hv (ae_of_all _ fun w => tendsto_nhds_of_eventually_eq (eventually_pointSum_interval (C w) x y))
  have hInt (f : ℝ →C_c ℝ) : Integrable (fun r => f r*R r) :=
    (f.continuous.mul hR).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hIntN (n : ℕ) : 0 ≤ᵐ[volume] (fun r => intervalTest x y n r*R r) :=
    ae_of_all _ fun r => mul_nonneg (intervalRamp_range x y n r).1 (hRn r)
  have hcapI : ∫⁻ r, ENNReal.ofReal (cap r*R r) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt _) (ae_of_all _ fun r => mul_nonneg (hcap r) (hRn r))]
    exact ENNReal.ofReal_ne_top
  have hVol := tendsto_lintegral_filter_of_dominated_convergence' (μ := (volume : Measure ℝ))
    (f := (Ioc x y).indicator (fun r => ENNReal.ofReal (R r)))
    (fun r => ENNReal.ofReal (cap r*R r))
    (Eventually.of_forall fun n => (hInt (intervalTest x y n)).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun n => ae_of_all _ fun r =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hle n r) (hRn r)))
    hcapI (ae_of_all _ fun r => tendsto_nhds_of_eventually_eq
      ((eventually_intervalTest x y r).mono fun n hn => by
        rw [hn]
        by_cases hr : r ∈ Ioc x y <;> simp [hr]))
  have he (n : ℕ) :
      (∫⁻ w, ENNReal.ofReal (pointSum (intervalTest x y n) (C w)) ∂μ) =
        ∫⁻ r, ENNReal.ofReal (intervalTest x y n r*R r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hM n).1 (hN n),
      ← ofReal_integral_eq_lintegral_ofReal (hInt _) (hIntN n), (hM n).2]
  have hEq := tendsto_nhds_unique hμ (hVol.congr (fun n => (he n).symm))
  rw [hEq, lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hR.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ hRn)]

/-- The finite-to-bulk Campbell identity yields the exact interval input
used by the phase density adapter. -/
theorem hasRawPalmIntervalCounts_of_compact_limits
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : ℝ} (ha : 0 < a) (C : Ω × ℝ → Configuration)
    {Q : Measure Configuration} {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint Q ρ)
    (hPair : HasCircularFactorialTestLimit (2*a) ρ)
    (hCJ : HasAnchoredPointTestLimit (2*a) (μ.prod (terminalAngleMeasure a)) C) :
    HasRawPalmIntervalCounts (μ := μ) a C ρ := by
  intro x y _ _
  let R := fun r => L*rawPairDensity L ρ (0,r)
  have hc : Continuous R := continuous_const.mul
    ((continuous_rawPairDensity L hρ.1).comp (continuous_const.prodMk continuous_id))
  have hn (r : ℝ) : 0 ≤ R r := mul_nonneg Real.two_pi_pos.le
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hρ.nonneg _))
  rw [lintegral_intervalCount_of_compact_tests C hc hn (fun f hf => ⟨(hCJ f hf).1,?_⟩) x y]
  · simp only [R,integral_const_mul]
  · rw [anchored_compact_test_of_limits C (by positivity : 0 < 2*a) hρ.1 hPair hCJ f hf]
    have hh : (fun r => f r*R r) = (fun r => L*(f r*rawPairDensity L ρ (0,r))) := by
      funext r
      dsimp [R]
      ring
    rw [hh,integral_const_mul]

end SineBetaBKT.CircularPalm
