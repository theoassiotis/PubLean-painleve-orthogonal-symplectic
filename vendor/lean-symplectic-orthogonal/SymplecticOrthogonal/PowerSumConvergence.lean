module

public import SymplecticOrthogonal.PowerSums
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The finite-prefix and tail argument of Section 2. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

/-- A map continuous on an open set of full limit measure preserves weak convergence. -/
private theorem tendsto_map_of_continuousOn_conull
    {E F : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace F] [PseudoMetricSpace F] [OpensMeasurableSpace F]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) {g : E → F} (hg : Measurable g)
    {U : Set E} (hU : IsOpen U) (hgU : ContinuousOn g U)
    (hν : ∀ᵐ x ∂ν.toMeasure, x ∈ U) :
    Tendsto (fun n => (μ n).map g) atTop (𝓝 (ν.map g)) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  change (ν.toMeasure.map g) G ≤ atTop.liminf (fun n => ((μ n).toMeasure.map g) G)
  simp_rw [Measure.map_apply hg hG.measurableSet]
  have heq : U ∩ g ⁻¹' G =ᵐ[ν.toMeasure] g ⁻¹' G := by
    filter_upwards [hν] with x hx
    simp [hx]
  rw [← measure_congr heq]
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    (hgU.isOpen_inter_preimage hU hG)).trans
  exact Filter.liminf_le_liminf (Eventually.of_forall fun n => measure_mono inter_subset_right)

private theorem continuousOn_finitePowerVector (l m : ℕ) :
    ContinuousOn (@finitePowerVector l m) {x | ∀ j, 0 < x j} := by
  apply continuousOn_pi.2
  intro k
  simp only [finitePowerVector, finitePowerSum]
  apply continuousOn_finsetSum
  intro j _
  exact ((continuous_apply j).continuousOn.inv₀ fun x hx => (hx j).ne').pow _

/-- The fixed-prefix power sums converge jointly, by continuity off the zero coordinates. -/
theorem tendsto_prefixPowerVector
    {μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)} {ν : ProbabilityMeasure (ℕ → ℝ)}
    (h : PowerSumHypotheses μ ν) (l m : ℕ) :
    Tendsto (fun N => (μ N).map (fun x => finitePowerVector m (finitePrefix l x))) atTop
      (𝓝 (ν.map (fun x => finitePowerVector m (infinitePrefix l x)))) := by
  have hU : IsOpen {x : Fin l → ℝ | ∀ j, 0 < x j} := by
    have hset : {x : Fin l → ℝ | ∀ j, 0 < x j} =
        ⋂ j : Fin l, (fun x : Fin l → ℝ => x j) ⁻¹' Ioi (0 : ℝ) := by
      ext x
      simp
    rw [hset]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j)
  have hν : ∀ᵐ x ∂(ν.map (infinitePrefix l)).toMeasure, ∀ j, 0 < x j := by
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff (measurable_infinitePrefix l).aemeasurable hU.measurableSet]
    exact h.2.1.mono fun x hx j => hx.2 j.val
  convert tendsto_map_of_continuousOn_conull (h.2.2.1 l) (measurable_finitePowerVector l m)
    hU (continuousOn_finitePowerVector l m) hν using 1
  · funext N
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map (measurable_finitePowerVector l m) (measurable_finitePrefix N l)).symm
  · congr 1
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map (measurable_finitePowerVector l m) (measurable_infinitePrefix l)).symm

/-- The power sum in a finite row splits into its prefix and the omitted entries. -/
private theorem finitePowerSum_prefix_split {l n : ℕ} (x : Fin (l + n) → ℝ) (k : ℕ) :
    finitePowerSum k x = finitePowerSum k (finitePrefix l x) +
      finitePowerSum k (fun j : Fin n => x (Fin.natAdd l j)) := by
  unfold finitePowerSum
  rw [Fin.sum_univ_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [finitePrefix, dite_eq_left
    (j.isLt.trans_le (Nat.le_add_right l n)), Fin.castAdd]
  rfl

private def finiteFirstTail {N : ℕ} (l : ℕ) (x : Fin N → ℝ) : ℝ :=
  finitePowerSum 1 x - finitePowerSum 1 (finitePrefix l x)

private theorem finitePrefix_sub_le {N l : ℕ} (hl : l ≤ N) (x : Fin N → ℝ)
    (hx : ∀ j, 0 < x j) (k : ℕ) :
    0 ≤ finitePowerSum (k + 1) x - finitePowerSum (k + 1) (finitePrefix l x) ∧
      finitePowerSum (k + 1) x - finitePowerSum (k + 1) (finitePrefix l x) ≤
        finiteFirstTail l x ^ (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [finiteFirstTail, finitePowerSum_prefix_split x 1, finitePowerSum_prefix_split x (k + 1)]
  simp only [add_sub_cancel_left]
  exact ⟨Finset.sum_nonneg fun j _ => pow_nonneg (inv_nonneg.mpr (hx _).le) _,
    finitePowerSum_le_first_pow _ (fun j => hx _) k⟩

private theorem finiteFirstTail_nonneg {N l : ℕ} (hl : l ≤ N) (x : Fin N → ℝ)
    (hx : ∀ j, 0 < x j) : 0 ≤ finiteFirstTail l x :=
  (finitePrefix_sub_le hl x hx 0).1

private theorem tendsto_infinitePrefixPowerSum (x : ℕ → ℝ) (hx : ∀ j, 0 < x j)
    (k : ℕ) (hk : infinitePowerSumENNReal k x ≠ ∞) :
    Tendsto (fun l => finitePowerSum k (infinitePrefix l x)) atTop
      (𝓝 (infinitePowerSum k x)) := by
  have h := (ENNReal.continuousAt_toReal hk).tendsto.comp
    (ENNReal.tendsto_nat_tsum (fun j => ENNReal.ofReal ((x j)⁻¹ ^ k)))
  refine h.congr fun l => ?_
  simp only [Function.comp_apply, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr (hx _).le) _)]
  exact (Fin.sum_univ_eq_sum_range (fun j => (x j)⁻¹ ^ k) l).symm

private theorem tendsto_ae_infinitePrefixPowerVector
    {μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)} {ν : ProbabilityMeasure (ℕ → ℝ)}
    (h : PowerSumHypotheses μ ν) (m : ℕ) :
    ∀ᵐ x ∂ν.toMeasure, Tendsto (fun l => finitePowerVector m (infinitePrefix l x)) atTop
      (𝓝 (infinitePowerVector m x)) := by
  filter_upwards [h.2.1, ae_all_iff.mpr (ae_infinitePowerSum_lt_top h)] with x hx hfinite
  exact tendsto_pi_nhds.2 fun k =>
    tendsto_infinitePrefixPowerSum x hx.2 (k.val + 1) (hfinite k.val).ne

private theorem firstPrefix_lintegral_le_liminf
    {μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)} {ν : ProbabilityMeasure (ℕ → ℝ)}
    (h : PowerSumHypotheses μ ν) (l : ℕ) :
    (∫⁻ x, ENNReal.ofReal (finitePowerSum 1 (infinitePrefix l x)) ∂ν.toMeasure) ≤
      atTop.liminf (fun N =>
        ∫⁻ x, ENNReal.ofReal (finitePowerSum 1 (finitePrefix l x)) ∂(μ N).toMeasure) := by
  let f : (Fin 1 → ℝ) → ℝ := fun y => max 0 (y 0)
  have hf : Continuous f := continuous_const.max (continuous_apply 0)
  have h' := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hf (fun y => le_max_left _ _) (fun G hG =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_prefixPowerVector h l 1) hG)
  simp only [ProbabilityMeasure.toMeasure_map] at h'
  have hlimit :
      (∫⁻ y, ENNReal.ofReal (f y) ∂(ν.toMeasure.map
        (fun x => finitePowerVector 1 (infinitePrefix l x)))) =
      ∫⁻ x, ENNReal.ofReal (f (finitePowerVector 1 (infinitePrefix l x))) ∂ν.toMeasure :=
    lintegral_map hf.measurable.ennreal_ofReal
      ((measurable_finitePowerVector l 1).comp (measurable_infinitePrefix l))
  have he (N : ℕ) :
      (∫⁻ y, ENNReal.ofReal (f y) ∂((μ N).toMeasure.map
        (fun x => finitePowerVector 1 (finitePrefix l x)))) =
      ∫⁻ x, ENNReal.ofReal (f (finitePowerVector 1 (finitePrefix l x))) ∂(μ N).toMeasure :=
    lintegral_map hf.measurable.ennreal_ofReal
      ((measurable_finitePowerVector l 1).comp (measurable_finitePrefix N l))
  rw [hlimit] at h'
  simp_rw [he] at h'
  have hf_eq (p : Fin 1 → ℝ) : ENNReal.ofReal (f p) = ENNReal.ofReal (p 0) := by
    simp only [f, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right (zero_le : 0 ≤ ENNReal.ofReal (p 0))]
  simpa only [hf_eq, finitePowerVector, Fin.val_zero, zero_add] using h'

private theorem tendsto_lintegral_infinitePrefixFirstPower
    {ν : ProbabilityMeasure (ℕ → ℝ)} (hν : ∀ᵐ x ∂ν.toMeasure, ∀ j, 0 < x j) :
    Tendsto (fun l => ∫⁻ x, ENNReal.ofReal (finitePowerSum 1 (infinitePrefix l x))
      ∂ν.toMeasure) atTop (𝓝 (∫⁻ x, infinitePowerSumENNReal 1 x ∂ν.toMeasure)) := by
  let f (l : ℕ) (x : ℕ → ℝ) := ∑ j ∈ Finset.range l, ENNReal.ofReal ((x j)⁻¹)
  have hf l : Measurable (f l) :=
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).inv.ennreal_ofReal
  have hm : Monotone f := fun l L h x =>
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hi : Monotone (fun l => ∫⁻ x, f l x ∂ν.toMeasure) :=
    fun _ _ h => lintegral_mono (hm h)
  have hlim : (⨆ l, ∫⁻ x, f l x ∂ν.toMeasure) =
      ∫⁻ x, infinitePowerSumENNReal 1 x ∂ν.toMeasure := by
    rw [← lintegral_iSup hf hm]
    apply lintegral_congr
    intro x
    simpa only [infinitePowerSumENNReal, pow_one, f] using
      (ENNReal.tsum_eq_iSup_nat (f := fun j => ENNReal.ofReal ((x j)⁻¹))).symm
  rw [← hlim]
  refine (tendsto_atTop_iSup hi).congr fun l => lintegral_congr_ae ?_
  filter_upwards [hν] with x hx
  simp only [finitePowerSum, infinitePrefix, pow_one]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (x j)⁻¹)]
  exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => inv_nonneg.mpr (hx j).le)).symm

private theorem finitePrefix_nonneg {N l : ℕ} (x : Fin N → ℝ) (hx : ∀ j, 0 < x j) :
    ∀ j, 0 ≤ finitePrefix l x j := by
  intro j
  unfold finitePrefix
  split
  · exact (hx _).le
  · exact le_rfl

private theorem eventually_toReal_sub_lt_of_le_liminf {a : ℝ≥0∞} {v : ℕ → ℝ≥0∞}
    (ha : a ≠ ∞) (h : a ≤ atTop.liminf v) (hv : ∀ᶠ n in atTop, v n ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, a.toReal - δ < (v n).toReal := by
  by_cases hh : a.toReal - δ < 0
  · exact Eventually.of_forall fun n => hh.trans_le ENNReal.toReal_nonneg
  have hpos : 0 < a.toReal := by linarith
  have haa : ENNReal.ofReal (a.toReal - δ) < a := by
    calc
      _ < ENNReal.ofReal a.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)
      _ = a := ENNReal.ofReal_toReal ha
  filter_upwards [eventually_lt_of_lt_liminf (haa.trans_le h), hv] with n hn hfinite
  simpa only [ENNReal.toReal_ofReal (le_of_not_gt hh)] using
    (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfinite).2 hn

/-- The first-moment identity controls the expected omitted first inverse powers. -/
private theorem eventually_small_finiteFirstTail
    {μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)} {ν : ProbabilityMeasure (ℕ → ℝ)}
    (h : PowerSumHypotheses μ ν) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l in atTop, ∀ᶠ N in atTop, Integrable (finiteFirstTail l) (μ N).toMeasure ∧
      (∫ x, finiteFirstTail l x ∂(μ N).toMeasure) < δ := by
  let A := ∫⁻ x, infinitePowerSumENNReal 1 x ∂ν.toMeasure
  let T (N : ℕ) := ∫⁻ x, ENNReal.ofReal (finitePowerSum 1 x) ∂(μ N).toMeasure
  let P (l N : ℕ) := ∫⁻ x, ENNReal.ofReal (finitePowerSum 1 (finitePrefix l x)) ∂(μ N).toMeasure
  let L (l : ℕ) := ∫⁻ x, ENNReal.ofReal (finitePowerSum 1 (infinitePrefix l x)) ∂ν.toMeasure
  have ha : A < ∞ := h.2.2.2.1
  have ht : Tendsto T atTop (𝓝 A) := h.2.2.2.2
  have hl : Tendsto L atTop (𝓝 A) :=
    tendsto_lintegral_infinitePrefixFirstPower (h.2.1.mono fun _ hx => hx.2)
  have hlfin (l : ℕ) : L l ≠ ∞ := by
    apply ne_top_of_le_ne_top ha.ne
    apply lintegral_mono_ae
    filter_upwards [h.2.1] with x hx
    simp only [finitePowerSum, infinitePrefix, pow_one]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (x j)⁻¹)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => inv_nonneg.mpr (hx.2 j).le)]
    simpa only [infinitePowerSumENNReal, pow_one] using
      (ENNReal.sum_le_tsum (f := fun j => ENNReal.ofReal ((x j)⁻¹)) (Finset.range l))
  have htfin := ht.eventually_lt_const ha
  have htReal := (ENNReal.continuousAt_toReal ha.ne).tendsto.comp ht
  have hlReal := (ENNReal.continuousAt_toReal ha.ne).tendsto.comp hl
  filter_upwards [hlReal.eventually_const_lt (show A.toReal - δ / 3 < A.toReal by linarith)]
    with l hlarge
  have hp_le (N : ℕ) (hlN : l ≤ N) : P l N ≤ T N := by
    apply lintegral_mono_ae
    filter_upwards [h.1 N] with x hx
    exact ENNReal.ofReal_le_ofReal (sub_nonneg.mp (finiteFirstTail_nonneg hlN x hx.2))
  have hpfin : ∀ᶠ N in atTop, P l N ≠ ∞ := by
    filter_upwards [eventually_ge_atTop l, htfin] with N hlN hT
    exact ((hp_le N hlN).trans_lt hT).ne
  have hpReal := eventually_toReal_sub_lt_of_le_liminf (hlfin l)
    (firstPrefix_lintegral_le_liminf h l) hpfin (show 0 < δ / 3 by positivity)
  filter_upwards [eventually_ge_atTop l, htfin, hpReal,
    htReal.eventually_lt_const (show A.toReal < A.toReal + δ / 3 by linarith)]
    with N hlN hT hP hUpper
  have htot_nn : 0 ≤ᵐ[(μ N).toMeasure] finitePowerSum 1 := by
    filter_upwards [h.1 N] with x hx
    exact nonneg_finitePowerSum 1 x fun j => (hx.2 j).le
  have hpref_nn : 0 ≤ᵐ[(μ N).toMeasure] (fun x => finitePowerSum 1 (finitePrefix l x)) := by
    filter_upwards [h.1 N] with x hx
    exact nonneg_finitePowerSum 1 _ (finitePrefix_nonneg x hx.2)
  have htot_int : Integrable (finitePowerSum 1) (μ N).toMeasure :=
    ⟨(measurable_finitePowerSum N 1).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal htot_nn).2 hT⟩
  have hpref_meas := (measurable_finitePowerSum l 1).comp (measurable_finitePrefix N l)
  have hpref_int : Integrable (fun x => finitePowerSum 1 (finitePrefix l x)) (μ N).toMeasure :=
    ⟨hpref_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpref_nn).2 ((hp_le N hlN).trans_lt hT)⟩
  refine ⟨htot_int.sub hpref_int, ?_⟩
  unfold finiteFirstTail
  rw [integral_sub htot_int hpref_int,
    integral_eq_lintegral_of_nonneg_ae htot_nn htot_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hpref_nn hpref_int.aestronglyMeasurable]
  change (T N).toReal - (P l N).toReal < δ
  change A.toReal - δ / 3 < (L l).toReal at hlarge
  change (L l).toReal - δ / 3 < (P l N).toReal at hP
  change (T N).toReal < A.toReal + δ / 3 at hUpper
  linarith

private theorem integrable_boundedContinuous_comp
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : BoundedContinuousFunction E ℝ) {g : Ω → E} (hg : Measurable g) :
    Integrable (fun x => f (g x)) μ :=
  Integrable.of_bound (f.continuous.measurable.comp hg).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x => f.norm_coe_le_norm (g x))

private theorem dist_finitePrefix_integral_le
    {N l m : ℕ} (μ : ProbabilityMeasure (Fin N → ℝ)) (hl : l ≤ N)
    (hμ : ∀ᵐ x ∂μ.toMeasure, ∀ j, 0 < x j) (f : BoundedContinuousFunction (Fin m → ℝ) ℝ)
    {K : NNReal} (hf : LipschitzWith K f) (ht : Integrable (finiteFirstTail l) μ.toMeasure) :
    dist (∫ x, f (finitePowerVector m x) ∂μ.toMeasure)
      (∫ x, f (finitePowerVector m (finitePrefix l x)) ∂μ.toMeasure) ≤
      max (K : ℝ) (2 * ‖f‖) * (∫ x, finiteFirstTail l x ∂μ.toMeasure) := by
  let C := max (K : ℝ) (2 * ‖f‖)
  have hf1 := integrable_boundedContinuous_comp (μ := μ.toMeasure) f
    (measurable_finitePowerVector N m)
  have hf2 : Integrable (fun x => f (finitePowerVector m (finitePrefix l x))) μ.toMeasure :=
    integrable_boundedContinuous_comp f
      ((measurable_finitePowerVector l m).comp (measurable_finitePrefix N l))
  rw [dist_eq_norm, ← integral_sub hf1 hf2, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (ht.const_mul C)
  filter_upwards [hμ] with x hx
  let t := finiteFirstTail l x
  have htn : 0 ≤ t := finiteFirstTail_nonneg hl x hx
  by_cases hs : t ≤ 1
  · have hd : dist (finitePowerVector m x) (finitePowerVector m (finitePrefix l x)) ≤ t := by
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg htn]
      intro k
      change ‖finitePowerSum (k.val + 1) x -
        finitePowerSum (k.val + 1) (finitePrefix l x)‖ ≤ t
      obtain ⟨hn, hb⟩ := finitePrefix_sub_le hl x hx k.val
      rw [Real.norm_of_nonneg hn]
      exact hb.trans (pow_le_of_le_one htn hs (Nat.succ_ne_zero _))
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul_of_le hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htn)
  · calc
      _ ≤ ‖f (finitePowerVector m x)‖ + ‖f (finitePowerVector m (finitePrefix l x))‖ :=
        norm_sub_le _ _
      _ ≤ 2 * ‖f‖ := by
        rw [two_mul]
        exact add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
      _ ≤ C := le_max_right _ _
      _ ≤ C * t := by
        have hc : 0 ≤ C := (NNReal.coe_nonneg K).trans (le_max_left _ _)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge hs) hc

private theorem tendsto_finitePrefix_testIntegral
    {μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)} {ν : ProbabilityMeasure (ℕ → ℝ)}
    (h : PowerSumHypotheses μ ν) (l m : ℕ) (f : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun N => ∫ x, f (finitePowerVector m (finitePrefix l x)) ∂(μ N).toMeasure)
      atTop (𝓝 (∫ x, f (finitePowerVector m (infinitePrefix l x)) ∂ν.toMeasure)) := by
  have H := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_prefixPowerVector h l m) f
  have he (N : ℕ) :
      (∫ y, f y ∂((μ N).map (fun x => finitePowerVector m (finitePrefix l x))).toMeasure) =
      ∫ x, f (finitePowerVector m (finitePrefix l x)) ∂(μ N).toMeasure :=
    integral_map ((measurable_finitePowerVector l m).comp
      (measurable_finitePrefix N l)).aemeasurable f.continuous.measurable.aestronglyMeasurable
  have hi :
      (∫ y, f y ∂(ν.map (fun x => finitePowerVector m (infinitePrefix l x))).toMeasure) =
      ∫ x, f (finitePowerVector m (infinitePrefix l x)) ∂ν.toMeasure :=
    integral_map ((measurable_finitePowerVector l m).comp
      (measurable_infinitePrefix l)).aemeasurable f.continuous.measurable.aestronglyMeasurable
  simpa only [he, hi] using H

private theorem tendsto_infinitePrefix_testIntegral
    {μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)} {ν : ProbabilityMeasure (ℕ → ℝ)}
    (h : PowerSumHypotheses μ ν) (m : ℕ) (f : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun l => ∫ x, f (finitePowerVector m (infinitePrefix l x)) ∂ν.toMeasure)
      atTop (𝓝 (∫ x, f (infinitePowerVector m x) ∂ν.toMeasure)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (.of_forall fun l => (f.continuous.measurable.comp
      ((measurable_finitePowerVector l m).comp (measurable_infinitePrefix l))).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => f.norm_coe_le_norm _)
    (integrable_const _) ?_
  filter_upwards [tendsto_ae_infinitePrefixPowerVector h m] with x hx
  exact (f.continuous.tendsto _).comp hx

/-- Joint weak convergence of the inverse power sums, the first part of Proposition 2.1. -/
theorem tendsto_powerVector
    {μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)} {ν : ProbabilityMeasure (ℕ → ℝ)}
    (h : PowerSumHypotheses μ ν) (m : ℕ) :
    Tendsto (fun N => (μ N).map (finitePowerVector m)) atTop
      (𝓝 (ν.map (infinitePowerVector m))) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f hfBound ⟨K, hfK⟩
  let g : BoundedContinuousFunction (Fin m → ℝ) ℝ :=
    ⟨⟨f, hfK.continuous⟩, hfBound⟩
  have he (N : ℕ) :
      (∫ y, f y ∂((μ N).map (finitePowerVector m)).toMeasure) =
      ∫ x, g (finitePowerVector m x) ∂(μ N).toMeasure :=
    integral_map (measurable_finitePowerVector N m).aemeasurable
      hfK.continuous.measurable.aestronglyMeasurable
  have hi :
      (∫ y, f y ∂(ν.map (infinitePowerVector m)).toMeasure) =
      ∫ x, g (infinitePowerVector m x) ∂ν.toMeasure :=
    integral_map (measurable_infinitePowerVector m).aemeasurable
      hfK.continuous.measurable.aestronglyMeasurable
  simp only [he, hi]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := max (K : ℝ) (2 * ‖g‖)
  have hc : 0 ≤ C := (NNReal.coe_nonneg K).trans (le_max_left _ _)
  let δ := ε / (3 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hCδ : C * δ ≤ ε / 3 := by
    calc
      _ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 3 := by
        dsimp [δ]
        field_simp
  obtain ⟨l, ht, hlim⟩ := ((eventually_small_finiteFirstTail h hδ).and
    (Metric.tendsto_nhds.mp (tendsto_infinitePrefix_testIntegral h m g) (ε / 3)
      (by positivity))).exists
  filter_upwards [eventually_ge_atTop l, ht,
    Metric.tendsto_nhds.mp (tendsto_finitePrefix_testIntegral h l m g) (ε / 3)
      (by positivity)] with N hlN htail hmid
  have hnear := dist_finitePrefix_integral_le (μ N) hlN
    ((h.1 N).mono fun _ hx => hx.2) g hfK htail.1
  have hsmall :
      dist (∫ x, g (finitePowerVector m x) ∂(μ N).toMeasure)
        (∫ x, g (finitePowerVector m (finitePrefix l x)) ∂(μ N).toMeasure) ≤ ε / 3 :=
    hnear.trans ((mul_le_mul_of_nonneg_left htail.2.le hc).trans hCδ)
  let a := ∫ x, g (finitePowerVector m x) ∂(μ N).toMeasure
  let b := ∫ x, g (finitePowerVector m (finitePrefix l x)) ∂(μ N).toMeasure
  let c := ∫ x, g (finitePowerVector m (infinitePrefix l x)) ∂ν.toMeasure
  let d := ∫ x, g (infinitePowerVector m x) ∂ν.toMeasure
  change dist a d < ε
  change dist a b ≤ ε / 3 at hsmall
  change dist b c < ε / 3 at hmid
  change dist c d < ε / 3 at hlim
  calc
    dist a d ≤ dist a b + dist b d := dist_triangle a b d
    _ ≤ dist a b + (dist b c + dist c d) :=
      add_le_add_right (dist_triangle b c d) (dist a b)
    _ < ε := by linarith only [hsmall, hmid, hlim]

end

end SymplecticOrthogonal
