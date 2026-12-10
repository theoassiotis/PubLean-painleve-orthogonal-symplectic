module

public import PainleveOrthogonalSymplectic.WindowLaplace
public import PainleveOrthogonalSymplectic.KernelTailBounds
import SymplecticOrthogonal.LaplaceJets
import SymplecticOrthogonal.BesselSummability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Assembly of the Section 5 cutoff estimates and Laplace continuity. -/

open Filter MeasureTheory Set SymplecticOrthogonal InverseWishart
open scoped BigOperators ENNReal Topology

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- Absolute continuity of the quarter-scale first intensity excludes every
deterministic point, including either endpoint of the middle window. -/
public theorem ae_besselPoint_ne_fixed {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (d : ℝ) :
    ∀ᵐ ω ∂ν.toMeasure, ∀ j : ℕ, besselPoint ω j ≠ d := by
  let w : ℝ → ℝ≥0∞ := ({d} : Set ℝ).indicator (fun _ => 1)
  have hw : Measurable w := measurable_const.indicator (measurableSet_singleton d)
  have hm : positiveLebesgue (Subtype.val ⁻¹' ({d} : Set ℝ)) = 0 := by
    rw [← Measure.map_apply measurable_subtype_coe (measurableSet_singleton d), positiveLebesgue_map_coe,
      Measure.restrict_apply (measurableSet_singleton d)]
    exact measure_mono_null inter_subset_left (measure_singleton d)
  have haz : ∀ᵐ p : Positive ∂positiveLebesgue, p.val ≠ d := by
    apply ae_iff.mpr
    simpa only [not_ne_iff, preimage, mem_singleton_iff] using hm
  have he : (∫⁻ p : Positive, w p.val * ENNReal.ofReal (quarterBesselKernel a p p) ∂positiveLebesgue) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [haz] with p hp
    simp [w, hp]
  have hsum := (lintegral_besselQuarter_ennreal_weight a ha ν hν w hw).trans he
  have hS : Measurable (fun ω : Omega => ∑' j : ℕ, w (besselPoint ω j)) :=
    Measurable.tsum fun j => hw.comp ((measurable_pi_apply j).comp measurable_besselPoint)
  filter_upwards [(lintegral_eq_zero_iff hS).mp hsum] with ω hω j hj
  have hle := ENNReal.le_tsum (f := fun k => w (besselPoint ω k)) j
  have hz : w (besselPoint ω j) = 0 := le_antisymm (hle.trans_eq hω) bot_le
  simp [w, hj] at hz

/-- The first-intensity near-zero estimates apply at every allowed shape. -/
public theorem jacobiBesselNearZero {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) : JacobiBesselNearZero a b ν := by
  obtain ⟨Cj, hCj, hJ⟩ := jacobi_scaledParticle_near_zero_le_full a b ha hb
  obtain ⟨Cb, hCb, hB⟩ := besselParticle_near_zero_le_full a ha
  refine ⟨1 / 4, by norm_num, Cj, Cb, hCj.le, hCb.le, ?_, ?_⟩
  · intro δ hδ
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hJ N hN δ hδ)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hCj.le (Real.rpow_nonneg hδ.1.le _)))
  · intro δ hδ
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB ν hν δ hδ)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hCb.le (Real.rpow_nonneg hδ.1.le _)))

private theorem ofReal_inverseTailWeight (c u : ℝ) :
    ENNReal.ofReal (inverseTailWeight c u) =
      if c ≤ u then ENNReal.ofReal u⁻¹ else 0 := by
  by_cases h : c ≤ u <;> simp [inverseTailWeight, indicator, h]

private theorem lintegral_jacobiInverseTail_le {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hdiag : JacobiDiagonalBounds) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C > (0 : ℝ), ∀ N ≥ N₀, ∀ c ≥ (1 : ℝ),
      (∫⁻ x, ENNReal.ofReal (jacobiInverseTail c x) ∂jacobiLaw N a b) ≤
        ENNReal.ofReal (C * c ^ (-1 / 2 : ℝ) + 4 / (N : ℝ)) := by
  obtain ⟨N₀, hN₀, C, hC, hJ⟩ := lintegral_jacobi_inverseTail_le hdiag a b ha hb
  refine ⟨N₀, hN₀, C, hC, fun N hN c hc => ?_⟩
  simpa only [jacobiInverseTail,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => inverseTailWeight_nonneg (zero_le_one.trans hc) _),
    ofReal_inverseTailWeight] using hJ N hN c hc

private theorem lintegral_besselInverseTail_le {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) :
    ∃ C > (0 : ℝ), ∀ c ≥ (1 : ℝ),
      (∫⁻ ω, ENNReal.ofReal (besselInverseTail c ω) ∂ν.toMeasure) ≤
        ENNReal.ofReal (C * c ^ (-1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hB⟩ := lintegral_bessel_inverseTail_le a ha
  refine ⟨C, hC, fun c hc => ?_⟩
  refine le_trans ?_ (hB ν hν c hc)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_summable_alphaPlus_of_isBesselLaw ha hν] with ω hω
  have hpow (j : ℕ) : (besselPoint ω j)⁻¹ = alphaPlus ω j / 2 := inv_div _ _
  have hS : Summable fun j => (besselPoint ω j)⁻¹ := by
    simp only [hpow]
    exact hω.div_const _
  have hW := hS.of_nonneg_of_le
    (fun j => inverseTailWeight_nonneg (zero_le_one.trans hc) (besselPoint ω j)) (fun j => by
      by_cases h : c ≤ besselPoint ω j
      · simp [inverseTailWeight, indicator_of_mem (show besselPoint ω j ∈ Ici c from h)]
      · rw [inverseTailWeight, indicator_of_notMem (show besselPoint ω j ∉ Ici c from h), hpow]
        exact div_nonneg (ω.property.2.2.1 j) (by norm_num))
  unfold besselInverseTail
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun j => inverseTailWeight_nonneg (zero_le_one.trans hc) (besselPoint ω j)) hW]
  simp only [ofReal_inverseTailWeight]

/-- The Laplace-transform convergence in (150)–(159), after applying the
intermediate Jacobi diagonal estimate in Lemma 5.1. -/
public theorem tendsto_jacobiInverseSum_laplace_of_diagonal (hdiag : JacobiDiagonalBounds)
    {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {ν : ProbabilityMeasure Omega}
    (hν : IsBesselLaw a ν) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun N : ℕ => laplace (jacobiLaw N a b) jacobiInverseSum z)
      atTop (𝓝 (laplace ν.toMeasure (besselPowerSum 1) z)) := by
  have hzero := jacobiBesselNearZero ha hb hν
  have hnear := hzero
  obtain ⟨δ, hδ, Cj, Cb, _, _, hJ, hB⟩ := hnear
  obtain ⟨N₀, _, Dj, hDj, hJT⟩ := lintegral_jacobiInverseTail_le ha hb hdiag
  obtain ⟨Db, hDb, hBT⟩ := lintegral_besselInverseTail_le ha hν
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hc_lim : Tendsto (fun c : ℝ => z * (Dj + Db) * c ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, neg_mul, mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).const_mul (z * (Dj + Db))
  obtain ⟨c, hc, hc_err⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_order.mp hc_lim).2 (η / 4) (by positivity))).exists
  have he_lim : Tendsto (fun e : ℝ => (Cj + Cb) * e ^ (a + 1)) (𝓝[>] 0) (𝓝 0) := by
    have he : 0 < a + 1 := by linarith
    have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Real.zero_rpow he.ne', mul_zero] using (h.rpow_const (Or.inr he.le)).const_mul (Cj + Cb)
  have hevt : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioc 0 δ ∧ (Cj + Cb) * e ^ (a + 1) < η / 4 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
      (tendsto_order.mp he_lim).2 (η / 4) (by positivity)] with e he₀ heδ heerr
    exact ⟨⟨he₀, heδ.le⟩, heerr⟩
  obtain ⟨ε, hε, he_err⟩ := hevt.exists
  have hatom : ∀ᵐ ω ∂ν.toMeasure, ∀ j, besselPoint ω j ≠ ε ∧ besselPoint ω j ≠ c := by
    filter_upwards [ae_besselPoint_ne_fixed ha hν ε, ae_besselPoint_ne_fixed ha hν c] with ω he hc
    exact fun j => ⟨he j, hc j⟩
  have hW := tendsto_jacobiInverseWindowLaplace ha hb hν hzero hε.1 hz hatom
  have hN_lim : Tendsto (fun N : ℕ => z * (4 / (N : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).const_mul z
  filter_upwards [hJ ε hε, eventually_ge_atTop N₀, (tendsto_order.mp hN_lim).2 (η / 4) (by positivity),
    Metric.tendsto_nhds.mp hW (η / 4) (by positivity)] with N hNe hNN₀ hNerr hWerr
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hJE := jacobi_laplace_dist_window_le N ha hb hε.1.le hc₀ hz
    (add_nonneg (mul_nonneg hDj.le (Real.rpow_nonneg hc₀ _)) (by positivity)) (hJT N hNN₀ c hc)
  have hBE := bessel_laplace_dist_window_le ha hν hε.1.le hc₀ hz
    (mul_nonneg hDb.le (Real.rpow_nonneg hc₀ _)) (hBT c hc)
  have hBe := hB ε hε
  refine (dist_triangle4 _ (laplace (jacobiLaw N a b) (jacobiInverseWindow ε c) z)
    (laplace ν.toMeasure (besselInverseWindow ε c) z) _).trans_lt ?_
  rw [dist_comm (laplace ν.toMeasure (besselInverseWindow ε c) z)]
  linarith only [hJE, hBE, hNe, hBe, hNerr, hWerr, hc_err, he_err]

/-- Proposition 1.11 from the two Jacobi diagonal bounds of Lemma 5.1. -/
public theorem proposition1_11_of_jacobiDiagonalBounds (hdiag : JacobiDiagonalBounds) :
    Proposition1_11 := by
  intro a b ν ha hb hν f
  have (N : ℕ) : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  have hscale (ω : Omega) : 4 * standardBesselInverseSum ω = besselPowerSum 1 ω := by
    unfold standardBesselInverseSum
    ring
  simp_rw [hscale]
  apply tendsto_integral_boundedContinuousFunction_of_laplace_nat
    (fun N => (measurable_scaledJacobiPowerSum N 1).aemeasurable)
    (measurable_besselPowerSum 1).aemeasurable
    (fun N => ae_scaledJacobiPowerSum_one_nonneg N a b)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  intro k
  exact tendsto_jacobiInverseSum_laplace_of_diagonal hdiag ha hb hν (Nat.cast_nonneg k)

 
public theorem proposition1_11 : Proposition1_11 :=
  proposition1_11_of_jacobiDiagonalBounds jacobiDiagonalBounds

end

end PainleveOrthogonalSymplectic
