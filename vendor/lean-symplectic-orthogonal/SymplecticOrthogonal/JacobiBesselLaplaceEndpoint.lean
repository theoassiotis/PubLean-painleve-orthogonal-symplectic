module

public import SymplecticOrthogonal.LaplaceJets
import SymplecticOrthogonal.Proposition2_5

/-! Zero-time integrability and right limits for the mixed moments. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

theorem norm_exp_neg_mul_weight_le {p w t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    ‖Real.exp (-t * p) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hp))

/-- Multiplying by the nonnegative-time Laplace factor preserves integrability. -/
theorem integrable_exp_neg_mul_weight {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p w : X → ℝ} (hp : Measurable p) (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hw : Integrable w μ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => Real.exp (-t * p x) * w x) μ :=
  hw.norm.mono' (((hp.const_mul (-t)).exp).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (hp₀.mono fun _ hx => norm_exp_neg_mul_weight_le hx ht)

/-- An integrable weight provides a single majorant for the right limit at zero. -/
theorem continuousWithinAt_exp_neg_mul_weight_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p w : X → ℝ} (hp : Measurable p) (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hw : Integrable w μ) :
    ContinuousWithinAt (fun t => ∫ x, Real.exp (-t * p x) * w x ∂μ) (Ici 0) 0 := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖w x‖)
  · exact Eventually.of_forall fun t =>
      ((hp.const_mul (-t)).exp).aestronglyMeasurable.mul hw.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hp₀.mono fun _ hx => norm_exp_neg_mul_weight_le hx ht
  · exact hw.norm
  · exact ae_of_all _ fun x => (show Continuous (fun t : ℝ => Real.exp (-t * p x) * w x) by
      fun_prop).continuousWithinAt.tendsto

/-- A positive-time identity with a right-continuous integral identifies the
right limit of its whole expression at zero. -/
theorem extendsFromPositive_of_continuousWithinAt {R F : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 < t → R t = F t) (hF : ContinuousWithinAt F (Ici 0) 0) :
    ExtendsFromPositive R F := by
  refine ⟨h, (hF.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h t ht).symm

/-- The real moment cutoff also gives the zero-time limit in (75). -/
theorem tendsto_powerSumLaplaceIntegrand_zero {a b : ℝ}
    (ha : 0 < a) (hb : -1 < b) {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    {k : ℕ} (n : Fin k → ℕ) (r : ℕ) (hW : ((r + insertionWeight n : ℕ) : ℝ) < a + 1) :
    (∀ N : ℕ, Integrable (fun x => powerSumLaplaceIntegrand n r 0
      (fun j => scaledJacobiPowerSum (j.val + 1) x)) (jacobiLaw N a b)) ∧
    Integrable (fun ω => powerSumLaplaceIntegrand n r 0
      (fun j => besselPowerSum (j.val + 1) ω)) ν.toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, powerSumLaplaceIntegrand n r 0
      (fun j => scaledJacobiPowerSum (j.val + 1) x) ∂jacobiLaw N a b) atTop
      (𝓝 (∫ ω, powerSumLaplaceIntegrand n r 0
        (fun j => besselPowerSum (j.val + 1) ω) ∂ν.toMeasure)) := by
  let h : Fin (k + 1) → ℝ := Fin.cons (r : ℝ) fun i : Fin k => (n i : ℝ)
  have hh (i : Fin (k + 1)) : 0 ≤ h i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h]
    · simp [h]
  have hw : momentWeight h = ((r + insertionWeight n : ℕ) : ℝ) := by
    simp [momentWeight, h, insertionWeight, Fin.sum_univ_succ, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
  have heq (z : Fin (k + 1) → ℝ) :
      powerSumLaplaceIntegrand n r 0 z = powerMoment h z := by
    simp [powerSumLaplaceIntegrand, powerMoment, h, Fin.prod_univ_succ, Real.rpow_natCast]
  simp_rw [heq]
  exact (jacobi_powerSumConvergence_of_inputs_with_support proposition2_1 jacobiOrderedHardEdge
    jacobi_firstInverseMean jacobi_uniformInverseMean
    (fun _ _ ha hν => ae_besselPoint_strictMono_pos hν
      (ae_alphaPlus_pos_of_isBesselLaw (by linarith) hν))
    bessel_firstInverseMean a b ν ha hb hν _).2 h hh (hw.trans_lt hW)

/-- At zero time the same rank normalization yields the unregularized Bessel
moment on the whole open moment domain. -/
theorem tendsto_jacobiMixed_zero {a b : ℝ} (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    {k : ℕ} (n : Fin k → ℕ) (hW : (insertionWeight n : ℝ) - 1 < a) :
    Tendsto (fun N : ℕ => jacobiMixed N a b n 0 / (N : ℝ) ^ (2 * derivativeBound n))
      atTop (𝓝 (besselMixed ν n 0)) := by
  have hw : ((0 + insertionWeight n : ℕ) : ℝ) < a + 1 := by simpa using (sub_lt_iff_lt_add.mp hW)
  have h := (tendsto_powerSumLaplaceIntegrand_zero ha hb hν n 0 hw).2.2
  simp_rw [jacobiMixed_div_rank_eq_integral]
  simpa only [powerSumLaplaceIntegrand, besselMixed, besselMixedIntegrand, Fin.val_zero, zero_add,
    Fin.val_succ, pow_zero, mul_one] using h

/-- The unregularized Bessel moment controls all nonnegative Laplace times
and determines the right limit at zero in Theorem 1.6. -/
theorem besselMixed_endpoint {a : ℝ} (ha : 0 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    {k : ℕ} (n : Fin k → ℕ) (hW : (insertionWeight n : ℝ) - 1 < a) :
    (∀ t : ℝ, 0 ≤ t → Integrable (besselMixedIntegrand n t) ν.toMeasure) ∧
    ContinuousWithinAt (besselMixed ν n) (Ici 0) 0 := by
  have hw : ((0 + insertionWeight n : ℕ) : ℝ) < a + 1 := by simpa using (sub_lt_iff_lt_add.mp hW)
  have h := (tendsto_powerSumLaplaceIntegrand_zero ha (b := 0) (by norm_num) hν n 0 hw).2.1
  have hI : Integrable (fun ω => ∏ i, besselPowerSum (i.val + 2) ω ^ n i) ν.toMeasure := by
    simpa only [powerSumLaplaceIntegrand, Fin.val_succ, neg_zero, zero_mul, Real.exp_zero,
      pow_zero, one_mul] using h
  have hp := measurable_besselPowerSum 1
  have hp₀ : ∀ᵐ ω ∂ν.toMeasure, 0 ≤ besselPowerSum 1 ω :=
    ae_of_all _ fun _ => ENNReal.toReal_nonneg
  exact ⟨fun _ ht => integrable_exp_neg_mul_weight hp hp₀ hI ht,
    continuousWithinAt_exp_neg_mul_weight_integral hp hp₀ hI⟩

private theorem integrable_jacobi_unweightedMixed (N : ℕ) {k : ℕ}
    {a b : ℝ} (hb : -1 < b) (n : Fin k → ℕ) (hW : (insertionWeight n : ℝ) - 1 < a) :
    Integrable (fun x => ∏ i, finitePowerSum (i.val + 2) x ^ n i) (jacobiLaw N a b) := by
  have hunscaled : Integrable (fun x => finitePowerSum 1 x ^ insertionWeight n)
      (jacobiLaw N a b) :=
    (integrable_jacobi_firstPower_rpow N (Nat.cast_nonneg (insertionWeight n))
      (sub_lt_iff_lt_add.mp hW) hb).congr
      (ae_of_all _ fun x => Real.rpow_natCast (finitePowerSum 1 x) (insertionWeight n))
  refine hunscaled.mono'
    (Finset.measurable_prod _ fun i _ =>
      (measurable_finitePowerSum N (i.val + 2)).pow_const (n i)).aestronglyMeasurable ?_
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  have hnn (j : ℕ) := nonneg_finitePowerSum j x fun i => (hx.2 i).le
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hnn _) _)]
  calc
    _ ≤ ∏ i : Fin k, (finitePowerSum 1 x ^ (i.val + 2)) ^ n i :=
      Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hnn _) _) fun i _ =>
        pow_le_pow_left₀ (hnn _) (finitePowerSum_le_first_pow x hx.2 (i.val + 1)) _
    _ = _ := by simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, insertionWeight]

/-- The finite mixed moment is integrable up to zero time and continuous
from the right there, on the parameter range in Theorem 1.9. -/
theorem jacobiMixed_endpoint (N : ℕ) {k : ℕ} {a b : ℝ} (hb : -1 < b)
    (n : Fin k → ℕ) (hW : (insertionWeight n : ℝ) - 1 < a) :
    (∀ t : ℝ, 0 ≤ t → Integrable (jacobiMixedIntegrand n t) (jacobiLaw N a b)) ∧
    ContinuousWithinAt (jacobiMixed N a b n) (Ici 0) 0 := by
  have hI := integrable_jacobi_unweightedMixed N hb n hW
  have hp := measurable_scaledJacobiPowerSum N 1
  have hp₀ := ae_scaledJacobiPowerSum_one_nonneg N a b
  exact ⟨fun _ ht => integrable_exp_neg_mul_weight hp hp₀ hI ht,
    (continuousWithinAt_exp_neg_mul_weight_integral hp hp₀ hI).div_const _⟩

end SymplecticOrthogonal
