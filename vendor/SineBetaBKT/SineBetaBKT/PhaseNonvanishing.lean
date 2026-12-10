module

public import SineBetaBKT.FlowWeightMoments
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! A common full-measure event of nonvanishing for a smooth tilt derivative.
The paper's inverse moment estimate and a finite grid eliminate accidental
zeros between fixed tilt sections. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace SineBetaBKT.PhaseNonvanishing

private theorem exists_grid_point (N : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ k : Fin (N+2), |s - (k.val : ℝ)/(N+1)| ≤ 1/(N+1) := by
  have hN : (0 : ℝ) < N+1 := by positivity
  let k := ⌊s*((N : ℝ)+1)⌋₊
  have hle : (k : ℝ) ≤ s*((N : ℝ)+1) := Nat.floor_le (mul_nonneg hs.1 hN.le)
  have hlt : s*((N : ℝ)+1) < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k ≤ N+1 := by
    have hbound := mul_le_mul_of_nonneg_right hs.2 hN.le
    rw [one_mul] at hbound
    exact_mod_cast hle.trans hbound
  refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
  change |s - (k : ℝ)/(N+1)| ≤ 1/(N+1)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hN).mpr hle))]
  apply (le_div_iff₀ hN).mpr
  rw [sub_mul, div_mul_cancel₀ _ hN.ne']
  linarith only [hlt]

private theorem grid_point_mem (N : ℕ) (k : Fin (N+2)) :
    (k.val : ℝ)/(N+1) ∈ Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N+1 := by positivity
  refine ⟨by positivity, (div_le_one hN).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ k.isLt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem near_zero_probability {F : Ω → ℝ} (hF : ∀ᵐ w ∂P, F w ≠ 0)
    (C : ℝ) (hI : Integrable (fun w => (|F w|⁻¹)^2) P)
    (hm : (∫ w, (|F w|⁻¹)^2 ∂P) ≤ C) {ε : ℝ} (hε : 0 < ε) :
    P.real {w | |F w| ≤ ε} ≤ C * ε^2 := by
  have hsub : {w | |F w| ≤ ε} ≤ᵐ[P] {w | (ε⁻¹)^2 ≤ (|F w|⁻¹)^2} := by
    filter_upwards [hF] with w hw
    intro h
    exact pow_le_pow_left₀ (inv_nonneg.mpr hε.le) (inv_anti₀ (abs_pos.mpr hw) h) 2
  have hp := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub))
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun w => sq_nonneg (|F w|⁻¹)) hI ((ε⁻¹)^2)
  have hle := (mul_le_mul_of_nonneg_left hp (sq_nonneg (ε⁻¹))).trans (hMarkov.trans hm)
  have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ε)
  change (ε⁻¹)^2 * P.real {w | |F w| ≤ ε} * ε^2 ≤ C * ε^2 at hmul
  rw [show ((ε⁻¹)^2 * P.real {w | |F w| ≤ ε}) * ε^2 = P.real {w | |F w| ≤ ε} by
    rw [mul_comm ((ε⁻¹)^2), mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, mul_one]] at hmul
  exact hmul

/-- Pointwise a.s. nonvanishing and a uniform inverse second moment give
simultaneous nonvanishing on the full unit interval if the sample functions
are locally Lipschitz there with a finite sample-wise bound. -/
theorem ae_nonvanishing_of_inverse_second_moment (F : ℝ → Ω → ℝ)
    (hnz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂P, F s w ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, Integrable (fun w => (|F s w|⁻¹)^2) P ∧
      (∫ w, (|F s w|⁻¹)^2 ∂P) ≤ C)
    (hLip : ∀ᵐ w ∂P, ∃ K : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |F s w - F t w| ≤ (K : ℝ) * |s-t|) :
    ∀ᵐ w ∂P, ∀ s ∈ Icc (0 : ℝ) 1, F s w ≠ 0 := by
  let bad (K : ℕ) : Set Ω := {w |
    (∃ s ∈ Icc (0 : ℝ) 1, F s w = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |F s w - F t w| ≤ (K : ℝ)*|s-t|}
  have hbad (K : ℕ) : P (bad K) = 0 := by
    have hbound (N : ℕ) : P.real (bad K) ≤ 2*C*((K : ℝ)+1)^2 / ((N : ℝ)+1) := by
      let eps : ℝ := ((K : ℝ)+1)/((N : ℝ)+1)
      have hn : (0 : ℝ) < (N : ℝ)+1 := by positivity
      have heps : 0 < eps := by dsimp [eps]; positivity
      let A (k : Fin (N+2)) : Set Ω := {w | |F ((k.val : ℝ)/(N+1)) w| ≤ eps}
      have hcover : bad K ⊆ ⋃ k, A k := by
        rintro w ⟨⟨s, hs, hz⟩, hl⟩
        obtain ⟨k, hk⟩ := exists_grid_point N hs
        have he := hl s hs ((k.val : ℝ)/(N+1)) (grid_point_mem N k)
        rw [hz, zero_sub, abs_neg] at he
        apply mem_iUnion.2
        refine ⟨k, he.trans ?_⟩
        calc
          _ ≤ (K : ℝ)*(1/(N+1)) := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg K)
          _ ≤ eps := by dsimp [eps]; rw [mul_one_div]; gcongr; linarith
      have hA k : P.real (A k) ≤ C*eps^2 :=
        near_zero_probability (hnz _ (grid_point_mem N k)) C (hm _ (grid_point_mem N k)).1
          (hm _ (grid_point_mem N k)).2 heps
      calc
        _ ≤ P.real (⋃ k, A k) := measureReal_mono hcover
        _ ≤ ∑ k, P.real (A k) := measureReal_iUnion_fintype_le A
        _ ≤ ∑ _k : Fin (N+2), C*eps^2 := Finset.sum_le_sum fun k _ => hA k
        _ = ((N : ℝ)+2)*(C*eps^2) := by simp [mul_comm]
        _ ≤ 2*C*((K : ℝ)+1)^2 / ((N : ℝ)+1) := by
          dsimp [eps]
          rw [div_pow]
          apply (le_div_iff₀ hn).mpr
          have h : ((N : ℝ)+2) ≤ 2*((N : ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) N]
          calc
            _ ≤ (2*((N : ℝ)+1)) * (C*(((K : ℝ)+1)^2/((N : ℝ)+1)^2)) * ((N : ℝ)+1) := by
              gcongr
            _ = _ := by field_simp
    have hlim : Tendsto (fun N : ℕ => 2*C*((K : ℝ)+1)^2 / ((N : ℝ)+1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat (2*C*((K : ℝ)+1)^2)).comp (tendsto_add_atTop_nat 1)
    have hz : P.real (bad K) = 0 :=
      le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hz
  have ha : ∀ᵐ w ∂P, ∀ K : ℕ, w ∉ bad K := ae_all_iff.mpr fun K => by
    exact ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hbad K)
  filter_upwards [ha, hLip] with w hw hl s hs hz
  obtain ⟨K, hK⟩ := hl
  exact hw K ⟨⟨s, hs, hz⟩, hK⟩

/-- The sample-wise bound required by the inverse-moment grid argument follows
from continuous differentiation on a compact interval. -/
theorem ae_nonvanishing_of_contDiff_inverse_second_moment (F : ℝ → Ω → ℝ)
    (hnz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂P, F s w ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, Integrable (fun w => (|F s w|⁻¹)^2) P ∧
      (∫ w, (|F s w|⁻¹)^2 ∂P) ≤ C)
    (hsmooth : ∀ᵐ w ∂P, ContDiff ℝ 1 (fun s => F s w)) :
    ∀ᵐ w ∂P, ∀ s ∈ Icc (0 : ℝ) 1, F s w ≠ 0 := by
  apply ae_nonvanishing_of_inverse_second_moment F hnz C hC hm
  filter_upwards [hsmooth] with w hw
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hw.continuous_deriv_one.continuousOn
  let K := ⌈D⌉₊
  refine ⟨K, ?_⟩
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv (fun t => F t w) s‖ ≤ (K : ℝ) :=
    fun s hs => (hD s hs).trans (Nat.le_ceil D)
  have hdiff := hw.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  intro s hs t ht
  exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hdiff r).hasDerivAt.hasDerivWithinAt) hK ht hs

end SineBetaBKT.PhaseNonvanishing
