module

public import SineBetaBKT.CircularPalmBulkTests
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The published anchored Jacobi scaling uses the number of retained
particles. Finite Campbell uses the original rank. These two dilations
give the same compact-test limits. -/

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
      ∃ cap : ℝ →C_c ℝ, (∀ r, 0 ≤ cap r) ∧ (∀ r, |r| ≤ M → cap r = 1) := by
  obtain ⟨B,hB⟩ := f.hasCompactSupport.bddAbove_image continuous_abs.continuousOn
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨cap,hOne,_,hSupport,hRange⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc : IsCompact (Icc (-M) M))
    (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
  refine ⟨M,hM,?_,⟨⟨cap,hSupport⟩,fun r => (hRange r).1,?_
    ⟩⟩
  · intro r hr
    exact (hB (mem_image_of_mem _ (subset_tsupport _ hr))).trans (le_max_right _ _)
  · intro r hr
    exact hOne (abs_le.mp hr)

/-- Changing the finite anchored dilation from `n` to `n+1` preserves
compact-test convergence. The sole bound used is the supplied convergence
for a fixed nonnegative compact cutoff. -/
theorem anchoredPointTestLimit_of_retained_rank
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : ℝ} (hβ : 0 < β)
    (C : Ω → Configuration)
    (hLim : ∀ f : ℝ →C_c ℝ, (∀ r, 0 ≤ f r) →
      Integrable (fun w => pointSum f (C w)) μ ∧
      Tendsto (fun n : ℕ => ∫ θ, ∑ j : Fin n, f ((n:ℝ)*θ j) ∂anchoredMeasure n β)
        atTop (𝓝 (∫ w, pointSum f (C w) ∂μ))) :
    HasAnchoredPointTestLimit β μ C := by
  intro f hf
  obtain ⟨M,hM,hs,cap,hcap,hOne⟩ := exists_compact_cap f
  refine ⟨(hLim f hf).1, ?_⟩
  let I (n : ℕ) (c : ℝ) := ∫ θ, ∑ j : Fin n, f (c*θ j) ∂anchoredMeasure n β
  let J (n : ℕ) := ∫ θ, ∑ j : Fin n, cap ((n:ℝ)*θ j) ∂anchoredMeasure n β
  have hcap_lim := (hLim cap hcap).2
  let K : ℝ := 1+|∫ w, pointSum cap (C w) ∂μ|
  have hK : 0 < K := by dsimp [K]; positivity
  have hJ : ∀ᶠ n in atTop, J n ≤ K := by
    filter_upwards [(Metric.tendsto_nhds.1 hcap_lim) 1 zero_lt_one] with n hn
    rw [Real.dist_eq] at hn
    change |J n-(∫ w, pointSum cap (C w) ∂μ)| < 1 at hn
    dsimp only [K]
    linarith [(abs_lt.mp hn).2, le_abs_self (∫ w, pointSum cap (C w) ∂μ)]
  have hDiff : Tendsto (fun n : ℕ => I n ((n:ℝ)+1)-I n (n:ℝ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let η := ε/(K+1)
    have hη : 0 < η := div_pos hε (by positivity)
    have huc := (isCompact_Icc : IsCompact (Icc (-(2*M)) (2*M))).uniformContinuousOn_of_continuous
      f.continuous.continuousOn
    obtain ⟨δ,hδ,hδf⟩ := (Metric.uniformContinuousOn_iff.1 huc) η hη
    have hRate : Tendsto (fun n : ℕ => M*(n:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul M
    have hSmall : ∀ᶠ n : ℕ in atTop, M*(n:ℝ)⁻¹ < δ := hRate.eventually (eventually_lt_nhds hδ)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hSmall, hJ] with n hn hSmallN hJn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnp : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
    let dilation := 1+(n:ℝ)⁻¹
    have hDilationLo : 1 ≤ dilation := le_add_of_nonneg_right (inv_nonneg.mpr hnp.le)
    have hDilationHi : dilation ≤ 2 := by
      have hi : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn'
      dsimp [dilation]
      linarith
    have he (r : ℝ) : ‖f (dilation*r)-f r‖ ≤ η*cap r := by
      by_cases hr : |r| ≤ M
      · have h₁ : r ∈ Icc (-(2*M)) (2*M) := abs_le.mp (hr.trans (by linarith))
        have hDilationAbs : |dilation*r| = dilation*|r| := by rw [abs_mul, abs_of_nonneg (by linarith)]
        have h₂ : dilation*r ∈ Icc (-(2*M)) (2*M) := abs_le.mp (by
          rw [hDilationAbs]
          exact (mul_le_mul_of_nonneg_left hr (by linarith)).trans
            (mul_le_mul_of_nonneg_right hDilationHi hM.le))
        have hd : dist (dilation*r) r < δ := by
          rw [Real.dist_eq, show dilation*r-r = (n:ℝ)⁻¹*r by dsimp [dilation]; ring,
            abs_mul, abs_of_pos (inv_pos.mpr hnp)]
          exact (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hnp.le)).trans_lt
            (by simpa only [mul_comm] using hSmallN)
        rw [hOne r hr, mul_one]
        exact (hδf _ h₂ _ h₁ hd).le
      · have h₁ : f r = 0 := by
          by_contra hz
          exact hr (hs r hz)
        have hs' : M < |dilation*r| := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          exact (not_le.mp hr).trans_le (le_mul_of_one_le_left (abs_nonneg _) hDilationLo)
        have h₂ : f (dilation*r) = 0 := by
          by_contra hz
          exact (not_le_of_gt hs') (hs _ hz)
        simpa only [h₁,h₂,sub_zero,norm_zero] using mul_nonneg hη.le (hcap r)
    have hsc (r : ℝ) : ((n:ℝ)+1)*r = dilation*((n:ℝ)*r) := by
      dsimp [dilation]
      field_simp [hnp.ne']
    have hL1 := integrable_anchored_testSum n hβ ((n:ℝ)+1) f
    have hL2 := integrable_anchored_testSum n hβ (n:ℝ) f
    have hEnv := (integrable_anchored_testSum n hβ (n:ℝ) cap).const_mul η
    have hpt (θ : Fin n → ℝ) :
        ‖(∑ j : Fin n, f (((n:ℝ)+1)*θ j))-(∑ j : Fin n, f ((n:ℝ)*θ j))‖ ≤
          η*(∑ j : Fin n, cap ((n:ℝ)*θ j)) := by
      simp_rw [hsc]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => he ((n:ℝ)*θ j))
    have hI : ‖I n ((n:ℝ)+1)-I n (n:ℝ)‖ ≤ η*J n := by
      change ‖(∫ θ, ∑ j : Fin n, f (((n:ℝ)+1)*θ j) ∂anchoredMeasure n β) -
          (∫ θ, ∑ j : Fin n, f ((n:ℝ)*θ j) ∂anchoredMeasure n β)‖ ≤ _
      rw [← integral_sub hL1 hL2, ← integral_const_mul]
      exact norm_integral_le_of_norm_le hEnv (ae_of_all _ hpt)
    have hηK : η*K < ε := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (show 0 < K+1 by positivity)]
      nlinarith
    simpa only [dist_zero_right] using (hI.trans (mul_le_mul_of_nonneg_left hJn hη.le)).trans_lt hηK
  have hOrig : Tendsto (fun n : ℕ => I n (n:ℝ)) atTop (𝓝 (∫ w, pointSum f (C w) ∂μ)) :=
    (hLim f hf).2
  have h := hDiff.add hOrig
  have he (n : ℕ) : (I n ((n:ℝ)+1)-I n (n:ℝ))+I n (n:ℝ) =
      ∫ θ, ∑ j : Fin n, f (((n+1:ℕ):ℝ)*θ j) ∂anchoredMeasure n β := by
    rw [sub_add_cancel]
    simp only [I,Nat.cast_succ]
  simpa only [he, zero_add] using h

end SineBetaBKT.CircularPalm
