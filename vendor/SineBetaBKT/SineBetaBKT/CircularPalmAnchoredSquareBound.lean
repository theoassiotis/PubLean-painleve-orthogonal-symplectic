module

public import SineBetaBKT.CircularPalmAnchoredWeakLimit

/-! The same finite ordinary square bound also controls the anchored
first-test square. Squaring an ordinary pair test retains all the
nonnegative terms with a common anchor. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators CompactlySupported Topology

namespace SineBetaBKT.CircularPalm

local notation "L" => (2*Real.pi)

private theorem anchorLagPowerSum_two_le {N : ℕ} (c : ℝ) (g h : ℝ →C_c ℝ)
    (hg : ∀ u, 0 ≤ g u) (hh : ∀ u, 0 ≤ h u) (θ : Fin N → ℝ) :
    anchorLagPowerSum 2 c (g*g) h θ ≤ (anchorLagSum c g h θ)^2 := by
  unfold anchorLagPowerSum anchorLagSum
  let A (j : Fin N) := g (c*θ j)*(∑ k : Fin N, if k=j then 0 else h (c*(θ k-θ j)))
  have he : (∑ j : Fin N, (g*g) (c*θ j)*(∑ k : Fin N, if k=j then 0 else h (c*(θ k-θ j)))^2) =
      ∑ j : Fin N, (A j)^2 := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [A,CompactlySupportedContinuousMap.mul_apply,mul_pow,pow_two (g _)]
  rw [he]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ =>
    mul_nonneg (hg _) (Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hh]))

private theorem integrable_anchored_square (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) (f : ℝ →C_c ℝ) :
    Integrable (fun θ => (∑ j : Fin n, f (c*θ j))^2) (anchoredMeasure n β) := by
  let _ : IsFiniteMeasure (anchoredMeasure n β) := anchoredMeasure_isFinite n hβ
  let H := ‖f.toBoundedContinuousFunction‖
  have hC : Continuous (fun θ : Fin n → ℝ => ∑ j : Fin n, f (c*θ j)) := by
    apply continuous_finsetSum
    intro j _
    exact f.continuous.comp (continuous_const.mul (continuous_apply j))
  apply (integrable_const (((n:ℝ)*H)^2)).mono' (hC.pow 2).aestronglyMeasurable
  exact ae_of_all _ fun θ => by
    change ‖(∑ j : Fin n, f (c*θ j))^2‖ ≤ _
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      _ ≤ ∑ j : Fin n, ‖f (c*θ j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, H := Finset.sum_le_sum fun _ _ => f.toBoundedContinuousFunction.norm_coe_le_norm _
      _ = _ := by simp

/-- The ordinary order-two test square bound supplies the anchored
order-one bound after exact finite tag rotation and dilation. -/
theorem hasAnchoredCompactPointSquareBound_of_circular
    {β : ℝ} (hβ : 0 < β) (hSq : HasCircularCompactPairSquareBound β) :
    HasAnchoredCompactPointSquareBound β := by
  intro f hf
  obtain ⟨B,hB⟩ := f.hasCompactSupport.bddAbove_image continuous_abs.continuousOn
  let R := max B 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨q,hOne,_,hqc,hqRange⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc : IsCompact (Icc (-(2*R)) (2*R)))
    (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
  let g : ℝ →C_c ℝ := ⟨q,hqc⟩
  have hg (r : ℝ) : 0 ≤ g r := (hqRange r).1
  have hgOne (r : ℝ) (hr : |r| ≤ 2*R) : g r = 1 := hOne (abs_le.mp hr)
  have hgI : 0 < ∫ r, (g*g) r :=
    integral_pos_of_integrable_nonneg_nonzero (g*g).continuous
      ((g*g).continuous.integrable_of_hasCompactSupport (g*g).hasCompactSupport)
      (fun r => mul_nonneg (hg r) (hg r)) (x := 0)
      (by change g 0*g 0 ≠ 0; rw [hgOne 0 (by simpa only [abs_zero] using (show 0 ≤ 2*R by positivity))]; norm_num)
  let K := L⁻¹*(∫ r, (g*g) r)
  have hK : 0 < K := mul_pos (inv_pos.mpr Real.two_pi_pos) hgI
  let F := lagPairTest L Real.two_pi_pos.ne' g g
  obtain ⟨M,hM,hbound⟩ := hSq F (fun z => mul_nonneg (hg _) (hg _))
  let H := ‖f.toBoundedContinuousFunction‖
  refine ⟨H^2*(M/K), mul_nonneg (sq_nonneg _) (div_nonneg hM hK.le), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_test_inside (g*g), eventually_test_inside g,
    (tendsto_add_atTop_nat 1).eventually hbound] with n hn hgn hlag hOrd
  let c : ℝ := ((n+1:ℕ):ℝ)
  let J := fun θ : Fin n → ℝ => ∑ j : Fin n, g (c*θ j)
  let Q := circularAngleMeasure (n+1) β
  have hJI : Integrable (fun θ => (J θ)^2) (anchoredMeasure n β) :=
    integrable_anchored_square n hβ c g
  have hJB : (∫ θ, (J θ)^2 ∂anchoredMeasure n β) ≤ M/K := by
    apply (le_div_iff₀ hK).2
    rw [mul_comm]
    change K*(∫ θ, (J θ)^2 ∂anchoredMeasure n β) ≤ M
    rw [show K*(∫ θ, (J θ)^2 ∂anchoredMeasure n β) =
      ∫ θ, anchorLagPowerSum 2 c (g*g) g θ ∂Q from
      (integral_anchorLagPowerSum_eq n hβ 2 (g*g) g hgn hlag).symm]
    refine (integral_mono_ae (integrable_anchorLagPowerSum hβ 2 c (g*g) g) hOrd.1 ?_).trans hOrd.2
    filter_upwards [circularAngleMeasure_ae_injective (n+1) hβ] with θ hθ
    rw [pairSum_lagPairTest_of_injective hθ]
    exact anchorLagPowerSum_two_le c g g hg hg θ
  have hcompare (θ : Fin n → ℝ) (j : Fin n) : f ((n:ℝ)*θ j) ≤ H*g (c*θ j) := by
    by_cases hz : f ((n:ℝ)*θ j) = 0
    · rw [hz]
      exact mul_nonneg (norm_nonneg _) (hg _)
    have hRθ : |(n:ℝ)*θ j| ≤ R :=
      (hB (mem_image_of_mem _ (subset_tsupport _ hz))).trans (le_max_left _ _)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hcc : c ≤ 2*(n:ℝ) := by
      dsimp [c]
      push_cast
      linarith
    have hx : |c*θ j| ≤ 2*R := by
      rw [abs_mul, abs_of_nonneg (by dsimp [c]; positivity)]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hRθ
      calc
        _ ≤ (2*(n:ℝ))*|θ j| := mul_le_mul_of_nonneg_right hcc (abs_nonneg _)
        _ ≤ 2*R := by linarith
    rw [hgOne _ hx, mul_one, ← Real.norm_of_nonneg (hf _)]
    exact f.toBoundedContinuousFunction.norm_coe_le_norm _
  have hI := integrable_anchored_square n hβ n f
  refine ⟨hI, (integral_mono hI (hJI.const_mul (H^2)) (fun θ => ?_)).trans ?_⟩
  · rw [← mul_pow]
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hf _) _ 2
    rw [show J θ = ∑ j : Fin n, g (c*θ j) from rfl, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hcompare θ j
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hJB (sq_nonneg _)

end SineBetaBKT.CircularPalm
