import ExchangeableArrays.PseudoJacobiNormFullRange
import Mathlib.Topology.Algebra.Order.Field

/-! The scalar norm weights in finite pseudo-Jacobi covariance and their
fixed-degree limit. -/

open CauchyMoments Filter Finset
open scoped BigOperators Topology

namespace ExchangeableArrays

noncomputable section

/-- The finite covariance weight, the product of the last `k` norm quotients. -/
def pseudoJacobiCovarianceWeight (N : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, pseudoJacobiBeta ((N : ℝ)+s) (N-j)

/-- The limiting weight after removing the rank power `N^(2*k)`. -/
def pseudoJacobiCovarianceLimitWeight (s : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, 1/((2*s+2*(j : ℝ)-1)*(2*s+2*(j : ℝ)+1))

private theorem pseudoJacobiRankL2 {N : ℕ} {s : ℝ} (hs : (1/2 : ℝ) < s) (k : ℕ) :
    ((N-k : ℕ) : ℝ) < (N : ℝ)+s-1/2 := by
  have hLe : ((N-k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N k
  linarith

/-- The finite weight is the actual quotient of squared pseudo-Jacobi norms. -/
theorem pseudoJacobiCovarianceWeight_eq_norm_ratio (N : ℕ) (s : ℝ)
    (hs : (1/2 : ℝ) < s) (k : ℕ) (hk : k ≤ N) :
    pseudoJacobiCovarianceWeight N s k =
      pseudoJacobiNorm ((N : ℝ)+s) N (by linarith) /
        pseudoJacobiNorm ((N : ℝ)+s) (N-k) (pseudoJacobiRankL2 hs k) := by
  induction k with
  | zero =>
    simp [pseudoJacobiCovarianceWeight,
      (pseudoJacobiNorm_pos ((N : ℝ)+s) N (by linarith)).ne']
  | succ k ih =>
    let A := (N : ℝ)+s
    let hL (a : ℕ) : ((N-a : ℕ) : ℝ) < A-1/2 := pseudoJacobiRankL2 hs a
    have hPos : 1 ≤ N-k := by omega
    have hEq : N-k-1 = N-(k+1) := by omega
    have hLp : ((N-k-1 : ℕ) : ℝ) < A-1/2 := by rw [hEq]; exact hL (k+1)
    have hRec : pseudoJacobiNorm A (N-k) (hL k) =
        pseudoJacobiBeta A (N-k) * pseudoJacobiNorm A (N-(k+1)) (hL (k+1)) := by
      have h := pseudoJacobiNorm_recurrence_full A (N-k) (hL k) hLp hPos
      simpa only [hEq] using h
    have hPrev : pseudoJacobiNorm A (N-k) (hL k) ≠ 0 :=
      (pseudoJacobiNorm_pos A (N-k) (hL k)).ne'
    have hNext : pseudoJacobiNorm A (N-(k+1)) (hL (k+1)) ≠ 0 :=
      (pseudoJacobiNorm_pos A (N-(k+1)) (hL (k+1))).ne'
    unfold pseudoJacobiCovarianceWeight
    rw [Finset.prod_range_succ, ← pseudoJacobiCovarianceWeight, ih (by omega)]
    change pseudoJacobiNorm A N _ / pseudoJacobiNorm A (N-k) (hL k) *
      pseudoJacobiBeta A (N-k) = pseudoJacobiNorm A N _ /
        pseudoJacobiNorm A (N-(k+1)) (hL (k+1))
    apply (eq_div_iff hNext).2
    rw [mul_assoc, ← hRec, div_mul_cancel₀ _ hPrev]

private theorem pseudoJacobiCovarianceFactor_normalized (s : ℝ) (N j : ℕ)
    (hN : 0 < N) (hj : j ≤ N) :
    pseudoJacobiBeta ((N : ℝ)+s) (N-j)/(N : ℝ)^2 =
      ((1-(j : ℝ)*(N : ℝ)⁻¹)*(1+(2*s+(j : ℝ))*(N : ℝ)⁻¹)) /
        ((2*s+2*(j : ℝ)-1)*(2*s+2*(j : ℝ)+1)) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold pseudoJacobiBeta
  rw [Nat.cast_sub hj,
    show 2*((N : ℝ)+s)-2*((N : ℝ)-(j : ℝ))-1 = 2*s+2*(j : ℝ)-1 by ring,
    show 2*((N : ℝ)+s)-2*((N : ℝ)-(j : ℝ))+1 = 2*s+2*(j : ℝ)+1 by ring,
    div_right_comm]
  congr 1
  field_simp
  ring

private theorem tendsto_pseudoJacobiCovarianceFactor (s : ℝ) (j : ℕ) :
    Tendsto (fun N : ℕ => pseudoJacobiBeta ((N : ℝ)+s) (N-j)/(N : ℝ)^2) atTop
      (𝓝 (1/((2*s+2*(j : ℝ)-1)*(2*s+2*(j : ℝ)+1)))) := by
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hLeft : Tendsto (fun N : ℕ => 1-(j : ℝ)*(N : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (hi.const_mul (j : ℝ))
  have hRight : Tendsto (fun N : ℕ => 1+(2*s+(j : ℝ))*(N : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (hi.const_mul (2*s+(j : ℝ)))
  have h := (hLeft.mul hRight).div_const ((2*s+2*(j : ℝ)-1)*(2*s+2*(j : ℝ)+1))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop j] with N hN hj
  exact (pseudoJacobiCovarianceFactor_normalized s N j hN hj).symm

/-- For a fixed degree difference, the rank-normalized covariance weight
converges to the product of its limiting factors. -/
theorem tendsto_pseudoJacobiCovarianceWeight (s : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ => pseudoJacobiCovarianceWeight N s k/(N : ℝ)^(2*k)) atTop
      (𝓝 (pseudoJacobiCovarianceLimitWeight s k)) := by
  have h := tendsto_finsetProd (range k) (fun j _ => tendsto_pseudoJacobiCovarianceFactor s j)
  refine h.congr fun N => ?_
  simp only [pseudoJacobiCovarianceWeight, Finset.prod_div_distrib, prod_const, card_range, pow_mul]

end

end ExchangeableArrays
