module

public import SymplecticOrthogonal.JacobiDerivativeProduct
public import SymplecticOrthogonal.JacobiElementaryLimit
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecificLimits.Basic

/-! The leading coefficients of the Jacobi angular derivatives in Section 3. -/

open Filter Finset
open scoped Topology

public noncomputable section

namespace SymplecticOrthogonal

private def centeredPowerDifference (j k : ℕ) : ℝ :=
  ∑ d ∈ range (2 * j + 1), (-1 : ℝ) ^ (2 * j - d) * ((2 * j).choose d : ℝ) *
    ((d : ℝ) - j) ^ k

private theorem centeredPowerDifference_eq (j k : ℕ) :
    centeredPowerDifference j k = (fwdDiff (1 : ℝ))^[2 * j] (fun y => y ^ k) (-(j : ℝ)) := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold centeredPowerDifference
  apply Finset.sum_congr rfl
  intro d _
  simp only [nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]
  congr 2
  ring

private theorem centeredPowerDifference_eq_zero {j k : ℕ} (h : k < 2 * j) :
    centeredPowerDifference j k = 0 := by
  rw [centeredPowerDifference_eq, fwdDiff_iter_pow_eq_zero_of_lt h]
  rfl

private theorem centeredPowerDifference_diag (j : ℕ) :
    centeredPowerDifference j (2 * j) = ((2 * j).factorial : ℝ) := by
  rw [centeredPowerDifference_eq, fwdDiff_iter_eq_factorial]
  rfl

/-- The coefficient of the order-`j` elementary symmetric statistic in the
angular derivative of order `k`. It is a central difference in the rank. -/
@[expose] def jacobiDerivativeCoeff (N k j : ℕ) : ℝ :=
  (∑ d ∈ range (2 * j + 1), (-1 : ℝ) ^ (2 * j - d) * ((2 * j).choose d : ℝ) *
    ((N : ℝ) + ((d : ℝ) - j)) ^ k) / 4 ^ j

private theorem jacobiDerivativeCoeff_eq_sum (N k j : ℕ) :
    jacobiDerivativeCoeff N k j =
      ∑ d ∈ range (k + 1), ((k.choose d : ℝ) * centeredPowerDifference j (k - d) / 4 ^ j) *
        (N : ℝ) ^ d := by
  unfold jacobiDerivativeCoeff centeredPowerDifference
  simp_rw [add_pow ((N : ℝ)), Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem jacobiDerivativeCoeff_eq_zero_of_lt {N k j : ℕ} (h : k < 2 * j) :
    jacobiDerivativeCoeff N k j = 0 := by
  rw [jacobiDerivativeCoeff_eq_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [centeredPowerDifference_eq_zero (lt_of_le_of_lt (Nat.sub_le _ _) h)]
  ring

private theorem jacobiDerivativeCoeff_eq_truncated_sum (N k j : ℕ) (h : 2 * j ≤ k) :
    jacobiDerivativeCoeff N k j =
      ∑ d ∈ range (k - 2 * j + 1),
        ((k.choose d : ℝ) * centeredPowerDifference j (k - d) / 4 ^ j) * (N : ℝ) ^ d := by
  rw [jacobiDerivativeCoeff_eq_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun d hd hdn => ?_
  simp only [Finset.mem_range] at hd hdn
  rw [centeredPowerDifference_eq_zero (by omega : k - d < 2 * j)]
  ring

private theorem tendsto_rank_pow_ratio {d K : ℕ} (hd : d < K) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ d / (N : ℝ) ^ K) atTop (𝓝 0) := by
  have hK : K - d ≠ 0 := by omega
  have ht : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ (K - d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hK).comp tendsto_natCast_atTop_atTop)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpow : (N : ℝ) ^ K = (N : ℝ) ^ d * (N : ℝ) ^ (K - d) := by
    rw [← pow_add, Nat.add_sub_of_le hd.le]
  rw [hpow]
  field_simp

/-- Only the terms with the maximum number of quadratic powers contribute at
the angular derivative scale. This is the coefficient in Theorem 1.3. -/
theorem tendsto_jacobiDerivativeCoeff (k j : ℕ) (h : 2 * j ≤ k) :
    Tendsto (fun N : ℕ => jacobiDerivativeCoeff N k j / (N : ℝ) ^ (k - 2 * j))
      atTop (𝓝 ((k.factorial : ℝ) / (4 ^ j * ((k - 2 * j).factorial : ℝ)))) := by
  let K := k - 2 * j
  let A (d : ℕ) := (k.choose d : ℝ) * centeredPowerDifference j (k - d) / 4 ^ j
  have hsum (N : ℕ) : jacobiDerivativeCoeff N k j / (N : ℝ) ^ K =
      ∑ d ∈ range (K + 1), A d * ((N : ℝ) ^ d / (N : ℝ) ^ K) := by
    rw [jacobiDerivativeCoeff_eq_truncated_sum N k j h, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => mul_div_assoc _ _ _
  change Tendsto (fun N : ℕ => jacobiDerivativeCoeff N k j / (N : ℝ) ^ K) atTop _
  rw [funext hsum]
  have ht (d : ℕ) (hd : d ∈ range (K + 1)) :
      Tendsto (fun N : ℕ => A d * ((N : ℝ) ^ d / (N : ℝ) ^ K)) atTop
        (𝓝 (if d = K then A K else 0)) := by
    obtain hd | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hd))
    · simpa only [ite_eq_right hd.ne, mul_zero] using
        (tendsto_rank_pow_ratio hd).const_mul (A d)
    · rw [ite_eq_left rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [div_self (pow_ne_zero _ hN'), mul_one]
  have hu := tendsto_finsetSum (range (K + 1)) ht
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true] at hu
  have hA : A K = (k.factorial : ℝ) / (4 ^ j * (K.factorial : ℝ)) := by
    have hk : k - K = 2 * j := by dsimp [K]; omega
    have hn := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k (2 * j))
    change k.choose K * K.factorial * (k - K).factorial = k.factorial at hn
    rw [hk] at hn
    have he : (k.choose K : ℝ) * (K.factorial : ℝ) * ((2 * j).factorial : ℝ) =
        k.factorial := by exact_mod_cast hn
    unfold A
    rw [hk, centeredPowerDifference_diag, ← he]
    have hfact : (K.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simpa only [hA, K] using hu

private def jacobiAngularTerm (N j : ℕ) (θ : ℝ) : ℂ :=
  let w := jacobiLinearPhase (-Complex.I) θ
  w ^ (N - j) * ((1 - w) ^ 2 / 4) ^ j

private def angularTermWeight (j d : ℕ) : ℝ :=
  (-1 : ℝ) ^ (2 * j - d) * ((2 * j).choose d : ℝ) / 4 ^ j

private theorem jacobiAngularTerm_eq_sum (N j : ℕ) (hj : j ≤ N) (θ : ℝ) :
    jacobiAngularTerm N j θ =
      ∑ d ∈ range (2 * j + 1), (angularTermWeight j d : ℂ) *
        jacobiLinearPhase (-Complex.I * ((N : ℂ) + ((d : ℂ) - j))) θ := by
  unfold jacobiAngularTerm
  let w := jacobiLinearPhase (-Complex.I) θ
  change w ^ (N - j) * ((1 - w) ^ 2 / 4) ^ j = _
  rw [div_pow, ← pow_mul, show 1 - w = -w + 1 by ring, add_pow]
  simp only [one_pow, mul_one, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : d ≤ 2 * j := Nat.le_of_lt_succ (mem_range.mp hd)
  have hs : (-1 : ℂ) ^ (2 * j - d) = (-1) ^ d := by
    apply mul_right_cancel₀ (pow_ne_zero d (by norm_num : (-1 : ℂ) ≠ 0))
    rw [← pow_add, Nat.sub_add_cancel hd', ← pow_add, ← two_mul d]
    simp [pow_mul]
  have hw : w ^ (N - j) * w ^ d =
      jacobiLinearPhase (-Complex.I * ((N : ℂ) + ((d : ℂ) - j))) θ := by
    rw [← pow_add, show w ^ (N - j + d) =
      Complex.exp (((N - j + d : ℕ) : ℂ) * (-Complex.I * (θ : ℂ))) from
        (Complex.exp_nat_mul _ _).symm]
    unfold jacobiLinearPhase
    push_cast [Nat.cast_sub hj]
    congr 1
    ring
  rw [show -w = (-1 : ℂ) * w by simp, mul_pow]
  simp only [angularTermWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat, hs]
  rw [← hw]
  ring

private theorem contDiff_jacobiAngularTerm (N j k : ℕ) : ContDiff ℝ k (jacobiAngularTerm N j) :=
  ((contDiff_jacobiLinearPhase _ _).pow _).mul
    (((contDiff_const.sub (contDiff_jacobiLinearPhase _ _)).pow _).div_const _ |>.pow _)

private theorem iteratedDeriv_jacobiAngularTerm (N k j : ℕ) (hj : j ≤ N) :
    iteratedDeriv k (jacobiAngularTerm N j) 0 =
      (-Complex.I) ^ k * (jacobiDerivativeCoeff N k j : ℂ) := by
  rw [funext (jacobiAngularTerm_eq_sum N j hj)]
  rw [iteratedDeriv_fun_sum (fun _ _ =>
    (contDiff_const.mul (contDiff_jacobiLinearPhase _ k)).contDiffAt)]
  unfold jacobiDerivativeCoeff
  push_cast
  simp_rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_jacobiLinearPhase]
  simp only [jacobiLinearPhase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    angularTermWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat, mul_pow]
  ring

/-- The exact finite derivative, regrouped by the elementary order. -/
theorem iteratedDeriv_jacobiAngularProduct_eq_coeff {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    iteratedDeriv k (jacobiAngularProduct (List.ofFn x)) 0 =
      (-Complex.I) ^ k *
        ((∑ j ∈ range (N + 1), jacobiDerivativeCoeff N k j *
          finiteElementary j (fun i => (x i)⁻¹) : ℝ) : ℂ) := by
  have hfun : jacobiAngularProduct (List.ofFn x) = fun θ =>
      ∑ j ∈ range (N + 1), jacobiAngularTerm N j θ *
        (finiteElementary j (fun i => (x i)⁻¹) : ℂ) :=
    funext (jacobiAngularProduct_ofFn_eq_elementary_sum x)
  rw [hfun, iteratedDeriv_fun_sum (fun j _ =>
    ((contDiff_jacobiAngularTerm N j k).mul contDiff_const).contDiffAt)]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedDeriv_mul_const_field,
    iteratedDeriv_jacobiAngularTerm N k j (Nat.le_of_lt_succ (mem_range.mp hj)), mul_assoc]

/-- The angular derivative norm divided by its rank power. -/
@[expose] def scaledJacobiAngularDerivative {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  ‖iteratedDeriv k (jacobiAngularProduct (List.ofFn x)) 0‖ / (N : ℝ) ^ k

/-- Exact expansion after both the derivative and the elementary terms are scaled. -/
theorem scaledJacobiAngularDerivative_eq {N k : ℕ} (hk : k / 2 ≤ N) (x : Fin N → ℝ) :
    scaledJacobiAngularDerivative k x =
      |∑ j ∈ range (k / 2 + 1), (jacobiDerivativeCoeff N k j / (N : ℝ) ^ (k - 2 * j)) *
        scaledJacobiElementary j x| := by
  unfold scaledJacobiAngularDerivative
  rw [iteratedDeriv_jacobiAngularProduct_eq_coeff]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hsum :
      (∑ j ∈ range (N + 1), jacobiDerivativeCoeff N k j * finiteElementary j (fun i => (x i)⁻¹)) =
        ∑ j ∈ range (k / 2 + 1), jacobiDerivativeCoeff N k j * finiteElementary j (fun i => (x i)⁻¹) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    simp only [Finset.mem_range] at hj
    rw [jacobiDerivativeCoeff_eq_zero_of_lt (by omega : k < 2 * j), zero_mul]
  rw [hsum]
  have hn : 0 ≤ (N : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg _) _
  conv_lhs => rw [← abs_of_nonneg hn, ← abs_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : 2 * j ≤ k := by
    have ht := mem_range.mp hj
    omega
  rw [scaledJacobiElementary_eq]
  have hpow : (N : ℝ) ^ k = (N : ℝ) ^ (k - 2 * j) * (N : ℝ) ^ (2 * j) := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  rw [hpow]
  ring

end SymplecticOrthogonal
