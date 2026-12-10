import ExchangeableArrays.CauchyMomentKernel
import ExchangeableArrays.PseudoJacobiCovarianceWeights
import ExchangeableArrays.PseudoJacobiShiftCoefficients

/-! The fixed-order rank limit of the shifted pseudo-Jacobi covariance sum. -/

open Filter Finset Polynomial
open scoped BigOperators ComplexConjugate Topology

namespace ExchangeableArrays

noncomputable section

/-- The normalized rank sum for the covariance of two shifted row coefficients. -/
def pseudoJacobiShiftedCovarianceSum (s : ℝ) (hs : 0 < s) (n m N : ℕ) : ℂ :=
  ∑ k ∈ range (min n m + 1),
    ((pseudoJacobiCovarianceWeight N s k / (N : ℝ) ^ (2 * k) : ℝ) : ℂ) *
      (((n.factorial : ℂ) * normalizedPseudoJacobiShiftedCoeff s hs k (n - k) N) *
        conj ((m.factorial : ℂ) * normalizedPseudoJacobiShiftedCoeff s hs k (m - k) N))

private theorem ofReal_ascPochhammer_eval (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih,
      Complex.ofReal_add, Complex.ofReal_natCast]

private def shiftedRisingRatio (s : ℝ) (k j : ℕ) : ℝ :=
  (ascPochhammer ℝ j).eval (s + (k : ℝ)) /
    (ascPochhammer ℝ j).eval (2 * s + 2 * (k : ℝ))

private theorem tendsto_factorial_mul_shiftedCoeff (s : ℝ) (hs : 0 < s)
    {k n : ℕ} (hkn : k ≤ n) :
    Tendsto (fun N => (n.factorial : ℂ) * normalizedPseudoJacobiShiftedCoeff s hs k (n - k) N)
      atTop (𝓝 ((-2 * Complex.I) ^ (n - k) *
        (((n.descFactorial k : ℝ) * shiftedRisingRatio s k (n - k) : ℝ) : ℂ))) := by
  have ht := (tendsto_normalizedPseudoJacobiShiftedCoeff s hs k (n - k)).const_mul (n.factorial : ℂ)
  convert ht using 2
  have harg : 2 * s + 2 * (k : ℝ) = 2 * (s + (k : ℝ)) := by ring
  have hfac : ((n - k).factorial : ℂ) * (n.descFactorial k : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hkn
  have hnz : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hden : (ascPochhammer ℂ (n - k)).eval (2 * ((s : ℂ) + (k : ℂ))) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, ← ofReal_ascPochhammer_eval, Complex.ofReal_ne_zero]
    exact (ascPochhammer_pos _ _ (by positivity)).ne'
  simp only [shiftedRisingRatio, harg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, ofReal_ascPochhammer_eval, Complex.ofReal_add, Complex.ofReal_ofNat]
  rw [← hfac]
  field_simp

private theorem covarianceLimitWeight_eq (s : ℝ) (k : ℕ) :
    pseudoJacobiCovarianceLimitWeight s k = cauchyKernelRankWeight (2 * s - 1) k := by
  unfold pseudoJacobiCovarianceLimitWeight cauchyKernelRankWeight
  apply Finset.prod_congr rfl
  intro j _
  rw [show 2 * s + 2 * (j : ℝ) - 1 = 2 * s - 1 + 2 * (j : ℝ) by ring,
    show 2 * s + 2 * (j : ℝ) + 1 = 2 * s - 1 + 2 * (j : ℝ) + 2 by ring]

private theorem shiftedPhases {k n m : ℕ} (hkn : k ≤ n) (hkm : k ≤ m) :
    (-2 * Complex.I) ^ (n - k) * (2 * Complex.I) ^ (m - k) =
      ((-2 * Complex.I) ^ n * (2 * Complex.I) ^ m) / (4 : ℂ) ^ k := by
  symm
  apply (div_eq_iff (pow_ne_zero _ (by norm_num))).2
  have hphase : (-2 * Complex.I) * (2 * Complex.I) = 4 := by
    calc
      _ = -4 * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; norm_num
  calc
    _ = (-2 * Complex.I) ^ ((n - k) + k) * (2 * Complex.I) ^ ((m - k) + k) := by
      rw [Nat.sub_add_cancel hkn, Nat.sub_add_cancel hkm]
    _ = ((-2 * Complex.I) ^ (n - k) * (2 * Complex.I) ^ (m - k)) *
          (((-2 * Complex.I) ^ k) * ((2 * Complex.I) ^ k)) := by
      simp only [pow_add]
      ring
    _ = _ := by rw [← mul_pow, hphase]

/-- The shifted pseudo-Jacobi covariance sum converges to the Cauchy kernel
times the two shifted coefficient factors. -/
theorem tendsto_pseudoJacobiShiftedCovarianceSum (s : ℝ) (hs : 0 < s)
    (hs₂ : (1 / 2 : ℝ) < s) (n m : ℕ) :
    let a := 2 * s - 1
    Tendsto (pseudoJacobiShiftedCovarianceSum s hs n m) atTop
      (𝓝 ((-2 * Complex.I) ^ n * (2 * Complex.I) ^ m *
        ((a / (a + (n : ℝ) + (m : ℝ)) *
          ((ascPochhammer ℝ n).eval s / (ascPochhammer ℝ n).eval a) *
          ((ascPochhammer ℝ m).eval s / (ascPochhammer ℝ m).eval a) : ℝ) : ℂ))) := by
  intro a
  rw [cauchyKernel_shifted_eq_sum hs₂ n m, Complex.ofReal_sum, Finset.mul_sum]
  unfold pseudoJacobiShiftedCovarianceSum
  apply tendsto_finsetSum
  intro k hk
  have hkle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkn := hkle.trans (min_le_left n m)
  have hkm := hkle.trans (min_le_right n m)
  have hweight := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_pseudoJacobiCovarianceWeight s k)
  have hn := tendsto_factorial_mul_shiftedCoeff s hs hkn
  have hm := Complex.continuous_conj.continuousAt.tendsto.comp
    (tendsto_factorial_mul_shiftedCoeff s hs hkm)
  have hconj : conj (-2 * Complex.I) = 2 * Complex.I := by
    simp [Complex.conj_I, map_ofNat]
  simp only [map_mul, map_pow, hconj, Complex.conj_ofReal] at hm
  convert hweight.mul (hn.mul hm) using 2
  · rfl
  rw [covarianceLimitWeight_eq]
  simp only [shiftedRisingRatio, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  conv_rhs =>
    rw [show ∀ (w pn pm rn rm : ℂ),
        w * (((-2 * Complex.I) ^ (n - k) * (pn * rn)) *
          ((2 * Complex.I) ^ (m - k) * (pm * rm))) =
        ((-2 * Complex.I) ^ (n - k) * (2 * Complex.I) ^ (m - k)) *
          (w * pn * pm * rn * rm) from fun _ _ _ _ _ => by ring]
  rw [shiftedPhases hkn hkm]
  ring

end

end ExchangeableArrays
