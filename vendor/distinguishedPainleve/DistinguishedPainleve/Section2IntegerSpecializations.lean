import DistinguishedPainleve.Section2BesselDeterminantZero
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Vandermonde

/-! The special cases s = 1 and s = 2 in Theorem 1.5.
These identities identify the general determinant coefficients with the
explicit density and hypergeometric formulas (21)–(24). -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

@[simp] theorem rising_zero (z : ℂ) : rising z 0 = 1 := by simp [rising]

theorem rising_succ (z : ℂ) (k : ℕ) :
    rising z (k + 1) = rising z k * (z + k) := by
  simp only [rising, Finset.prod_range_succ]

@[simp] theorem rising_one (k : ℕ) : rising 1 k = (k.factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, ih, Nat.factorial_succ]
    push_cast
    ring

@[simp] theorem rising_two (k : ℕ) : rising 2 k = ((k + 1).factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, ih]
    conv_rhs => rw [Nat.factorial_succ]
    push_cast
    ring

@[simp] theorem densityCoefficient_one (k : ℕ) :
    densityCoefficient 1 k = ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))⁻¹ := by
  classical
  have hset : (Fintype.piFinset (fun _ : Fin 1 => Finset.range (k + 1))).filter
      (fun κ => (∑ i, κ i) = k) = {fun _ => k} := by
    ext κ
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_one, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      fin_cases i
      exact h.2
    · rintro rfl
      exact ⟨fun _ => Nat.lt_succ_self k, rfl⟩
  rw [densityCoefficient, hset, Finset.sum_singleton]
  simp [Matrix.det_unique]

/-- The numerator in (22), obtained termwise from (26) for s = 1. -/
theorem momentNumerator_one :
    momentNumerator 1 = fun h => hypergeometric [-2 * h] [2] 2 := by
  funext h
  simp only [momentNumerator, hypergeometric, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  norm_num only
  rw [one_mul]
  apply tsum_congr
  intro k
  simp only [momentSeriesTerm, densityCoefficient_one, rising_two]
  ring

@[simp] theorem barnesConstant_one : JointMoments.barnesConstant 1 = 1 := by
  have h := det_inverse_factorial 1
  norm_num [Matrix.det_unique] at h
  exact h.symm

@[simp] theorem barnesConstant_two : JointMoments.barnesConstant 2 = 1 / 12 := by
  have h := det_inverse_factorial 2
  norm_num [Matrix.det_fin_two] at h
  linarith

private theorem densitySeriesTerm_one (x : ℝ) (k : ℕ) :
    densitySeriesTerm 1 x k =
      (2 / (1 - Complex.I * (x : ℂ))) ^ (k + 1) / ((k + 1).factorial : ℂ) := by
  unfold densitySeriesTerm
  rw [densityCoefficient_one]
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private theorem sum_densitySeriesTerm_one (x : ℝ) :
    (∑' k : ℕ, densitySeriesTerm 1 x k) =
      Complex.exp (2 / (1 - Complex.I * (x : ℂ))) - 1 := by
  simp_rw [densitySeriesTerm_one]
  have h : HasSum (fun k : ℕ => (2 / (1 - Complex.I * (x : ℂ))) ^ k / (k.factorial : ℂ))
      (Complex.exp (2 / (1 - Complex.I * (x : ℂ)))) := by
    simpa only [Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp (2 / (1 - Complex.I * (x : ℂ)))
  have ht := ((hasSum_nat_add_iff' 1).mpr h).tsum_eq
  simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using ht

/-- The density formula (21) is the s = 1 case of (25). -/
theorem densitySeries_one : densitySeries 1 = densityOne := by
  funext x
  have hx : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  have hc : (1 - Complex.I * (x : ℂ)) ≠ 0 := by
    intro h
    have h := congrArg Complex.re h
    norm_num at h
  have hw : (2 / (1 - Complex.I * (x : ℂ))) =
      ((2 / (1 + x ^ 2) : ℝ) : ℂ) + Complex.I * ((2 * x / (1 + x ^ 2) : ℝ) : ℂ) := by
    apply (div_eq_iff hc).mpr
    apply Complex.ext
    all_goals
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    all_goals norm_num
    all_goals field_simp
    all_goals ring
  have hExpRe : (Complex.exp (2 / (1 - Complex.I * (x : ℂ)))).re =
      Real.exp (2 / (1 + x ^ 2)) * Real.cos (2 * x / (1 + x ^ 2)) := by
    rw [hw, Complex.exp_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      zero_mul, mul_zero, one_mul, add_zero, sub_zero, zero_add]
  unfold densitySeries densityOne
  rw [sum_densitySeriesTerm_one, Complex.sub_re, Complex.one_re, hExpRe]
  norm_num
  ring


private theorem sum_twoRows (k : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ κ ∈ (Fintype.piFinset (fun _ : Fin 2 => Finset.range (k + 1))).filter
      (fun κ => (∑ i, κ i) = k), f (κ 0) (κ 1)) =
        ∑ a ∈ Finset.range (k + 1), f a (k - a) := by
  classical
  apply Finset.sum_bij' (fun κ _ => κ 0) (fun a _ => ![a, k - a])
  · intro κ hκ
    have h := (Finset.mem_filter.mp hκ).2
    simp only [Fin.sum_univ_two] at h
    exact Finset.mem_range.mpr (by omega)
  · intro a ha
    have ha' := Finset.mem_range.mp ha
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro i
      fin_cases i
      all_goals simp
      all_goals omega
    · omega
  · intro κ hκ
    have h := (Finset.mem_filter.mp hκ).2
    simp only [Fin.sum_univ_two] at h
    funext i
    fin_cases i
    all_goals simp
    all_goals omega
  · intro a _
    rfl
  · intro κ hκ
    have h := (Finset.mem_filter.mp hκ).2
    simp only [Fin.sum_univ_two] at h
    congr 1
    omega

/-- The two-row determinant before the Vandermonde summation in (24). -/
theorem densityCoefficient_two_sum (k : ℕ) :
    densityCoefficient 2 k = ∑ a ∈ Finset.range (k + 1),
      ((((a + 1).factorial : ℂ) * ((k - a + 3).factorial : ℂ))⁻¹ -
        (((a + 2).factorial : ℂ) * ((k - a + 2).factorial : ℂ))⁻¹) *
          ((a.factorial : ℂ) * ((k - a).factorial : ℂ))⁻¹ := by
  unfold densityCoefficient
  simp only [Matrix.det_fin_two, Matrix.of_apply, Fin.prod_univ_two]
  convert sum_twoRows k (fun a b =>
    ((((a + 1).factorial : ℂ) * ((b + 3).factorial : ℂ))⁻¹ -
      (((a + 2).factorial : ℂ) * ((b + 2).factorial : ℂ))⁻¹) *
        ((a.factorial : ℂ) * (b.factorial : ℂ))⁻¹) using 1
  congr 1
  ext κ
  simp
  ring

private theorem factorial_convolution (k p q : ℕ) :
    (∑ a ∈ Finset.range (k + 1),
      ((a.factorial : ℂ) * ((k - a).factorial : ℂ) *
        ((a + p).factorial : ℂ) * ((k - a + q).factorial : ℂ))⁻¹) =
      (((2 * k + p + q).choose (k + q) : ℕ) : ℂ) /
        ((k.factorial : ℂ) * ((k + p + q).factorial : ℂ)) := by
  classical
  have hv := Nat.add_choose_eq k (k + p + q) (k + q)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  have hsum : (∑ a ∈ Finset.range (k + q + 1),
      k.choose a * (k + p + q).choose (k + q - a)) =
        ∑ a ∈ Finset.range (k + 1), k.choose a * (k + p + q).choose (k + q - a) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro a _ ha
    have ha' : k < a := by simp only [Finset.mem_range, not_lt] at ha; omega
    rw [Nat.choose_eq_zero_of_lt ha', zero_mul]
  rw [hsum, show k + (k + p + q) = 2 * k + p + q by omega] at hv
  rw [hv, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ k := by have := Finset.mem_range.mp ha; omega
  rw [Nat.cast_mul, Nat.cast_choose ℂ ha', Nat.cast_choose ℂ (show k + q - a ≤ k + p + q by omega)]
  rw [show k + p + q - (k + q - a) = a + p by omega,
    show k + q - a = k - a + q by omega]
  have hn (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]


private theorem densityCoefficient_two_choose (k : ℕ) :
    densityCoefficient 2 k =
      ((((2 * k + 4).choose (k + 3) : ℕ) : ℂ) -
        (((2 * k + 4).choose (k + 2) : ℕ) : ℂ)) /
          ((k.factorial : ℂ) * ((k + 4).factorial : ℂ)) := by
  rw [densityCoefficient_two_sum]
  have he : (∑ a ∈ Finset.range (k + 1),
      ((((a + 1).factorial : ℂ) * ((k - a + 3).factorial : ℂ))⁻¹ -
        (((a + 2).factorial : ℂ) * ((k - a + 2).factorial : ℂ))⁻¹) *
          ((a.factorial : ℂ) * ((k - a).factorial : ℂ))⁻¹) =
      (∑ a ∈ Finset.range (k + 1),
        ((a.factorial : ℂ) * ((k - a).factorial : ℂ) *
          ((a + 1).factorial : ℂ) * ((k - a + 3).factorial : ℂ))⁻¹) -
      (∑ a ∈ Finset.range (k + 1),
        ((a.factorial : ℂ) * ((k - a).factorial : ℂ) *
          ((a + 2).factorial : ℂ) * ((k - a + 2).factorial : ℂ))⁻¹) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [mul_inv]
    ring
  rw [he, factorial_convolution, factorial_convolution]
  rw [← sub_div]

private def twoCoefficientFactorial (k : ℕ) : ℂ :=
  -((2 * k + 4).factorial : ℂ) /
    ((k.factorial : ℂ) * ((k + 4).factorial : ℂ) * ((k + 2).factorial : ℂ) ^ 2 * (k + 3))

private theorem densityCoefficient_two_factorial (k : ℕ) :
    densityCoefficient 2 k = twoCoefficientFactorial k := by
  rw [densityCoefficient_two_choose, Nat.cast_choose ℂ (show k + 3 ≤ 2 * k + 4 by omega),
    Nat.cast_choose ℂ (show k + 2 ≤ 2 * k + 4 by omega)]
  rw [show 2 * k + 4 - (k + 3) = k + 1 by omega,
    show 2 * k + 4 - (k + 2) = k + 2 by omega]
  unfold twoCoefficientFactorial
  have hn (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k : ℂ) + 3 ≠ 0 := by exact_mod_cast (show k + 3 ≠ 0 by omega)
  field_simp [hn, hk]
  rw [Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1)]
  push_cast
  ring


private theorem natCast_add_succ_ne_zero (k n : ℕ) : (k : ℂ) + (n + 1 : ℕ) ≠ 0 := by
  exact_mod_cast (show k + (n + 1) ≠ 0 by omega)

private theorem rising_nat_ne_zero {m : ℕ} (hm : 0 < m) (k : ℕ) : rising (m : ℂ) k ≠ 0 := by
  unfold rising
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact_mod_cast (show m + j ≠ 0 by omega)

private theorem twoCoefficientFactorial_recurrence (k : ℕ) :
    twoCoefficientFactorial (k + 1) * ((k : ℂ) + 1) * ((k : ℂ) + 4) * ((k : ℂ) + 5) =
      twoCoefficientFactorial k * (4 * (k : ℂ) + 10) := by
  unfold twoCoefficientFactorial
  have hn (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h3 := natCast_add_succ_ne_zero k 2
  have h4 := natCast_add_succ_ne_zero k 3
  have h4' := natCast_add_succ_ne_zero (k + 1) 2
  norm_num at h3 h4 h4'
  field_simp [hn, h3, h4, h4']
  simp only [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega,
    show k + 1 + 4 = (k + 4) + 1 by omega,
    show k + 1 + 2 = (k + 2) + 1 by omega]
  rw [Nat.factorial_succ (2 * k + 4 + 1), Nat.factorial_succ (2 * k + 4),
    Nat.factorial_succ k, Nat.factorial_succ (k + 4), Nat.factorial_succ (k + 2)]
  push_cast
  ring

/-- Vandermonde's identity evaluates the two-row coefficient in (24). -/
theorem densityCoefficient_two (k : ℕ) :
    densityCoefficient 2 k =
      -(rising (5 / 2) k * (4 : ℂ) ^ k) /
        (12 * rising 5 k * rising 4 k * (k.factorial : ℂ)) := by
  rw [densityCoefficient_two_factorial]
  induction k with
  | zero => norm_num [twoCoefficientFactorial]
  | succ k ih =>
    have h1 := natCast_add_succ_ne_zero k 0
    have h4 := natCast_add_succ_ne_zero k 3
    have h5 := natCast_add_succ_ne_zero k 4
    norm_num at h1 h4 h5
    have hprod : (((k : ℂ) + 1) * ((k : ℂ) + 4) * ((k : ℂ) + 5)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1 h4) h5
    apply mul_right_cancel₀ hprod
    calc
      _ = twoCoefficientFactorial k * (4 * (k : ℂ) + 10) := by
        simpa only [mul_assoc] using twoCoefficientFactorial_recurrence k
      _ = _ := by
        rw [ih, rising_succ, rising_succ, rising_succ, pow_succ, Nat.factorial_succ]
        push_cast
        have hr5 := rising_nat_ne_zero (m := 5) (by norm_num) k
        have hr4 := rising_nat_ne_zero (m := 4) (by norm_num) k
        have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp (disch := first | assumption | norm_cast; positivity)
        ring

/-- The numerator in (24), as a specialization of (26). -/
theorem momentNumerator_two :
    momentNumerator 2 = fun h => hypergeometric [5 / 2, -2 * h] [5, 4] 8 / 12 := by
  funext h
  simp only [momentNumerator, hypergeometric, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  norm_num only
  rw [neg_one_mul, ← tsum_div_const, ← tsum_neg]
  apply tsum_congr
  intro k
  rw [momentSeriesTerm, densityCoefficient_two]
  rw [show (8 : ℂ) ^ k = (4 : ℂ) ^ k * (2 : ℂ) ^ k by rw [← mul_pow]; norm_num]
  ring


private theorem densitySeriesTerm_two (x : ℝ) (k : ℕ) :
    densitySeriesTerm 2 x k =
      -((1 - Complex.I * (x : ℂ))⁻¹ *
        (rising (5 / 2) k * rising 1 k /
          (rising 5 k * rising 4 k * (k.factorial : ℂ)) *
            (8 / (1 - Complex.I * (x : ℂ))) ^ k)) / 6 := by
  have hz : (1 - Complex.I * (x : ℂ)) ≠ 0 := by
    intro h
    have h := congrArg Complex.re h
    norm_num at h
  have hr5 := rising_nat_ne_zero (m := 5) (by norm_num) k
  have hr4 := rising_nat_ne_zero (m := 4) (by norm_num) k
  have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [densitySeriesTerm, densityCoefficient_two, rising_one, pow_succ,
    show (8 / (1 - Complex.I * (x : ℂ))) ^ k =
      (4 : ℂ) ^ k * (2 / (1 - Complex.I * (x : ℂ))) ^ k by
        rw [← mul_pow]; congr 1; ring]
  field_simp [hr5, hr4, hfact, hz]
  ring

private theorem sum_densitySeriesTerm_two (x : ℝ) :
    (∑' k : ℕ, densitySeriesTerm 2 x k) =
      -((1 - Complex.I * (x : ℂ))⁻¹ *
        hypergeometric [5 / 2, 1] [5, 4] (8 / (1 - Complex.I * (x : ℂ)))) / 6 := by
  simp only [hypergeometric, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp_rw [densitySeriesTerm_two]
  rw [tsum_div_const, tsum_neg, tsum_mul_left]

/-- The density in (23) is the s = 2 case of (25). -/
theorem densitySeries_two : densitySeries 2 = densityTwo := by
  funext x
  unfold densitySeries densityTwo
  rw [sum_densitySeriesTerm_two]
  let A : ℂ := (1 - Complex.I * (x : ℂ))⁻¹ *
    hypergeometric [5 / 2, 1] [5, 4] (8 / (1 - Complex.I * (x : ℂ)))
  change (-1 : ℝ) ^ (2 * (2 - 1) / 2) / (2 * Real.pi * JointMoments.barnesConstant 2) *
    (-A / 6).re = A.re / Real.pi
  have hA : (-A / 6 : ℂ).re = -(A.re) / 6 := by
    have he : (-A / 6 : ℂ) = ((-1 / 6 : ℝ) : ℂ) * A := by push_cast; ring
    rw [he, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hA, barnesConstant_two]
  norm_num
  ring

end

end DistinguishedPainleve
