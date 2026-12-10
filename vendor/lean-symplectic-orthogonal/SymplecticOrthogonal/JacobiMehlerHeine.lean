module

public import InverseWishart.LaguerreMehlerHeine
public import Mathlib.Algebra.Polynomial.Derivative

/-! The Jacobi polynomial limit used at the hard edge in Proposition 2.5. -/

open Filter Finset
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The scaled falling and rising products in the Jacobi hypergeometric coefficient. -/
def jacobiScaledRatio (a b : ℝ) (n k : ℕ) : ℝ :=
  (∏ j ∈ range k, ((n : ℝ) - j) / n * ((n : ℝ) + a + b + 1 + j) / n) /
    (k.factorial : ℝ)

private theorem jacobiScaledRatio_eq_zero {a b : ℝ} {n k : ℕ} (hk : n < k) :
    jacobiScaledRatio a b n k = 0 := by
  unfold jacobiScaledRatio
  rw [Finset.prod_eq_zero (mem_range.mpr hk) (by simp : ((n : ℝ) - n) / n *
    ((n : ℝ) + a + b + 1 + n) / n = 0), zero_div]

/-- The unsigned coefficient of the regular endpoint polynomial. -/
def jacobiEndpointCoefficient (a b : ℝ) (n k : ℕ) : ℝ :=
  (∏ j ∈ range k, ((n : ℝ) - j) * ((n : ℝ) + a + b + 1 + j)) /
    ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + a + 1))

/-- The shifted Jacobi polynomial, with the endpoint normalization
`Γ(n + a + 1) / n!` removed. Its input is `x` for Jacobi argument `1 - 2x`. -/
def jacobiEndpointPolynomial (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range (n + 1), Polynomial.monomial k ((-1 : ℝ) ^ k * jacobiEndpointCoefficient a b n k)

private theorem jacobiEndpointCoefficient_eq_zero {a b : ℝ} {n k : ℕ} (hk : n < k) :
    jacobiEndpointCoefficient a b n k = 0 := by
  unfold jacobiEndpointCoefficient
  rw [Finset.prod_eq_zero (mem_range.mpr hk) (by simp : ((n : ℝ) - n) *
    ((n : ℝ) + a + b + 1 + n) = 0), zero_div]

theorem coeff_jacobiEndpointPolynomial (a b : ℝ) (n k : ℕ) :
    (jacobiEndpointPolynomial a b n).coeff k =
      (-1 : ℝ) ^ k * jacobiEndpointCoefficient a b n k := by
  rw [jacobiEndpointPolynomial, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [jacobiEndpointCoefficient_eq_zero (show n < k by
      rw [mem_range] at hk
      omega), mul_zero]

private theorem jacobiEndpointCoefficient_pos (a b : ℝ) (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    0 < jacobiEndpointCoefficient a b n n := by
  unfold jacobiEndpointCoefficient
  have hΓ : 0 < Real.Gamma ((n : ℝ) + a + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hF : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  apply div_pos _ (mul_pos hF hΓ)
  apply Finset.prod_pos
  intro j hj
  have hjn : j < n := mem_range.mp hj
  have hjn' : (j : ℝ) < n := by exact_mod_cast hjn
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt hjn
  exact mul_pos (sub_pos.mpr hjn') (by linarith [Nat.cast_nonneg (α := ℝ) j])

/-- The exact degree of the shifted Jacobi polynomial. -/
theorem natDegree_jacobiEndpointPolynomial (a b : ℝ) (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    (jacobiEndpointPolynomial a b n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_jacobiEndpointPolynomial, jacobiEndpointCoefficient_eq_zero hk, mul_zero]
  · rw [coeff_jacobiEndpointPolynomial]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (jacobiEndpointCoefficient_pos a b ha hb n).ne'

theorem leadingCoeff_jacobiEndpointPolynomial_ne_zero (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (n : ℕ) : (jacobiEndpointPolynomial a b n).leadingCoeff ≠ 0 := by
  rw [Polynomial.leadingCoeff, natDegree_jacobiEndpointPolynomial a b ha hb,
    coeff_jacobiEndpointPolynomial]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (jacobiEndpointCoefficient_pos a b ha hb n).ne'

/-- The regularized hypergeometric sum for the Jacobi polynomial at
`1 - 2z/n²`, with the prefactor `Γ(n + a + 1) / n!` removed. -/
def jacobiMehlerHeinePolynomial (a b : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), jacobiScaledRatio a b n k *
    ((-z) ^ k / Real.Gamma ((k : ℝ) + a + 1))

theorem jacobiMehlerHeinePolynomial_eq_eval (a b : ℝ) {n : ℕ} (hn : 0 < n) (z : ℝ) :
    jacobiMehlerHeinePolynomial a b n z =
      (jacobiEndpointPolynomial a b n).eval (z / (n : ℝ) ^ 2) := by
  rw [jacobiMehlerHeinePolynomial, jacobiEndpointPolynomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show -z = (-1 : ℝ) * z by ring]
  simp only [Polynomial.eval_monomial, jacobiScaledRatio, jacobiEndpointCoefficient,
    div_pow, mul_pow]
  have hfactor (j : ℕ) :
      ((n : ℝ) - j) / n * ((n : ℝ) + a + b + 1 + j) / n =
        (((n : ℝ) - j) * ((n : ℝ) + a + b + 1 + j)) / (n : ℝ) ^ 2 := by
    field_simp [hN]
  simp_rw [hfactor]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  ring

private theorem jacobiEndpointCoefficient_succ (a b : ℝ) (n k : ℕ) :
    jacobiEndpointCoefficient a b (n + 1) (k + 1) * (k + 1 : ℕ) =
      ((n : ℝ) + 1) * ((n : ℝ) + 1 + a + b + 1) *
        jacobiEndpointCoefficient (a + 1) (b + 1) n k := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  unfold jacobiEndpointCoefficient
  rw [Finset.prod_range_succ', Nat.factorial_succ]
  have hprod :
      (∏ j ∈ range k, (((n + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) *
        (((n + 1 : ℕ) : ℝ) + a + b + 1 + ((j + 1 : ℕ) : ℝ))) =
      ∏ j ∈ range k, ((n : ℝ) - j) * ((n : ℝ) + (a + 1) + (b + 1) + 1 + j) := by
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  rw [hprod]
  push_cast
  rw [show (k : ℝ) + 1 + a + 1 = k + (a + 1) + 1 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [hk]
  ring

/-- The Jacobi derivative shifts both endpoint parameters and decreases the degree. -/
theorem derivative_jacobiEndpointPolynomial_succ (a b : ℝ) (n : ℕ) :
    (jacobiEndpointPolynomial a b (n + 1)).derivative =
      Polynomial.C (-((n : ℝ) + 1) * ((n : ℝ) + 1 + a + b + 1)) *
        jacobiEndpointPolynomial (a + 1) (b + 1) n := by
  ext k
  rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, coeff_jacobiEndpointPolynomial,
    coeff_jacobiEndpointPolynomial, pow_succ]
  have h := jacobiEndpointCoefficient_succ a b n k
  push_cast at h
  linear_combination -((-1 : ℝ) ^ k) * h

private theorem jacobiEndpointCoefficient_recurrence (a b : ℝ) (ha : -1 < a) (n k : ℕ) :
    ((k : ℝ) + 1) * ((k : ℝ) + a + 1) * jacobiEndpointCoefficient a b n (k + 1) =
      ((n : ℝ) - k) * ((n : ℝ) + a + b + 1 + k) * jacobiEndpointCoefficient a b n k := by
  have ht : 0 < (k : ℝ) + a + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓ : 0 < Real.Gamma ((k : ℝ) + a + 1) := Real.Gamma_pos_of_pos ht
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hs : 0 < (k : ℝ) + 1 := by positivity
  unfold jacobiEndpointCoefficient
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  rw [show (k : ℝ) + 1 + a + 1 = ((k : ℝ) + a + 1) + 1 by ring, Real.Gamma_add_one ht.ne']
  field_simp [ht.ne', hΓ.ne', hk.ne', hs.ne']

private theorem coeff_X_mul_derivative (p : Polynomial ℝ) (k : ℕ) :
    (Polynomial.X * p.derivative).coeff k = (k : ℝ) * p.coeff k := by
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_derivative, mul_comm]

private theorem coeff_X_sq_mul_derivative₂ (p : Polynomial ℝ) (k : ℕ) :
    (Polynomial.X ^ 2 * p.derivative.derivative).coeff k =
      (k : ℝ) * ((k : ℝ) - 1) * p.coeff k := by
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [Polynomial.coeff_X_pow_mul']
    | succ k =>
      change (Polynomial.X ^ 2 * p.derivative.derivative).coeff (k + 2) = _
      rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      push_cast
      ring

/-- The shifted Jacobi differential equation in polynomial form. -/
theorem jacobiEndpointPolynomial_ode (a b : ℝ) (ha : -1 < a) (n : ℕ) :
    let p := jacobiEndpointPolynomial a b n
    (Polynomial.X - Polynomial.X ^ 2) * p.derivative.derivative +
      (Polynomial.C (a + 1) - Polynomial.C (a + b + 2) * Polynomial.X) * p.derivative +
      Polynomial.C ((n : ℝ) * (n + a + b + 1)) * p = 0 := by
  dsimp only
  ext k
  simp only [sub_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, coeff_X_mul_derivative, coeff_X_sq_mul_derivative₂,
    Polynomial.coeff_derivative, coeff_jacobiEndpointPolynomial, Polynomial.coeff_zero,
    pow_succ (-1 : ℝ)]
  have hrec := jacobiEndpointCoefficient_recurrence a b ha n k
  linear_combination -((-1 : ℝ) ^ k) * hrec

private theorem jacobiMehlerHeinePolynomial_eq_tsum (a b : ℝ) (n : ℕ) (z : ℝ) :
    jacobiMehlerHeinePolynomial a b n z = ∑' k : ℕ, jacobiScaledRatio a b n k *
      ((-z) ^ k / Real.Gamma ((k : ℝ) + a + 1)) := by
  symm
  apply tsum_eq_sum
  intro k hk
  rw [jacobiScaledRatio_eq_zero (show n < k by
    rw [mem_range] at hk
    omega), zero_mul]

private theorem tendsto_jacobiScaledRatio (a b : ℝ) (k : ℕ) :
    Tendsto (fun n => jacobiScaledRatio a b n k) atTop (𝓝 ((k.factorial : ℝ)⁻¹)) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfactor (j : ℕ) :
      Tendsto (fun n : ℕ => ((n : ℝ) - j) / n * ((n : ℝ) + a + b + 1 + j) / n)
        atTop (𝓝 1) := by
    have hfirst : Tendsto (fun n : ℕ => 1 - (j : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hinv.const_mul (j : ℝ))
    have hsecond : Tendsto (fun n : ℕ => 1 + (a + b + 1 + j) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using (hinv.const_mul (a + b + 1 + j)).const_add 1
    have h := hfirst.mul hsecond
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  simpa only [jacobiScaledRatio, prod_const_one, one_div] using
    (tendsto_finsetProd (range k) fun j _ => hfactor j).div_const (k.factorial : ℝ)

private theorem norm_jacobiScaledRatio_le (a b : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ‖jacobiScaledRatio a b n k‖ ≤ (2 + |a + b + 1|) ^ k / (k.factorial : ℝ) := by
  by_cases hk : n < k
  · rw [jacobiScaledRatio_eq_zero hk, norm_zero]
    positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hF : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  rw [jacobiScaledRatio, Real.norm_eq_abs, abs_div, abs_of_pos hF, abs_prod]
  apply div_le_div_of_nonneg_right _ hF.le
  calc
    _ ≤ ∏ _ ∈ range k, (2 + |a + b + 1|) := by
      apply Finset.prod_le_prod₀
      · exact fun _ _ => abs_nonneg _
      intro j hj
      have hjn : (j : ℝ) ≤ n := by
        exact_mod_cast (le_trans (Nat.le_of_lt (mem_range.mp hj)) (Nat.le_of_not_gt hk))
      have hfirst : |((n : ℝ) - j) / n| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hjn) hn'.le), div_le_one hn']
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hsecond : |((n : ℝ) + a + b + 1 + j) / n| ≤ 2 + |a + b + 1| := by
        rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
        have hab := le_mul_of_one_le_right (abs_nonneg (a + b + 1)) hN
        calc
          |(n : ℝ) + a + b + 1 + j| = |((n : ℝ) + j) + (a + b + 1)| := by ring_nf
          _ ≤ |(n : ℝ) + j| + |a + b + 1| := abs_add_le _ _
          _ ≤ (2 + |a + b + 1|) * n := by
            rw [abs_of_nonneg (by positivity)]
            nlinarith only [hab, hjn]
      rw [mul_div_assoc, abs_mul]
      exact (mul_le_mul hfirst hsecond (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

private theorem norm_jacobiScaledRatio_sub_le (a b : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ‖jacobiScaledRatio a b n k - (k.factorial : ℝ)⁻¹‖ ≤
      2 * (2 + |a + b + 1|) ^ k / (k.factorial : ℝ) := by
  have hF : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hpow : 1 ≤ (2 + |a + b + 1|) ^ k :=
    one_le_pow₀ (by linarith [abs_nonneg (a + b + 1)])
  calc
    _ ≤ ‖jacobiScaledRatio a b n k‖ + ‖(k.factorial : ℝ)⁻¹‖ := norm_sub_le _ _
    _ ≤ (2 + |a + b + 1|) ^ k / (k.factorial : ℝ) + 1 / (k.factorial : ℝ) := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hF.le), one_div]
      exact add_le_add_left (norm_jacobiScaledRatio_le a b hn k) _
    _ ≤ _ := by
      rw [← add_div, two_mul]
      exact div_le_div_of_nonneg_right (by linarith) hF.le

/-- The regularized Jacobi limit at `1 - 2z/n²` is uniform on bounded intervals
and has the same Bessel normalization as the Laguerre limit at `z/n`. -/
theorem jacobiMehlerHeine_uniform (a b R : ℝ) (ha : -1 < a) :
    TendstoUniformlyOn (jacobiMehlerHeinePolynomial a b)
      (InverseWishart.laguerreMehlerHeineLimit a) atTop {z | |z| ≤ R} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hR : 0 ≤ R
  · obtain ⟨g, hg, hgΓ⟩ := InverseWishart.gamma_add_nat_lower (show 0 < a + 1 by linarith)
    let C := 2 + |a + b + 1|
    let γ (k : ℕ) := Real.Gamma ((k : ℝ) + a + 1)
    let term (k : ℕ) (z : ℝ) := (-z) ^ k / γ k
    let Q (k : ℕ) := (k.factorial : ℝ)⁻¹
    let E (n k : ℕ) := ‖jacobiScaledRatio a b n k - Q k‖ * (R ^ k / γ k)
    let W (k : ℕ) := (2 * g⁻¹) * ((C * R) ^ k / (k.factorial : ℝ))
    have hC : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg (a + b + 1)]
    have hΓ (k : ℕ) : g ≤ γ k := by
      dsimp [γ]
      simpa only [add_comm (k : ℝ), add_assoc, add_comm (k : ℝ) 1] using hgΓ k
    have hγ (k : ℕ) : 0 < γ k := hg.trans_le (hΓ k)
    have hW : Summable W := (Real.summable_pow_div_factorial (C * R)).mul_left (2 * g⁻¹)
    have hterm {z : ℝ} (hz : |z| ≤ R) (k : ℕ) : ‖term k z‖ ≤ R ^ k / γ k := by
      dsimp only [term]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos (hγ k)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hz _) (hγ k).le
    have hbound (k : ℕ) :
        (2 * C ^ k / (k.factorial : ℝ)) * (R ^ k / γ k) ≤ W k := by
      calc
        _ = (2 * (γ k)⁻¹) * ((C * R) ^ k / (k.factorial : ℝ)) := by
          simp only [div_eq_mul_inv, mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_anti₀ hg (hΓ k)) (by norm_num)) (by positivity)
    have hE₀ (n k : ℕ) : 0 ≤ E n k := by
      exact mul_nonneg (norm_nonneg _) (div_nonneg (pow_nonneg hR _) (hγ k).le)
    have hE {n : ℕ} (hn : 0 < n) (k : ℕ) : E n k ≤ W k :=
      (mul_le_mul_of_nonneg_right (norm_jacobiScaledRatio_sub_le a b hn k)
        (div_nonneg (pow_nonneg hR _) (hγ k).le)).trans (hbound k)
    have hEtendsto (k : ℕ) : Tendsto (fun n => E n k) atTop (𝓝 0) := by
      have h := (tendsto_jacobiScaledRatio a b k).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => Q k) atTop (𝓝 (Q k)))
      simpa only [E, Q, sub_self, norm_zero, zero_mul] using h.norm.mul_const (R ^ k / γ k)
    have hlim : Tendsto (fun n => ∑' k, E n k) atTop (𝓝 0) := by
      have hEW : ∀ᶠ n : ℕ in atTop, ∀ k, ‖E n k‖ ≤ W k :=
        (eventually_gt_atTop (0 : ℕ)).mono fun n hn k => by
          rw [Real.norm_of_nonneg (hE₀ n k)]
          exact hE hn k
      simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hW hEtendsto hEW
    filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_order.mp hlim).2 ε hε] with n hn hlimn z hz
    change |z| ≤ R at hz
    have hnorm (k : ℕ) :
        ‖jacobiScaledRatio a b n k * term k z - Q k * term k z‖ ≤ E n k := by
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hterm hz k) (norm_nonneg _)
    have hS : Summable (fun k => E n k) := hW.of_nonneg_of_le (hE₀ n) (hE hn)
    have hdiff : Summable (fun k => ‖jacobiScaledRatio a b n k * term k z - Q k * term k z‖) :=
      hS.of_nonneg_of_le (fun k => norm_nonneg _) hnorm
    have hQ : Summable (fun k => Q k * term k z) := by
      apply hW.of_norm_bounded
      intro k
      have hF : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
      have hQle : Q k ≤ 2 * C ^ k / (k.factorial : ℝ) := by
        dsimp only [Q]
        rw [← one_div]
        apply div_le_div_of_nonneg_right _ hF.le
        linarith [one_le_pow₀ hC (n := k)]
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hF.le)]
      exact (mul_le_mul hQle (hterm hz k) (norm_nonneg _) (by positivity)).trans (hbound k)
    have hJacobi : Summable (fun k => jacobiScaledRatio a b n k * term k z) := by
      convert hdiff.of_norm.add hQ using 1
      ext k
      ring
    rw [dist_comm, dist_eq_norm, jacobiMehlerHeinePolynomial_eq_tsum,
      InverseWishart.laguerreMehlerHeineLimit_eq_tsum]
    change ‖(∑' k, jacobiScaledRatio a b n k * term k z) - (∑' k, Q k * term k z)‖ < ε
    rw [← hJacobi.tsum_sub hQ]
    exact ((norm_tsum_le_tsum_norm hdiff).trans (hdiff.tsum_le_tsum hnorm hS)).trans_lt hlimn
  · exact Eventually.of_forall fun n z hz => (hR ((abs_nonneg z).trans hz)).elim

/-- The original Jacobi wave has Bessel argument `√(4z)` at `x = z/n²`. -/
theorem tendsto_jacobiMehlerHeine_bessel (a b : ℝ) (ha : -1 < a) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => z ^ (a / 2) * jacobiMehlerHeinePolynomial a b n z) atTop
      (𝓝 (InverseWishart.besselJ a (Real.sqrt (4 * z)))) := by
  have h := ((jacobiMehlerHeine_uniform a b |z| ha).tendsto_at
    (show |z| ≤ |z| from le_rfl)).const_mul (z ^ (a / 2))
  rw [InverseWishart.laguerreMehlerHeineLimit_eq_bessel a hz] at h
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1
    norm_num
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) z, h4] using h

end SymplecticOrthogonal
