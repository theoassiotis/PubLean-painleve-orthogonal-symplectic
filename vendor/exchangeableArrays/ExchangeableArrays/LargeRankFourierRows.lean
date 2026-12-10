import ExchangeableArrays.ApplicationConventions

/-! Finite power sums recovered from Newton coefficients and their shifted analogues. -/

open Filter Finset
open scoped Topology

namespace ExchangeableArrays

noncomputable section

/-- The inverse Newton recursion at positive orders, indexed by order minus one. -/
def powerSumOfNewton (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  Nat.strongRecOn d fun n previous =>
    -y (n + 1) / (n.factorial : ℝ) -
      ∑ j : Fin n, y (j.val + 1) * previous (n - 1 - j.val) (by omega) /
        ((j.val + 1).factorial : ℝ)

private theorem powerSumOfNewton_rec (y : ℕ → ℝ) (d : ℕ) :
    powerSumOfNewton y d = -y (d + 1) / (d.factorial : ℝ) -
      ∑ j : Fin d, y (j.val + 1) * powerSumOfNewton y (d - 1 - j.val) /
        ((j.val + 1).factorial : ℝ) := by
  rw [powerSumOfNewton, Nat.strongRecOn_eq]
  rfl

theorem powerSumOfNewton_eq_of_agrees {q y : ℕ → ℝ} (d : ℕ)
    (hy : ∀ j, 1 ≤ j → j ≤ d + 1 → y j = newtonY q j) :
    powerSumOfNewton y d = q (d + 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [powerSumOfNewton_rec, hy (d + 1) (by omega) le_rfl]
    have hsum : (∑ j : Fin d, y (j.val + 1) * powerSumOfNewton y (d - 1 - j.val) /
          ((j.val + 1).factorial : ℝ)) =
        ∑ j : Fin d, newtonY q (j.val + 1) * q (d - j.val) / ((j.val + 1).factorial : ℝ) := by
      apply sum_congr rfl
      intro j _
      have hj := j.isLt
      rw [hy (j.val + 1) (by omega) (by omega),
        ih (d - 1 - j.val) (by omega) (fun i hi hi' => hy i hi (by omega)),
        show d - 1 - j.val + 1 = d - j.val by omega]
    rw [hsum, newtonY_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, newtonY_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one, div_one, Fin.val_succ]
    simp_rw [show ∀ j : Fin d, d + 1 - (j.val + 1) = d - j.val by omega]
    have hd : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    field_simp
    ring

theorem continuous_powerSumOfNewton (d : ℕ) : Continuous (fun y => powerSumOfNewton y d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    simp_rw [powerSumOfNewton_rec _ d]
    apply (((continuous_apply (d+1)).neg).div_const _).sub
    apply continuous_finsetSum
    intro j _
    have hj := j.isLt
    exact ((continuous_apply (j.val+1)).mul (ih _ (by omega))).div_const _

/-- Extend the Newton vector by zero, then recover its positive-order power sums. -/
def powerSumOfNewtonVector {D : ℕ} (v : Fin (D + 1) → ℝ) (d : ℕ) : ℝ :=
  powerSumOfNewton (fun j => if h : j ≤ D then v ⟨j, by omega⟩ else 0) d

theorem continuous_powerSumOfNewtonVector {D : ℕ} (d : ℕ) :
    Continuous (fun v : Fin (D+1) → ℝ => powerSumOfNewtonVector v d) := by
  apply (continuous_powerSumOfNewton d).comp
  apply continuous_pi
  intro j
  by_cases h : j ≤ D
  · simp only [dite_eq_left h]
    exact continuous_apply _
  · simp only [dite_eq_right h]
    exact continuous_const

theorem powerSumOfNewtonVector_eq_of_agrees {D d : ℕ} (hd : d + 1 ≤ D)
    {v : Fin (D+1) → ℝ} {q : ℕ → ℝ} (h : ∀ j, v j = newtonY q j.val) :
    powerSumOfNewtonVector v d = q (d+1) := by
  apply powerSumOfNewton_eq_of_agrees d
  intro j _ hj
  rw [dite_eq_left (hj.trans hd), h]

/-- Normalized shifted row power sums, with the rank divisor inside each power. -/
def normalizedShiftedRowPowerSum {N : ℕ} (x : Fin N → ℝ) (q : ℕ) : ℂ :=
  ∑ i, (((x i : ℂ) - Complex.I) / (N : ℂ)) ^ q

/-- The shifted power sum as a function of the inverse rank and the finite Newton vector. -/
def shiftedPowerSumOfNewtonVector {D : ℕ} (ρ : ℝ) (v : Fin (D+1) → ℝ) (q : ℕ) : ℂ :=
  (-Complex.I) ^ q * (ρ : ℂ) ^ (q - 1) +
    ∑ j : Fin q, (q.choose (j.val+1) : ℂ) * (-Complex.I * (ρ : ℂ)) ^ (q - (j.val+1)) *
      (powerSumOfNewtonVector v j.val : ℂ)

theorem continuous_shiftedPowerSumOfNewtonVector {D : ℕ} (q : ℕ) :
    Continuous (fun z : ℝ × (Fin (D+1) → ℝ) => shiftedPowerSumOfNewtonVector z.1 z.2 q) := by
  have hρ : Continuous (fun z : ℝ × (Fin (D+1) → ℝ) => (z.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  refine (continuous_const.mul (hρ.pow _)).add (continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_const.mul ((continuous_const.mul hρ).pow _)).mul
    (Complex.continuous_ofReal.comp ((continuous_powerSumOfNewtonVector j.val).comp continuous_snd))

theorem shiftedPowerSumOfNewtonVector_zero {D q : ℕ} (hq : 2 ≤ q)
    (v : Fin (D+1) → ℝ) :
    shiftedPowerSumOfNewtonVector 0 v q = (powerSumOfNewtonVector v (q-1) : ℂ) := by
  unfold shiftedPowerSumOfNewtonVector
  have hq' : q - 1 ≠ 0 := by omega
  simp only [Complex.ofReal_zero, zero_pow hq', mul_zero, zero_add]
  let i : Fin q := ⟨q-1, by omega⟩
  rw [sum_eq_single i]
  · simp [i, show q - 1 + 1 = q by omega]
  · intro j _ hj
    have hlt : j.val < q - 1 := by
      have hj' : j.val ≠ q - 1 := fun h => hj (Fin.ext h)
      have := j.isLt
      omega
    simp [zero_pow (show q - (j.val+1) ≠ 0 by omega)]
  · simp

theorem normalizedRowPowerSum_one {N : ℕ} (x : Fin N → ℝ) :
    normalizedRowPowerSum x 1 = normalizedRowTrace x := by
  simp [normalizedRowPowerSum, rowPowerSum, normalizedRowTrace, Finset.sum_div]

theorem normalizedRowPowerSum_two {N : ℕ} (x : Fin N → ℝ) :
    normalizedRowPowerSum x 2 = (normalizedRowTrace x)^2 - 2 * rowElementary x 2 / (N : ℝ)^2 := by
  let z : Fin N → ℝ := fun i => x i / (N : ℝ)
  have h1 : rowElementary z 1 = rowPowerSum z 1 := by
    simpa [Fin.sum_univ_one, pow_succ] using rowElementary_newton z 1
  have h2 := rowElementary_newton z 2
  rw [Fin.sum_univ_two] at h2
  norm_num at h2
  have ht : rowPowerSum z 1 = normalizedRowTrace x := normalizedRowPowerSum_one x
  have he : rowElementary z 2 = rowElementary x 2 / (N : ℝ)^2 := rowElementary_div x _ _
  rw [h1, ht, he] at h2
  change rowPowerSum z 2 = _
  rw [← mul_div_assoc] at h2
  linarith

/-- The binomial shift at finite rank separates the constant term from the
positive-order normalized row powers. -/
theorem shiftedPowerSumOfNewtonVector_row {D N q : ℕ} (hN : 0 < N) (hq : 1 ≤ q) (hqD : q ≤ D)
    (x : Fin N → ℝ) :
    shiftedPowerSumOfNewtonVector ((N : ℝ)⁻¹) (fun j : Fin (D+1) => normalizedRowY x j.val) q =
      normalizedShiftedRowPowerSum x q := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let a (i : Fin N) : ℂ := ((x i / (N : ℝ) : ℝ) : ℂ)
  let b : ℂ := -Complex.I * ((N : ℝ)⁻¹ : ℂ)
  have he (i : Fin N) : (((x i : ℂ) - Complex.I) / (N : ℂ)) = a i + b := by
    dsimp [a, b]
    push_cast
    ring
  have hp (j : Fin q) : powerSumOfNewtonVector
      (fun i : Fin (D+1) => normalizedRowY x i.val) j.val = normalizedRowPowerSum x (j.val+1) :=
    powerSumOfNewtonVector_eq_of_agrees (j.isLt.trans_le hqD)
      (fun i => (newtonY_normalizedRowPowerSum x i.val).symm)
  unfold normalizedShiftedRowPowerSum shiftedPowerSumOfNewtonVector
  simp_rw [hp, he, add_pow, ← Fin.sum_univ_eq_sum_range]
  rw [sum_comm, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, Fin.val_succ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  · dsimp only [b]
    push_cast
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [Nat.succ_sub_one, mul_pow, pow_succ ((N : ℂ)⁻¹)]
    calc
      _ = ((N : ℂ) * (N : ℂ)⁻¹) * ((-Complex.I) ^ d.succ * ((N : ℂ)⁻¹) ^ d) := by
        rw [mul_inv_cancel₀ hN', one_mul]
      _ = _ := by ring
  · apply sum_congr rfl
    intro j _
    unfold normalizedRowPowerSum rowPowerSum
    rw [Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Complex.ofReal_pow]
    dsimp [a, b]
    push_cast
    ring

theorem rowElementary_one_eq_sum {N : ℕ} (x : Fin N → ℝ) : rowElementary x 1 = ∑ i, x i := by
  simpa [Fin.sum_univ_one, pow_succ, rowPowerSum] using rowElementary_newton x 1

/-- A bound using just the first two normalized elementary statistics. -/
def shiftedRowEnvelope {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  1 + |normalizedRowTrace x| + 2 * |rowElementary x 2 / (N : ℝ)^2|

private theorem sum_shifted_norm_sq {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (∑ i : Fin N, ‖((x i : ℂ) - Complex.I) / (N : ℂ)‖^2) =
      normalizedRowPowerSum x 2 + (N : ℝ)⁻¹ := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp_rw [norm_div, Complex.norm_natCast, div_pow, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, sub_zero, zero_sub, neg_mul_neg, one_mul, ← sq, add_div]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold normalizedRowPowerSum rowPowerSum
  simp_rw [div_pow]
  congr 1
  field_simp

theorem norm_normalizedShiftedRowPowerSum_le {N k : ℕ} (hN : 0 < N) (hk : 2 ≤ k)
    (x : Fin N → ℝ) : ‖normalizedShiftedRowPowerSum x k‖ ≤ (shiftedRowEnvelope x)^k := by
  let B := shiftedRowEnvelope x
  let z : Fin N → ℂ := fun i => ((x i : ℂ) - Complex.I) / (N : ℂ)
  have hB : 0 ≤ B := by unfold B shiftedRowEnvelope; positivity
  have hSq : (∑ i, ‖z i‖^2) ≤ B^2 := by
    rw [sum_shifted_norm_sq hN, normalizedRowPowerSum_two]
    have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    have hInv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    let a := normalizedRowTrace x
    let b := rowElementary x 2 / (N : ℝ)^2
    rw [mul_div_assoc]
    change a^2 - 2*b + (N : ℝ)⁻¹ ≤ (1 + |a| + 2*|b|)^2
    rw [← sq_abs a]
    have hb : -b ≤ |b| := neg_le_abs _
    nlinarith [abs_nonneg a, abs_nonneg b, sq_nonneg |b|, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  have hPoint (i : Fin N) : ‖z i‖ ≤ B := by
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    exact (single_le_sum (fun i _ => sq_nonneg ‖z i‖) (mem_univ i)).trans hSq
  calc
    ‖normalizedShiftedRowPowerSum x k‖ ≤ ∑ i, ‖z i‖ ^ k := by
      simpa only [normalizedShiftedRowPowerSum, z, norm_pow] using
        (norm_sum_le (f := fun i : Fin N => z i ^ k) univ)
    _ ≤ ∑ i, B^(k-2) * ‖z i‖^2 := by
      apply sum_le_sum
      intro i _
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hPoint i) _) (sq_nonneg _)
    _ ≤ B^k := by
      rw [← mul_sum, ← Nat.sub_add_cancel hk, pow_add]
      exact mul_le_mul_of_nonneg_left hSq (pow_nonneg hB _)

/-- The phase and all shifted power sums at their individual rank scales. -/
def rankNormalizedShiftedObservable {l N : ℕ} (n : Fin l → ℕ) (t : ℝ)
    (x : Fin N → ℝ) : ℂ :=
  Proposal.fourierPhase t (normalizedRowTrace x) *
    ∏ j, normalizedShiftedRowPowerSum x (Proposal.order j) ^ n j

theorem norm_rankNormalizedShiftedObservable_le {l N : ℕ} (hN : 0 < N)
    (n : Fin l → ℕ) (t : ℝ) (x : Fin N → ℝ) :
    ‖rankNormalizedShiftedObservable n t x‖ ≤
      (shiftedRowEnvelope x)^Proposal.weightedDegree n := by
  unfold rankNormalizedShiftedObservable Proposal.fourierPhase
  rw [norm_mul, norm_fourierPhase, one_mul, norm_prod]
  calc
    _ ≤ ∏ j, ((shiftedRowEnvelope x)^Proposal.order j)^n j := by
      apply prod_le_prod₀
      · intro j _
        exact norm_nonneg _
      · intro j _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_normalizedShiftedRowPowerSum_le hN (by
          unfold Proposal.order; omega) x) _
    _ = _ := by simp only [← pow_mul, prod_pow_eq_pow_sum, Proposal.weightedDegree]

theorem rankNormalizedShiftedObservable_eq_div {l N : ℕ} (n : Fin l → ℕ) (t : ℝ)
    (x : Fin N → ℝ) : rankNormalizedShiftedObservable n t x =
      Proposal.shiftedObservable n t x / (N : ℂ)^Proposal.weightedDegree n := by
  unfold rankNormalizedShiftedObservable Proposal.shiftedObservable
  have htrace : normalizedRowTrace x = JointMoments.normalizedTrace x := rfl
  rw [htrace, mul_div_assoc]
  congr 1
  simp only [normalizedShiftedRowPowerSum, div_pow, ← sum_div, ← pow_mul,
    prod_div_distrib, prod_pow_eq_pow_sum, Proposal.weightedDegree]

/-- The trace and shifted higher powers as one continuous test on coefficients
and inverse rank. The coefficient vector keeps orders zero through `l+1`. -/
def shiftedFourierOfNewtonVector {l : ℕ} (n : Fin l → ℕ) (t ρ : ℝ)
    (v : Fin (l+1+1) → ℝ) : ℂ :=
  Proposal.fourierPhase t (powerSumOfNewtonVector v 0) *
    ∏ j, shiftedPowerSumOfNewtonVector ρ v (Proposal.order j) ^ n j

theorem continuous_shiftedFourierOfNewtonVector {l : ℕ} (n : Fin l → ℕ) (t : ℝ) :
    Continuous (fun z : ℝ × (Fin (l+1+1) → ℝ) => shiftedFourierOfNewtonVector n t z.1 z.2) := by
  have htrace : Continuous (fun z : ℝ × (Fin (l+1+1) → ℝ) => powerSumOfNewtonVector z.2 0) :=
    (continuous_powerSumOfNewtonVector 0).comp continuous_snd
  unfold shiftedFourierOfNewtonVector
  apply Continuous.mul
  · unfold Proposal.fourierPhase
    fun_prop
  · apply continuous_finsetProd
    intro j _
    exact (continuous_shiftedPowerSumOfNewtonVector (Proposal.order j)).pow _

theorem continuous_shiftedFourierOfNewtonVector_at_rank {l : ℕ} (n : Fin l → ℕ) (t ρ : ℝ) :
    Continuous (shiftedFourierOfNewtonVector n t ρ) := by
  change Continuous (fun v : Fin (l+1+1) → ℝ => shiftedFourierOfNewtonVector n t ρ v)
  have hPair : Continuous (fun v : Fin (l+1+1) → ℝ => (ρ, v)) := continuous_const.prodMk continuous_id
  have h := Continuous.comp (continuous_shiftedFourierOfNewtonVector n t) hPair
  simpa only [Function.comp_def] using h

theorem shiftedFourierOfNewtonVector_row {l N : ℕ} (hN : 0 < N)
    (n : Fin l → ℕ) (t : ℝ) (x : Fin N → ℝ) :
    shiftedFourierOfNewtonVector n t ((N : ℝ)⁻¹) (fun j => normalizedRowY x j.val) =
      rankNormalizedShiftedObservable n t x := by
  unfold shiftedFourierOfNewtonVector rankNormalizedShiftedObservable
  rw [powerSumOfNewtonVector_eq_of_agrees (show 0 + 1 ≤ l + 1 by omega)
    (fun j => (newtonY_normalizedRowPowerSum x j.val).symm), normalizedRowPowerSum_one]
  congr 1
  apply prod_congr rfl
  intro j _
  have hj := j.isLt
  rw [shiftedPowerSumOfNewtonVector_row hN (by unfold Proposal.order; omega)
    (by unfold Proposal.order; omega)]

theorem shiftedFourierOfNewtonVector_configuration {l : ℕ} (n : Fin l → ℕ) (t : ℝ)
    (C : JointMoments.Configuration) :
    shiftedFourierOfNewtonVector n t 0 (fun j => newtonY (configurationQ C) j.val) =
      Proposal.limitObservable n t C := by
  unfold shiftedFourierOfNewtonVector Proposal.limitObservable
  rw [powerSumOfNewtonVector_eq_of_agrees (show 0 + 1 ≤ l + 1 by omega) (fun _ => rfl)]
  rw [proposal_q_eq_configurationQ]
  congr 1
  apply prod_congr rfl
  intro j _
  have hj := j.isLt
  rw [shiftedPowerSumOfNewtonVector_zero (by unfold Proposal.order; omega),
    powerSumOfNewtonVector_eq_of_agrees (by unfold Proposal.order; omega) (fun _ => rfl),
    Nat.sub_add_cancel (by unfold Proposal.order; omega), proposal_q_eq_configurationQ]

/-- The power of the rank removed in (72), plus the original rank
normalization, accounts for the full weight of the mixed observable. -/
theorem proposal_weightedDegree_eq_maxDeriv_add_totalMultiplicity {l : ℕ} (n : Fin l → ℕ) :
    Proposal.weightedDegree n = Proposal.maxDeriv n + Proposal.totalMultiplicity n := by
  unfold Proposal.weightedDegree Proposal.maxDeriv Proposal.totalMultiplicity
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  calc
    _ = (Proposal.order j - 1 + 1) * n j := by
      rw [Nat.sub_add_cancel (by unfold Proposal.order; omega)]
    _ = _ := by rw [Nat.add_mul, Nat.one_mul]


end

end ExchangeableArrays
