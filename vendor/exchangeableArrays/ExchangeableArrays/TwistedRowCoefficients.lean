import ExchangeableArrays.LargeRankFourierTransport
import ExchangeableArrays.UStatisticFinite

/-! The shifted finite characteristic coefficients used in Corollary 1.6. -/

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators ComplexConjugate ENNReal Topology

namespace ExchangeableArrays

noncomputable section

/-- The reverse characteristic polynomial of the row shifted by `i`, with
each coordinate divided by the rank. -/
def twistedRowPolynomial {N : ℕ} (x : Fin N → ℝ) : Polynomial ℂ :=
  ∏ i, (1 - Polynomial.C (((x i : ℂ) + Complex.I) / (N : ℂ)) * Polynomial.X)

theorem eval_twistedRowPolynomial {N : ℕ} (x : Fin N → ℝ) (z : ℂ) :
    (twistedRowPolynomial x).eval z = ∏ i, (1 - z * ((x i : ℂ) + Complex.I) / (N : ℂ)) := by
  simp only [twistedRowPolynomial, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  apply prod_congr rfl
  intro i _
  ring

/-- The factorial-weighted coefficient of the shifted reverse characteristic polynomial. -/
def twistedRowCoefficient {N : ℕ} (n : ℕ) (x : Fin N → ℝ) : ℂ :=
  (n.factorial : ℂ) * (twistedRowPolynomial x).coeff n

/-- The scalar by which an ordinary normalized coefficient of order `j`
contributes to the shifted coefficient of order `n`. -/
def twistedRowShiftFactor (N n j : ℕ) : ℂ :=
  (-Complex.I)^(n-j) * (n.choose j : ℂ) * ((N-j).descFactorial (n-j) : ℂ) / (N : ℂ)^(n-j)

private theorem coeff_one_add_C_mul_X_pow (b : ℂ) (r k : ℕ) :
    (((1 : Polynomial ℂ) + Polynomial.C b * Polynomial.X)^r).coeff k =
      (r.choose k : ℂ) * b^k := by
  have h : (((1 : Polynomial ℂ) + Polynomial.X)^r).comp (Polynomial.C b * Polynomial.X) =
      ((1 : Polynomial ℂ) + Polynomial.C b * Polynomial.X)^r := by simp
  rw [← h, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow]

private theorem twistedRowPolynomial_eq_sum {N : ℕ} (x : Fin N → ℝ) :
    twistedRowPolynomial x =
      ∑ j ∈ range (N+1),
        Polynomial.C (((-1 : ℂ)/(N : ℂ))^j * (rowElementary x j : ℂ)) * Polynomial.X^j *
          ((1 : Polynomial ℂ) + Polynomial.C (-Complex.I / (N : ℂ))*Polynomial.X)^(N-j) := by
  let a : ℂ := -1 / (N : ℂ)
  let b : ℂ := -Complex.I / (N : ℂ)
  let A : Polynomial ℂ := 1 + Polynomial.C b * Polynomial.X
  let B (i : Fin N) : Polynomial ℂ := Polynomial.C (a * (x i : ℂ)) * Polynomial.X
  have hTerm (i : Fin N) :
      (1 - Polynomial.C (((x i : ℂ) + Complex.I) / (N : ℂ)) * Polynomial.X : Polynomial ℂ) = B i + A := by
    unfold B A
    have h : -(((x i : ℂ) + Complex.I) / (N : ℂ)) = a * (x i : ℂ) + b := by
      dsimp [a, b]
      ring
    rw [sub_eq_add_neg, ← neg_mul, ← map_neg, h, map_add, add_mul]
    ring
  unfold twistedRowPolynomial
  simp_rw [hTerm]
  rw [Finset.prod_add, Finset.sum_powerset, card_univ, Fintype.card_fin]
  apply sum_congr rfl
  intro j _
  have hS (S : Finset (Fin N)) (hS : S ∈ (univ : Finset (Fin N)).powersetCard j) :
      (∏ i ∈ S, B i) * (∏ _ ∈ (univ : Finset (Fin N)) \ S, A) =
        (Polynomial.C (∏ i ∈ S, (x i : ℂ))) *
          (Polynomial.C (a^j) * Polynomial.X^j * A^(N-j)) := by
    have hCard : S.card = j := (mem_powersetCard.mp hS).2
    have hCompl : ((univ : Finset (Fin N)) \ S).card = N-j := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hCard]
    unfold B
    rw [prod_mul_distrib, ← map_prod, prod_mul_distrib, prod_const, prod_const,
      prod_const, hCard, hCompl, map_mul]
    ring
  rw [sum_congr rfl hS, ← sum_mul, ← map_sum]
  simp only [rowElementary, Complex.ofReal_sum, Complex.ofReal_prod, map_mul]
  change _ = Polynomial.C (a^j) * _ * Polynomial.X^j * A^(N-j)
  ring

/-- The normalized factorial coefficient is the binomial convolution of
the ordinary normalized coefficients, with the finite falling factorial factor. -/
theorem twistedRowCoefficient_eq_sum {N n : ℕ} (hn : n ≤ N) (x : Fin N → ℝ) :
    twistedRowCoefficient n x =
      ∑ j ∈ range (n+1), twistedRowShiftFactor N n j * (normalizedRowY x j : ℂ) := by
  unfold twistedRowCoefficient
  rw [twistedRowPolynomial_eq_sum, finsetSum_coeff, mul_sum]
  have hSubset : range (n+1) ⊆ range (N+1) := range_mono (by omega)
  refine (sum_subset hSubset ?_).symm.trans ?_
  · intro j hJ hj
    have h : ¬j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_right h, mul_zero, mul_zero]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left h, coeff_one_add_C_mul_X_pow,
    twistedRowShiftFactor, normalizedRowY, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hnfac : (n.factorial : ℂ) =
      (n.choose j : ℂ) * (j.factorial : ℂ) * ((n-j).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial h).symm
  rw [hnfac, div_pow, div_pow]
  ring

theorem twistedRowCoefficient_eq_descFactorial_sum {N n : ℕ} (hn : n ≤ N)
    (x : Fin N → ℝ) :
    twistedRowCoefficient n x =
      ∑ j ∈ range (n+1),
        ((-Complex.I)^(n-j) * (n.choose j : ℂ) * ((N-j).descFactorial (n-j) : ℂ) / (N : ℂ)^(n-j)) *
          ((j.factorial : ℂ) * (-1 : ℂ)^j * (rowElementary x j : ℂ) / (N : ℂ)^j) := by
  rw [twistedRowCoefficient_eq_sum hn]
  apply sum_congr rfl
  intro j _
  unfold twistedRowShiftFactor normalizedRowY
  push_cast
  ring

private theorem tendsto_sub_descFactorial_div_pow (j d : ℕ) :
    Tendsto (fun N : ℕ => ((N-j).descFactorial d : ℂ) / (N : ℂ)^d) atTop (𝓝 1) := by
  have h (r : ℕ) : Tendsto (fun N : ℕ => (((N-j-r : ℕ) : ℂ)) / (N : ℂ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun N : ℕ => 1 - ((j+r : ℕ) : ℂ) * (N : ℂ)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℂ))).sub
          ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul
            (((j+r : ℕ) : ℂ)))
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (j+r+1)] with N hN
    have hNZ : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [Nat.sub_sub, Nat.cast_sub (show j+r ≤ N by omega), sub_div, div_self hNZ, div_eq_mul_inv]
  have he (N : ℕ) : ((N-j).descFactorial d : ℂ) / (N : ℂ)^d =
      ∏ r ∈ range d, (((N-j-r : ℕ) : ℂ)) / (N : ℂ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, prod_div_distrib, prod_const, card_range]
  simpa only [← he, prod_const_one] using (tendsto_finsetProd (range d) (fun r _ => h r))

private def twistedRowShiftLimit (n j : ℕ) : ℂ := (-Complex.I)^(n-j) * (n.choose j : ℂ)

theorem tendsto_twistedRowShiftFactor (n j : ℕ) :
    Tendsto (fun N : ℕ => twistedRowShiftFactor N n j) atTop
      (𝓝 ((-Complex.I)^(n-j) * (n.choose j : ℂ))) := by
  simpa only [twistedRowShiftFactor, mul_div_assoc, mul_one] using
    (tendsto_sub_descFactorial_div_pow j (n-j)).const_mul ((-Complex.I)^(n-j) * (n.choose j : ℂ))

/-- The synthetic finite linear combination on the coherent matrix law.
It agrees with the row coefficient whenever the rank retains that order. -/
def twistedCoefficientOfMatrix (N n : ℕ) (H : InfiniteHermitian) : ℂ :=
  ∑ j ∈ range (n+1), twistedRowShiftFactor N n j * ((j.factorial * coefficient N j H : ℝ) : ℂ)

/-- The corresponding convolution of the limiting normalized coefficients. -/
def twistedCoefficientLimitOfMatrix (μ : Measure InfiniteHermitian) (n : ℕ)
    (H : InfiniteHermitian) : ℂ :=
  ∑ j ∈ range (n+1), twistedRowShiftLimit n j * ((j.factorial * coefficientLimit μ j H : ℝ) : ℂ)

theorem twistedCoefficientOfMatrix_eq_cornerSpectrum (N n : ℕ) (hn : n ≤ N)
    (H : InfiniteHermitian) :
    twistedCoefficientOfMatrix N n H = twistedRowCoefficient n (cornerSpectrumRow N H) := by
  rw [twistedRowCoefficient_eq_sum hn, twistedCoefficientOfMatrix]
  apply sum_congr rfl
  intro j _
  rw [← newtonY_cornerSpectrum_eq_factorial_mul_coefficient, newtonY_normalizedRowPowerSum]

/-- Twisting preserves the common `L²` limit on the coherent Hua–Pickrell law. -/
theorem tendstoLp_huaPickrell_twistedCoefficient (s : ℝ) (hs : -(1/2 : ℝ) < s)
    (hs₂ : (1/2 : ℝ) < s) (n : ℕ) :
    let μ := (huaPickrellMatrixLaw s hs).toMeasure
    TendstoLp μ 2 (fun N => twistedCoefficientOfMatrix N n) (twistedCoefficientLimitOfMatrix μ n) := by
  intro μ
  have hc (j : ℕ) := (huaPickrellMatrixLaw_coefficient_convergence s 2 hs (by norm_num) (by linarith) j).2
  have hc' (j : ℕ) := tendstoLp_complex_ofReal (hc j)
  have hw (j : ℕ) :
      Tendsto (fun N : ℕ => twistedRowShiftFactor N n j * (j.factorial : ℂ)) atTop
        (𝓝 (twistedRowShiftLimit n j * (j.factorial : ℂ))) :=
    (tendsto_twistedRowShiftFactor n j).mul_const _
  change TendstoLp μ 2 (fun N H => twistedCoefficientOfMatrix N n H)
    (fun H => twistedCoefficientLimitOfMatrix μ n H)
  simpa only [twistedCoefficientOfMatrix, twistedCoefficientLimitOfMatrix, Complex.ofReal_mul,
    Complex.ofReal_natCast, smul_eq_mul, mul_assoc] using
    (tendstoLp_finset_weightedSum μ (p := 2) (by norm_num) (range (n+1)) hc' (fun j _ => hw j))

private theorem integrable_mul_conj_toLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F G : Ω → ℂ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => F x * conj (G x)) μ ∧
      inner ℂ (hG.toLp G) (hF.toLp F) = ∫ x, F x * conj (G x) ∂μ := by
  have he : (fun x => inner ℂ ((hG.toLp G) x) ((hF.toLp F) x)) =ᵐ[μ]
      fun x => F x * conj (G x) := by
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
    simp only [RCLike.inner_apply, hx, hy]
  exact ⟨(integrable_congr he).mp (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      (hG.toLp G) (hF.toLp F)),
    (MeasureTheory.L2.inner_def (𝕜 := ℂ) (hG.toLp G) (hF.toLp F)).trans
      (integral_congr_ae he)⟩

private theorem tendsto_integral_mul_conj_of_tendstoLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F G : ℕ → Ω → ℂ} {f g : Ω → ℂ}
    (hF : TendstoLp μ 2 F f) (hG : TendstoLp μ 2 G g) :
    Integrable (fun x => f x * conj (g x)) μ ∧
    Tendsto (fun N : ℕ => ∫ x, F N x * conj (G N x) ∂μ) atTop
      (𝓝 (∫ x, f x * conj (g x) ∂μ)) := by
  have hTwo : ENNReal.ofReal 2 = 2 := by norm_num
  simp only [TendstoLp, hTwo] at hF hG
  obtain ⟨hFM, hf, hFt⟩ := hF
  obtain ⟨hGM, hg, hGt⟩ := hG
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hFt' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hFM f hf).mpr hFt
  have hGt' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hGM g hg).mpr hGt
  have ht := hGt'.inner (𝕜 := ℂ) hFt'
  have hFinite (N : ℕ) := (integrable_mul_conj_toLp (hFM N) (hGM N)).2
  obtain ⟨hI, hLim⟩ := integrable_mul_conj_toLp hf hg
  refine ⟨hI, ?_⟩
  simpa only [hFinite, hLim] using ht

private def twistedCoefficientOfVector {D n : ℕ} (h : n ≤ D) (w : ℕ → ℂ)
    (v : Fin (D+1) → ℝ) : ℂ :=
  ∑ j : Fin (n+1), w j.val * (v (j.castLE (Nat.succ_le_succ h)) : ℂ)

private theorem twistedCoefficientOfVector_eq_sum {D n : ℕ} (h : n ≤ D) (w : ℕ → ℂ)
    (f : ℕ → ℝ) : twistedCoefficientOfVector h w (fun j => f j.val) =
      ∑ j ∈ range (n+1), w j * (f j : ℂ) := by
  exact Fin.sum_univ_eq_sum_range (fun j => w j * (f j : ℂ)) (n+1)

private theorem twistedCoefficientOfVector_of_matrix {D n N : ℕ} (h : n ≤ D)
    (H : InfiniteHermitian) :
    twistedCoefficientOfVector h (twistedRowShiftFactor N n)
      (fun j => (j.val.factorial : ℝ) * coefficient N j.val H) = twistedCoefficientOfMatrix N n H :=
  twistedCoefficientOfVector_eq_sum h _ (fun j => (j.factorial : ℝ) * coefficient N j H)

private theorem twistedCoefficientOfVector_of_limit {D n : ℕ} (h : n ≤ D)
    (μ : Measure InfiniteHermitian) (H : InfiniteHermitian) :
    twistedCoefficientOfVector h (twistedRowShiftLimit n)
      (fun j => (j.val.factorial : ℝ) * coefficientLimit μ j.val H) =
      twistedCoefficientLimitOfMatrix μ n H :=
  twistedCoefficientOfVector_eq_sum h _ (fun j => (j.factorial : ℝ) * coefficientLimit μ j H)

private theorem continuous_twistedCoefficientOfVector {D n : ℕ} (h : n ≤ D) (w : ℕ → ℂ) :
    Continuous (twistedCoefficientOfVector h w) := by
  unfold twistedCoefficientOfVector
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _))

private theorem twistedCoefficientOfVector_eq_twistedY {D n : ℕ} (h : n ≤ D)
    (C : JointMoments.Configuration) :
    twistedCoefficientOfVector h (twistedRowShiftLimit n)
      (fun j => newtonY (configurationQ C) j.val) = Proposal.twistedY n C := by
  rw [twistedCoefficientOfVector_eq_sum, Proposal.twistedY]
  simp only [← proposal_Y_eq_configurationNewton]
  rw [← sum_range_reflect (fun j => twistedRowShiftLimit n j * (Proposal.Y j C : ℂ))]
  simp only [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [twistedRowShiftLimit, Nat.sub_sub_self hj', Nat.choose_symm hj']

/-- The real and imaginary parts of every mixed pair of twisted factorial
coefficients pass to the corresponding configuration expectation. -/
theorem tendsto_huaPickrell_twistedRowCoefficient_pair (s : ℝ) (hs : 0 ≤ s)
    (hs₂ : (1/2 : ℝ) < s) (n m : ℕ) :
    Integrable (fun C => Proposal.twistedY n C * conj (Proposal.twistedY m C))
      (Proposal.pointLaw s hs).toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, twistedRowCoefficient n x * conj (twistedRowCoefficient m x)
      ∂Proposal.finiteLaw N s) atTop
      (𝓝 (∫ C, Proposal.twistedY n C * conj (Proposal.twistedY m C)
        ∂(Proposal.pointLaw s hs).toMeasure)) := by
  have hp : -(1/2 : ℝ) < s := by linarith
  let μ := (huaPickrellMatrixLaw s hp).toMeasure
  let ν := (Proposal.pointLaw s hs).toMeasure
  let D := max n m
  have hn : n ≤ D := le_max_left _ _
  have hm : m ≤ D := le_max_right _ _
  let Q (C : JointMoments.Configuration) (j : Fin (D+1)) := newtonY (configurationQ C) j.val
  let A (H : InfiniteHermitian) (j : Fin (D+1)) := (j.val.factorial : ℝ) * coefficientLimit μ j.val H
  let T (v : Fin (D+1) → ℝ) : ℂ :=
    twistedCoefficientOfVector hn (twistedRowShiftLimit n) v *
      conj (twistedCoefficientOfVector hm (twistedRowShiftLimit m) v)
  have hA : AEMeasurable A μ := by
    apply AEMeasurable.of_eval
    intro j
    exact aemeasurable_const.mul ((huaPickrellMatrixLaw_coefficient_convergence s 2 hp
      (by norm_num) (by linarith) j.val).2.2.1.aemeasurable)
  have hQ : Measurable Q := by
    apply Measurable.of_eval
    intro j
    exact (continuous_newtonY j.val).measurable.comp
      (measurable_pi_iff.mpr fun k => measurable_configurationQ k)
  have hT : Continuous T := (continuous_twistedCoefficientOfVector hn _).mul
    (Complex.continuous_conj.comp (continuous_twistedCoefficientOfVector hm _))
  have hTQ (C : JointMoments.Configuration) : T (Q C) =
      Proposal.twistedY n C * conj (Proposal.twistedY m C) := by
    simp only [T, Q, twistedCoefficientOfVector_eq_twistedY]
  have hTA (H : InfiniteHermitian) : T (A H) =
      twistedCoefficientLimitOfMatrix μ n H * conj (twistedCoefficientLimitOfMatrix μ m H) := by
    simp only [T, A, twistedCoefficientOfVector_of_limit]
  have hMap : μ.map A = ν.map Q :=
    map_huaPickrell_coefficientLimits_eq_configurationNewton s (by linarith) D
  have hLp (r : ℕ) := tendstoLp_huaPickrell_twistedCoefficient s hp hs₂ r
  obtain ⟨hi, ht⟩ := tendsto_integral_mul_conj_of_tendstoLp_two (hLp n) (hLp m)
  have hI : Integrable (fun C => Proposal.twistedY n C * conj (Proposal.twistedY m C)) ν := by
    have hi' : Integrable (T ∘ A) μ := by simpa only [Function.comp_def, hTA] using hi
    have h := (integrable_map_measure hT.aestronglyMeasurable hA).mpr hi'
    rw [hMap, integrable_map_measure hT.aestronglyMeasurable hQ.aemeasurable] at h
    simpa only [Function.comp_def, hTQ] using h
  have hLimitEq : (∫ H, twistedCoefficientLimitOfMatrix μ n H *
      conj (twistedCoefficientLimitOfMatrix μ m H) ∂μ) =
        ∫ C, Proposal.twistedY n C * conj (Proposal.twistedY m C) ∂ν := by
    have h := congrArg (fun v : Measure (Fin (D+1) → ℝ) => ∫ x, T x ∂v) hMap
    rw [integral_map hA hT.aestronglyMeasurable,
      integral_map hQ.aemeasurable hT.aestronglyMeasurable] at h
    simpa only [hTA, hTQ] using h
  rw [hLimitEq] at ht
  refine ⟨hI, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop D] with N hN
  have hRank : D ≤ N+1 := by omega
  let U (v : Fin (D+1) → ℝ) : ℂ :=
    twistedCoefficientOfVector hn (twistedRowShiftFactor (N+1) n) v *
      conj (twistedCoefficientOfVector hm (twistedRowShiftFactor (N+1) m) v)
  have hU : Continuous U := (continuous_twistedCoefficientOfVector hn _).mul
    (Complex.continuous_conj.comp (continuous_twistedCoefficientOfVector hm _))
  have hu := integral_factorialCoefficient_eq_finiteLaw s hp N D U hU.measurable
  simpa only [Function.comp_def, U, twistedCoefficientOfVector_of_matrix, twistedCoefficientOfVector_eq_sum,
    ← twistedRowCoefficient_eq_sum (hn.trans hRank), ← twistedRowCoefficient_eq_sum (hm.trans hRank)]
    using hu

/-- The diagonal of the mixed coefficient limit is the second absolute
moment in the second identity of (11). -/
theorem tendsto_huaPickrell_twistedRowCoefficient_norm_sq (s : ℝ) (hs : 0 ≤ s)
    (hs₂ : (1/2 : ℝ) < s) (n : ℕ) :
    Integrable (fun C => ‖Proposal.twistedY n C‖^2) (Proposal.pointLaw s hs).toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, ‖twistedRowCoefficient n x‖^2 ∂Proposal.finiteLaw N s) atTop
      (𝓝 (∫ C, ‖Proposal.twistedY n C‖^2 ∂(Proposal.pointLaw s hs).toMeasure)) := by
  obtain ⟨hi, ht⟩ := tendsto_huaPickrell_twistedRowCoefficient_pair s hs hs₂ n n
  have hsq (z : ℂ) : z * conj z = (‖z‖^2 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hsq] at hi ht
  have hiRe := hi.re
  change Integrable (fun C => ((‖Proposal.twistedY n C‖^2 : ℝ) : ℂ).re) _ at hiRe
  have hi' : Integrable (fun C => ‖Proposal.twistedY n C‖^2) (Proposal.pointLaw s hs).toMeasure :=
    by simpa only [Complex.ofReal_re] using hiRe
  simp_rw [integral_complex_ofReal] at ht
  refine ⟨hi', ?_⟩
  exact Complex.continuous_re.continuousAt.tendsto.comp ht

end

end ExchangeableArrays
