import ExchangeableArrays.ApplicationStatements
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! The second moments in Corollary 1.6, derived from the mixed shifted covariance. -/

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators ComplexConjugate Topology

namespace ExchangeableArrays

noncomputable section

/-- The real factor in the mixed shifted covariance. -/
def huaPickrellCovarianceKernel (s : ℝ) (n m : ℕ) : ℝ :=
  let a := 2 * s - 1
  a / (a + (n : ℝ) + (m : ℝ)) *
    ((ascPochhammer ℝ n).eval s / (ascPochhammer ℝ n).eval a) *
    ((ascPochhammer ℝ m).eval s / (ascPochhammer ℝ m).eval a)

/-- The untwisted second moment in rising-factorial form. -/
def huaPickrellUntwistedMomentValue (s : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
    (n.choose i : ℝ) * (n.choose j : ℝ) * (-2 : ℝ)^(i + j) *
      huaPickrellCovarianceKernel s i j

/-- The printed product expression for the twisted second moment. -/
def huaPickrellPrintedTwistedMoment (s : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ)^(2 * n) * ((2 * s - 1) / (2 * s - 1 + 2 * (n : ℝ))) *
    ∏ l ∈ Icc 1 n, (((l : ℝ) + s - 1) / ((l : ℝ) + 2 * s - 2))^2

/-- The printed Gamma double sum for the untwisted second moment. -/
def huaPickrellPrintedUntwistedMoment (s : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ)^(2 * n) * ((2 * s - 1) / (∏ l ∈ Icc 1 n, (2 * s - 2 + (l : ℝ))^2)) *
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (n.choose i : ℝ) * (n.choose j : ℝ) *
        ((-2 : ℝ)^(-(2 * (n : ℤ)) + (i : ℤ) + (j : ℤ)) / (2 * s - 1 + (i : ℝ) + (j : ℝ))) *
        (Real.Gamma (s + (i : ℝ)) * Real.Gamma (s + (j : ℝ)) * Real.Gamma (2 * s + (n : ℝ) - 1)^2 /
          (Real.Gamma (2 * s + (i : ℝ) - 1) * Real.Gamma (2 * s + (j : ℝ) - 1) * Real.Gamma s^2))

private theorem binomial_cancel_inner (z : ℂ) (f : ℕ → ℂ) {n j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ Icc j n, (z^(n - i) * (n.choose i : ℂ)) *
        ((-z)^(i - j) * (i.choose j : ℂ) * f j) =
      ((n.choose j : ℂ) * f j) * (0 : ℂ)^(n - j) := by
  rw [← Finset.Ico_succ_right_eq_Icc j n, Finset.sum_Ico_eq_sum_range,
    show Order.succ n - j = (n - j) + 1 by change (n + 1) - j = _; omega]
  calc
    _ = ((n.choose j : ℂ) * f j) *
        (∑ d ∈ range (n - j + 1), (-z)^d * z^(n - j - d) * ((n - j).choose d : ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      have hc : (n.choose (j + d) : ℂ) * ((j + d).choose j : ℂ) =
          (n.choose j : ℂ) * ((n - j).choose d : ℂ) := by
        have h := Nat.choose_mul (n := n) (k := j + d) (s := j) (by omega)
        rw [Nat.add_sub_cancel_left] at h
        exact_mod_cast h
      rw [show j + d - j = d by omega, show n - (j + d) = n - j - d by omega]
      calc
        _ = ((n.choose (j + d) : ℂ) * ((j + d).choose j : ℂ)) *
            (z^(n - j - d) * (-z)^d * f j) := by ring
        _ = _ := by rw [hc]; ring
    _ = _ := by rw [← add_pow, neg_add_cancel]

private theorem binomial_cancel (z : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (n + 1), (z^(n - i) * (n.choose i : ℂ)) *
      (∑ j ∈ range (i + 1), (-z)^(i - j) * (i.choose j : ℂ) * f j)) = f n := by
  have hswap : ∀ i j : ℕ, i ∈ range (n + 1) ∧ j ∈ range (i + 1) ↔
      i ∈ Icc j n ∧ j ∈ range (n + 1) := by
    intro i j
    simp only [mem_range, mem_Icc]
    omega
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' hswap]
  calc
    _ = ∑ j ∈ range (n + 1), ((n.choose j : ℂ) * f j) * (0 : ℂ)^(n - j) :=
      Finset.sum_congr rfl fun j hj => binomial_cancel_inner z f (by have := mem_range.mp hj; omega)
    _ = _ := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro j hj hjn
        have hn : n - j ≠ 0 := by have := mem_range.mp hj; omega
        simp [zero_pow hn]
      · simp

private theorem proposal_twistedY_eq_sum (n : ℕ) (C : JointMoments.Configuration) :
    Proposal.twistedY n C =
      ∑ j ∈ range (n + 1), (-Complex.I)^(n - j) * (n.choose j : ℂ) * (Proposal.Y j C : ℂ) := by
  rw [Proposal.twistedY, ← sum_range_reflect
    (fun j => (-Complex.I)^(n - j) * (n.choose j : ℂ) * (Proposal.Y j C : ℂ))]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j hj
  have hn : j ≤ n := by have := mem_range.mp hj; omega
  rw [Nat.sub_sub_self hn, Nat.choose_symm hn]

/-- Inverting the binomial twist replaces the phase `-I` by `I`. -/
theorem proposal_Y_eq_sum_twistedY (n : ℕ) (C : JointMoments.Configuration) :
    (Proposal.Y n C : ℂ) =
      ∑ j ∈ range (n + 1), Complex.I^(n - j) * (n.choose j : ℂ) * Proposal.twistedY j C := by
  simp_rw [proposal_twistedY_eq_sum]
  exact (binomial_cancel Complex.I (fun j => (Proposal.Y j C : ℂ)) n).symm

/-- The mixed complex covariance of the twisted configuration statistics. -/
def HuaPickrellMixedCovariance (s : ℝ) (hs₀ : 0 ≤ s) : Prop :=
  ∀ i j : ℕ, (∫ C, Proposal.twistedY i C * conj (Proposal.twistedY j C)
      ∂(Proposal.pointLaw s hs₀).toMeasure) =
    (-2 * Complex.I)^i * (2 * Complex.I)^j * (huaPickrellCovarianceKernel s i j : ℂ)

/-- Integrability of every mixed twisted product. -/
def HuaPickrellMixedIntegrable (s : ℝ) (hs₀ : 0 ≤ s) : Prop :=
  ∀ i j : ℕ, Integrable (fun C => Proposal.twistedY i C * conj (Proposal.twistedY j C))
    (Proposal.pointLaw s hs₀).toMeasure

private theorem norm_square_complex (z : ℂ) : z * conj z = (‖z‖^2 : ℝ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem diagonal_covariance_phase (n : ℕ) :
    (-2 * Complex.I)^n * (2 * Complex.I)^n = ((2 : ℝ)^(2 * n) : ℂ) := by
  have h : (-2 * Complex.I) * (2 * Complex.I) = (2 : ℂ)^2 := by
    calc
      _ = (-4 : ℂ) * Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; norm_num
  rw [← mul_pow, h, ← pow_mul]
  norm_cast

private theorem untwisted_covariance_phase {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (Complex.I^(n - i) * (-Complex.I)^(n - j)) *
      ((-2 * Complex.I)^i * (2 * Complex.I)^j) = ((-2 : ℝ)^(i + j) : ℂ) := by
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, ← pow_two, Complex.I_sq, neg_neg]
  calc
    _ = (((-2 : ℂ)^i) * ((-2 : ℂ)^j)) *
        ((Complex.I^(n - i) * Complex.I^i) *
          ((-Complex.I)^(n - j) * (-Complex.I)^j)) := by
      rw [show 2 * Complex.I = (-2 : ℂ) * (-Complex.I) by ring, mul_pow, mul_pow]
      ring
    _ = _ := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hi, ← pow_add, Nat.sub_add_cancel hj,
        ← mul_pow, hI, one_pow, mul_one]
      norm_cast

/-- The mixed covariance on the diagonal gives the twisted second moment. -/
theorem integral_twistedY_sq_of_mixedCovariance {s : ℝ} {hs₀ : 0 ≤ s}
    (hInt : HuaPickrellMixedIntegrable s hs₀) (hCov : HuaPickrellMixedCovariance s hs₀) (n : ℕ) :
    Integrable (fun C => ‖Proposal.twistedY n C‖^2) (Proposal.pointLaw s hs₀).toMeasure ∧
      (∫ C, ‖Proposal.twistedY n C‖^2 ∂(Proposal.pointLaw s hs₀).toMeasure) =
        (2 : ℝ)^(2 * n) * huaPickrellCovarianceKernel s n n := by
  have hi := hInt n n
  have hv := hCov n n
  simp_rw [norm_square_complex] at hi hv
  refine ⟨?_, ?_⟩
  · have hr := hi.re
    change Integrable (fun C => ((‖Proposal.twistedY n C‖^2 : ℝ) : ℂ).re) _ at hr
    simpa only [Complex.ofReal_re] using hr
  · rw [integral_complex_ofReal, diagonal_covariance_phase] at hv
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hv

/-- Inverting the twist gives the real double sum for the ordinary second moment. -/
theorem integral_Y_sq_of_mixedCovariance {s : ℝ} {hs₀ : 0 ≤ s}
    (hInt : HuaPickrellMixedIntegrable s hs₀) (hCov : HuaPickrellMixedCovariance s hs₀) (n : ℕ) :
    Integrable (fun C => |Proposal.Y n C|^2) (Proposal.pointLaw s hs₀).toMeasure ∧
      (∫ C, |Proposal.Y n C|^2 ∂(Proposal.pointLaw s hs₀).toMeasure) =
        huaPickrellUntwistedMomentValue s n := by
  let μ := (Proposal.pointLaw s hs₀).toMeasure
  let A (j : ℕ) := Complex.I^(n - j) * (n.choose j : ℂ)
  let f (i j : ℕ) (C : JointMoments.Configuration) :=
    (A i * conj (A j)) * (Proposal.twistedY i C * conj (Proposal.twistedY j C))
  have hEq (C : JointMoments.Configuration) :
      ((|Proposal.Y n C|^2 : ℝ) : ℂ) =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f i j C := by
    have hY : (Proposal.Y n C : ℂ) * conj (Proposal.Y n C : ℂ) = ((|Proposal.Y n C|^2 : ℝ) : ℂ) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_square_complex (Proposal.Y n C : ℂ)
    rw [← hY, proposal_Y_eq_sum_twistedY, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f, A]
    rw [map_mul]
    ring
  have hf (i j) : Integrable (f i j) μ := (hInt i j).const_mul _
  have hC : Integrable (fun C => ((|Proposal.Y n C|^2 : ℝ) : ℂ)) μ := by
    simp_rw [hEq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j
  refine ⟨?_, ?_⟩
  · have hr := hC.re
    change Integrable (fun C => ((|Proposal.Y n C|^2 : ℝ) : ℂ).re) μ at hr
    simpa only [Complex.ofReal_re] using hr
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [hEq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hf _ j)]
    unfold huaPickrellUntwistedMomentValue
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [f]
    rw [integral_const_mul, hCov i j]
    have hp := untwisted_covariance_phase (n := n)
      (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
    simp only [A, map_mul, map_pow, Complex.conj_I, map_natCast]
    calc
      _ = ((n.choose i : ℂ) * (n.choose j : ℂ)) *
          ((Complex.I^(n - i) * (-Complex.I)^(n - j)) *
            ((-2 * Complex.I)^i * (2 * Complex.I)^j)) *
            (huaPickrellCovarianceKernel s i j : ℂ) := by ring
      _ = _ := by rw [hp, Complex.ofReal_pow]

private theorem asc_eval_eq_prod_Icc (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = ∏ l ∈ Icc 1 n, (a + (l : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_Icc_succ_top (by omega), ← ih]
    push_cast
    ring

private theorem asc_eval_eq_gamma_ratio (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (ascPochhammer ℝ n).eval x = Real.Gamma (x + (n : ℝ)) / Real.Gamma x := by
  induction n with
  | zero => simp [ne_of_gt (Real.Gamma_pos_of_pos hx)]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity : x + (n : ℝ) ≠ 0)]
    ring

private theorem neg_two_zpow_eq (n i j : ℕ) :
    (-2 : ℝ)^(-(2 * (n : ℤ)) + (i : ℤ) + (j : ℤ)) =
      (-2 : ℝ)^(i + j) / (2 : ℝ)^(2 * n) := by
  rw [show -(2 * (n : ℤ)) + (i : ℤ) + (j : ℤ) =
    ((i + j : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ) by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  rw [(show Even (2 * n) from ⟨n, by omega⟩).neg_pow]

/-- The diagonal kernel is the product in Corollary 1.6. -/
theorem huaPickrell_twistedKernel_eq_printed (s : ℝ) (n : ℕ) :
    (2 : ℝ)^(2 * n) * huaPickrellCovarianceKernel s n n =
      huaPickrellPrintedTwistedMoment s n := by
  have hnum : ∏ l ∈ Icc 1 n, ((l : ℝ) + s - 1) = (ascPochhammer ℝ n).eval s := by
    rw [asc_eval_eq_prod_Icc]
    exact Finset.prod_congr rfl fun l _ => by ring
  have hden : ∏ l ∈ Icc 1 n, ((l : ℝ) + 2 * s - 2) =
      (ascPochhammer ℝ n).eval (2 * s - 1) := by
    rw [asc_eval_eq_prod_Icc]
    exact Finset.prod_congr rfl fun l _ => by ring
  simp only [huaPickrellCovarianceKernel, huaPickrellPrintedTwistedMoment]
  rw [Finset.prod_pow, Finset.prod_div_distrib, hnum, hden,
    show 2 * s - 1 + (n : ℝ) + (n : ℝ) = 2 * s - 1 + 2 * (n : ℝ) by ring, pow_two]
  ring

/-- Converting the rising factors to Gamma ratios gives the printed double sum. -/
theorem huaPickrell_untwistedMomentValue_eq_printed {s : ℝ} (hs : (1 / 2 : ℝ) < s) (n : ℕ) :
    huaPickrellUntwistedMomentValue s n = huaPickrellPrintedUntwistedMoment s n := by
  have hs₀ : 0 < s := by linarith
  have ha : 0 < 2 * s - 1 := by linarith
  have hprod : (∏ l ∈ Icc 1 n, (2 * s - 2 + (l : ℝ))^2) =
      ((ascPochhammer ℝ n).eval (2 * s - 1))^2 := by
    rw [Finset.prod_pow, asc_eval_eq_prod_Icc]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by ring
  unfold huaPickrellUntwistedMomentValue huaPickrellPrintedUntwistedMoment
  rw [hprod]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hArg (k : ℕ) : 2 * s + (k : ℝ) - 1 = 2 * s - 1 + (k : ℝ) := by ring
  simp only [huaPickrellCovarianceKernel, asc_eval_eq_gamma_ratio s hs₀,
    asc_eval_eq_gamma_ratio (2 * s - 1) ha, hArg, neg_two_zpow_eq]
  have hγs := (Real.Gamma_pos_of_pos hs₀).ne'
  have hγa := (Real.Gamma_pos_of_pos ha).ne'
  have hγi := (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * s - 1 + (i : ℝ))).ne'
  have hγj := (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * s - 1 + (j : ℝ))).ne'
  have hγn := (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * s - 1 + (n : ℝ))).ne'
  have hden : 2 * s - 1 + (i : ℝ) + (j : ℝ) ≠ 0 := by positivity
  field_simp [hγs, hγa, hγi, hγj, hγn, hden]

/-- The printed product for the twisted configuration statistic. -/
theorem integral_twistedY_sq_eq_printed_of_mixedCovariance {s : ℝ} {hs₀ : 0 ≤ s}
    (hInt : HuaPickrellMixedIntegrable s hs₀) (hCov : HuaPickrellMixedCovariance s hs₀) (n : ℕ) :
    Integrable (fun C => ‖Proposal.twistedY n C‖^2) (Proposal.pointLaw s hs₀).toMeasure ∧
      (∫ C, ‖Proposal.twistedY n C‖^2 ∂(Proposal.pointLaw s hs₀).toMeasure) =
        huaPickrellPrintedTwistedMoment s n := by
  simpa only [huaPickrell_twistedKernel_eq_printed] using integral_twistedY_sq_of_mixedCovariance hInt hCov n

/-- The printed Gamma sum for the ordinary configuration statistic. -/
theorem integral_Y_sq_eq_printed_of_mixedCovariance {s : ℝ} {hs₀ : 0 ≤ s}
    (hs : (1 / 2 : ℝ) < s)
    (hInt : HuaPickrellMixedIntegrable s hs₀) (hCov : HuaPickrellMixedCovariance s hs₀) (n : ℕ) :
    Integrable (fun C => |Proposal.Y n C|^2) (Proposal.pointLaw s hs₀).toMeasure ∧
      (∫ C, |Proposal.Y n C|^2 ∂(Proposal.pointLaw s hs₀).toMeasure) =
        huaPickrellPrintedUntwistedMoment s n := by
  simpa only [huaPickrell_untwistedMomentValue_eq_printed hs] using integral_Y_sq_of_mixedCovariance hInt hCov n

private def betaCoefficient (s : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * (-2 : ℝ)^i *
    ((ascPochhammer ℝ i).eval s / (ascPochhammer ℝ i).eval (2 * s - 1))

private def betaPolynomial (s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), betaCoefficient s n i * t^i

private theorem betaPolynomial_zero (s : ℝ) (n : ℕ) : betaPolynomial s n 0 = 1 := by
  rw [betaPolynomial, Finset.sum_eq_single 0]
  · simp [betaCoefficient]
  · intro i _ hi
    simp [zero_pow hi]
  · simp

private def betaWeightedSquare (s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (2 * s - 1) * t^(2 * s - 1 - 1) * betaPolynomial s n t ^ 2

private theorem betaWeightedSquare_expand (s : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    betaWeightedSquare s n t =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        ((2 * s - 1) * betaCoefficient s n i * betaCoefficient s n j) *
          t^(2 * s - 1 + (i : ℝ) + (j : ℝ) - 1) := by
  simp only [betaWeightedSquare, betaPolynomial, pow_two, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h_pow : t^(2 * s - 1 - 1) * t^i * t^j = t^(2 * s - 1 + (i : ℝ) + (j : ℝ) - 1) := by
    rw [← Real.rpow_natCast t i, ← Real.rpow_natCast t j, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  calc
    _ = ((2 * s - 1) * betaCoefficient s n i * betaCoefficient s n j) *
        (t^(2 * s - 1 - 1) * t^i * t^j) := by ring
    _ = _ := by rw [h_pow]

private theorem betaPower_integral {r : ℝ} (hr : -1 < r) :
    (∫ t : ℝ in Set.Ioc 0 1, t^r) = 1 / (r + 1) := by
  rw [← intervalIntegral.integral_of_le (μ := volume) zero_le_one,
    integral_rpow (Or.inl hr), Real.one_rpow,
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

private theorem betaWeightedSquare_integral {s : ℝ} (hs : (1 / 2 : ℝ) < s) (n : ℕ) :
    IntegrableOn (betaWeightedSquare s n) (Set.Ioc 0 1) ∧
      (∫ t in Set.Ioc (0 : ℝ) 1, betaWeightedSquare s n t) =
        huaPickrellUntwistedMomentValue s n := by
  let g (i j : ℕ) (t : ℝ) :=
    ((2 * s - 1) * betaCoefficient s n i * betaCoefficient s n j) *
      t^(2 * s - 1 + (i : ℝ) + (j : ℝ) - 1)
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have h_exp (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      betaWeightedSquare s n t = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), g i j t :=
    betaWeightedSquare_expand s n ht.1
  have h_ae : (betaWeightedSquare s n) =ᵐ[μ]
      (fun t => ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), g i j t) :=
    (ae_restrict_mem measurableSet_Ioc).mono h_exp
  have hr (i j : ℕ) : -1 < 2 * s - 1 + (i : ℝ) + (j : ℝ) - 1 :=
    by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have hi (i j : ℕ) : Integrable (g i j) μ :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (hr i j)).1).const_mul _
  constructor
  · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j).congr h_ae.symm
  · rw [integral_congr_ae h_ae, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
    unfold huaPickrellUntwistedMomentValue
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [g]
    rw [integral_const_mul, betaPower_integral (hr i j)]
    simp only [betaCoefficient, huaPickrellCovarianceKernel, sub_add_cancel, pow_add]
    ring

/-- The real double sum is strictly positive because it is the integral of a
square against the positive Beta density, and the polynomial has constant term one. -/
theorem huaPickrell_untwistedMomentValue_pos {s : ℝ} (hs : (1 / 2 : ℝ) < s) (n : ℕ) :
    0 < huaPickrellUntwistedMomentValue s n := by
  obtain ⟨hInt, hEq⟩ := betaWeightedSquare_integral hs n
  rw [← hEq]
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have ha : 0 < 2 * s - 1 := by linarith
  have hnonneg : 0 ≤ᵐ[μ] betaWeightedSquare s n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg ht.1.le _)) (sq_nonneg _)
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hInt).2
  have hCont : Continuous (betaPolynomial s n) := by
    unfold betaPolynomial
    fun_prop
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < betaPolynomial s n t := by
    apply hCont.continuousAt.tendsto.eventually
    rw [betaPolynomial_zero]
    exact Ioi_mem_nhds zero_lt_one
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hNear
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  have hε₁ : ε ≤ 1 := min_le_right _ _
  have hε₀ : ε ≤ δ := min_le_left _ _
  have hsub : Set.Ioo (0 : ℝ) ε ⊆ Function.support (betaWeightedSquare s n) := by
    intro t ht
    have hb : 0 < betaPolynomial s n t := hδ' (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le hε₀)
    exact (mul_pos (mul_pos ha (Real.rpow_pos_of_pos ht.1 _)) (pow_pos hb _)).ne'
  have hsubIoc : Set.Ioo (0 : ℝ) ε ⊆ Set.Ioc 0 1 :=
    fun _ ht => ⟨ht.1, ht.2.le.trans hε₁⟩
  have hvol : 0 < μ (Set.Ioo (0 : ℝ) ε) := by
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsubIoc,
      Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hε
  exact hvol.trans_le (measure_mono hsub)

/-- Every shifted covariance factor in the real kernel is strictly positive. -/
theorem huaPickrellCovarianceKernel_pos {s : ℝ} (hs : (1 / 2 : ℝ) < s) (i j : ℕ) :
    0 < huaPickrellCovarianceKernel s i j := by
  have hs₀ : 0 < s := by linarith
  have ha : 0 < 2 * s - 1 := by linarith
  simp only [huaPickrellCovarianceKernel]
  exact mul_pos (mul_pos (div_pos ha (by positivity))
    (div_pos (ascPochhammer_pos i s hs₀) (ascPochhammer_pos i _ ha)))
    (div_pos (ascPochhammer_pos j s hs₀) (ascPochhammer_pos j _ ha))

private theorem measure_pos_of_sq_integral_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => f x ^ 2) μ) (h : 0 < ∫ x, f x ^ 2 ∂μ) :
    0 < μ {x | 0 < f x} := by
  have hp := (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (f x)) hi).mp h
  have heq : {x | 0 < f x} = Function.support (fun x => f x ^ 2) := by
    ext x
    change 0 < f x ↔ f x ^ 2 ≠ 0
    constructor
    · intro hx
      exact pow_ne_zero 2 hx.ne'
    · intro hx
      exact lt_of_le_of_ne (hn x) (fun he => hx (by rw [← he]; norm_num))
  rwa [heq]

/-- Both formulas and both positive-probability conclusions of Corollary 1.6,
given the mixed shifted covariance. -/
theorem huaPickrell_secondMoments_of_mixedCovariance {s : ℝ} {hs₀ : 0 ≤ s}
    (hs : (1 / 2 : ℝ) < s)
    (hInt : HuaPickrellMixedIntegrable s hs₀) (hCov : HuaPickrellMixedCovariance s hs₀) (n : ℕ) :
    let μ := (Proposal.pointLaw s hs₀).toMeasure
    (∫ C, |Proposal.Y n C|^2 ∂μ) = huaPickrellPrintedUntwistedMoment s n ∧
      (∫ C, ‖Proposal.twistedY n C‖^2 ∂μ) = huaPickrellPrintedTwistedMoment s n ∧
      0 < μ {C | 0 < ‖Proposal.twistedY n C‖} ∧ 0 < μ {C | 0 < |Proposal.Y n C|} := by
  obtain ⟨hiY, hY⟩ := integral_Y_sq_of_mixedCovariance hInt hCov n
  obtain ⟨hiT, hT⟩ := integral_twistedY_sq_of_mixedCovariance hInt hCov n
  refine ⟨hY.trans (huaPickrell_untwistedMomentValue_eq_printed hs n),
    hT.trans (huaPickrell_twistedKernel_eq_printed s n), ?_, ?_⟩
  · apply measure_pos_of_sq_integral_pos (fun _ => norm_nonneg _) hiT
    rw [hT]
    exact mul_pos (pow_pos (by norm_num) _) (huaPickrellCovarianceKernel_pos hs n n)
  · apply measure_pos_of_sq_integral_pos (fun _ => abs_nonneg _) hiY
    rw [hY]
    exact huaPickrell_untwistedMomentValue_pos hs n

end
end ExchangeableArrays
