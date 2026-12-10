module

public import SymplecticOrthogonal.JacobiFirstMean
public import SymplecticOrthogonal.JacobiMehlerHeine

import InverseWishart.GammaRatios
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Sturm–Liouville identities for finite Jacobi polynomials on `(0,1)`. -/

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem jacobiWeight_succ_left {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    jacobiWeight (a + 1) b x = x * jacobiWeight a b x := by
  simp only [jacobiWeight, Real.rpow_eq_pow, Real.rpow_add_one hx.1.ne']
  ring

private theorem jacobiWeight_succ_succ {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    jacobiWeight (a + 1) (b + 1) x = x * (1 - x) * jacobiWeight a b x := by
  simp only [jacobiWeight, Real.rpow_eq_pow, Real.rpow_add_one hx.1.ne',
    Real.rpow_add_one (sub_pos.mpr hx.2).ne']
  ring

/-- The Jacobi differential expression on polynomials in the shifted variable. -/
def jacobiDifferentialOperator (a b : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  (X - X ^ 2) * p.derivative.derivative + (C (a + 1) - C (a + b + 2) * X) * p.derivative

private theorem eval_jacobiDifferentialOperator (a b : ℝ) (p : Polynomial ℝ) (x : ℝ) :
    (jacobiDifferentialOperator a b p).eval x =
      x * (1 - x) * p.derivative.derivative.eval x +
        (a + 1 - (a + b + 2) * x) * p.derivative.eval x := by
  simp only [jacobiDifferentialOperator, eval_add, eval_mul, eval_sub, eval_C, eval_pow, eval_X]
  ring

private theorem eval_jacobiDifferentialOperator_of_eigen {a b lam : ℝ} {p : Polynomial ℝ}
    (hp : jacobiDifferentialOperator a b p + C lam * p = 0) (x : ℝ) :
    (jacobiDifferentialOperator a b p).eval x = -lam * p.eval x := by
  have h := congrArg (Polynomial.eval x) hp
  simp only [eval_add, eval_mul, eval_C, eval_zero] at h
  linarith only [h]

/-- The boundary term `x^(a+1) (1-x)^(b+1) R(x)` vanishes at zero and one. -/
theorem integral_jacobiPolynomialDivergence_eq_zero {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (R : Polynomial ℝ) :
    (∫ x in Ioo (0 : ℝ) 1, jacobiWeight a b x *
      (x * (1 - x) * R.derivative.eval x + (a + 1 - (a + b + 2) * x) * R.eval x)) = 0 := by
  have haz : 0 < a + 1 := by linarith
  have hzero := integral_jacobiFluxDeriv_eq_zero (a := a + 1) (b := b) haz hb
    R.continuous R.derivative.continuous (fun x _ => R.hasDerivAt x) (l := 0) (u := 1)
    le_rfl zero_le_one le_rfl (Or.inl rfl) (Or.inl rfl)
  refine (setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)).trans hzero
  rw [jacobiWeight_succ_left (a := a) hx]
  field_simp [hx.1.ne']
  ring

/-- Eigenpolynomials with distinct Jacobi eigenvalues are orthogonal for the Jacobi weight. -/
theorem jacobiPolynomial_orthogonal_of_ode {a b lam mu : ℝ} (ha : -1 < a) (hb : -1 < b)
    {p q : Polynomial ℝ} (hp : jacobiDifferentialOperator a b p + C lam * p = 0)
    (hq : jacobiDifferentialOperator a b q + C mu * q = 0) (hDistinct : lam ≠ mu) :
    (∫ x in Ioo (0 : ℝ) 1, jacobiWeight a b x * p.eval x * q.eval x) = 0 := by
  let R := p.derivative * q - p * q.derivative
  have hR : R.derivative = p.derivative.derivative * q - p * q.derivative.derivative := by
    simp only [R, derivative_sub, derivative_mul]
    ring
  have hzero := integral_jacobiPolynomialDivergence_eq_zero ha hb R
  have hcancel (x : ℝ) : jacobiWeight a b x *
      (x * (1 - x) * R.derivative.eval x + (a + 1 - (a + b + 2) * x) * R.eval x) =
      (mu - lam) * (jacobiWeight a b x * p.eval x * q.eval x) := by
    calc
      _ = jacobiWeight a b x * ((jacobiDifferentialOperator a b p).eval x * q.eval x -
          p.eval x * (jacobiDifferentialOperator a b q).eval x) := by
        simp only [hR, R, eval_jacobiDifferentialOperator, eval_mul, eval_sub]
        ring
      _ = _ := by
        rw [eval_jacobiDifferentialOperator_of_eigen hp, eval_jacobiDifferentialOperator_of_eigen hq]
        ring
  simp_rw [hcancel, integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hDistinct))

/-- A polynomial multiplied by the Jacobi weight is integrable on the orthogonality interval. -/
theorem integrableOn_jacobiWeight_mul_polynomial {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (p : Polynomial ℝ) : IntegrableOn (fun x => jacobiWeight a b x * p.eval x) (Ioo 0 1) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).bddAbove_image
    p.continuous.norm.continuousOn
  apply (integrableOn_jacobiWeight ha hb).mul_bdd p.continuous.measurable.aestronglyMeasurable
  exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hM ⟨x, Ioo_subset_Icc_self hx, rfl⟩

/-- The Jacobi weighted Dirichlet integral equals eigenvalue times squared norm. -/
theorem jacobiPolynomial_energy_of_ode {a b lam : ℝ} (ha : -1 < a) (hb : -1 < b)
    {p : Polynomial ℝ} (hp : jacobiDifferentialOperator a b p + C lam * p = 0) :
    (∫ x in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) x * p.derivative.eval x ^ 2) =
      lam * ∫ x in Ioo (0 : ℝ) 1, jacobiWeight a b x * p.eval x ^ 2 := by
  let R := p.derivative * p
  have hzero := integral_jacobiPolynomialDivergence_eq_zero ha hb R
  have hcancel (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : jacobiWeight a b x *
      (x * (1 - x) * R.derivative.eval x + (a + 1 - (a + b + 2) * x) * R.eval x) =
      jacobiWeight (a + 1) (b + 1) x * p.derivative.eval x ^ 2 -
        lam * (jacobiWeight a b x * p.eval x ^ 2) := by
    calc
      _ = jacobiWeight a b x * ((jacobiDifferentialOperator a b p).eval x * p.eval x +
          x * (1 - x) * p.derivative.eval x ^ 2) := by
        simp only [R, derivative_mul, eval_jacobiDifferentialOperator, eval_add, eval_mul]
        ring
      _ = _ := by
        rw [eval_jacobiDifferentialOperator_of_eigen hp, jacobiWeight_succ_succ hx]
        ring
  have h := (setIntegral_congr_fun measurableSet_Ioo hcancel).symm.trans hzero
  have hint₁ : IntegrableOn (fun x => jacobiWeight (a + 1) (b + 1) x * p.derivative.eval x ^ 2)
      (Ioo 0 1) := by
    refine (integrableOn_jacobiWeight_mul_polynomial
      (show -1 < a + 1 by linarith) (show -1 < b + 1 by linarith) (p.derivative ^ 2)).congr_fun
        (fun x _ => ?_) measurableSet_Ioo
    exact congrArg (jacobiWeight (a + 1) (b + 1) x * ·) (Polynomial.eval_pow 2)
  have hint₂ : IntegrableOn (fun x => jacobiWeight a b x * p.eval x ^ 2) (Ioo 0 1) := by
    refine (integrableOn_jacobiWeight_mul_polynomial ha hb (p ^ 2)).congr_fun
      (fun x _ => ?_) measurableSet_Ioo
    exact congrArg (jacobiWeight a b x * ·) (Polynomial.eval_pow 2)
  rw [integral_sub hint₁ (hint₂.const_mul lam), integral_const_mul, sub_eq_zero] at h
  exact h

/-- The polynomial eigenvalues are strictly increasing for the Jacobi parameter range. -/
theorem strictMono_jacobiPolynomial_eigenvalue {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    StrictMono (fun n : ℕ => (n : ℝ) * (n + a + b + 1)) := by
  intro m n hmn
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt hmn)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hlt : (m : ℝ) < n := by exact_mod_cast hmn
  have hs : 0 < (n : ℝ) + m + a + b + 1 := by linarith
  nlinarith only [mul_pos (sub_pos.mpr hlt) hs]

/-- Distinct finite Jacobi endpoint polynomials are orthogonal on `(0,1)`. -/
theorem jacobiEndpointPolynomial_orthogonal {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {m n : ℕ} (hmn : m ≠ n) :
    (∫ x in Ioo (0 : ℝ) 1, jacobiWeight a b x * (jacobiEndpointPolynomial a b m).eval x *
      (jacobiEndpointPolynomial a b n).eval x) = 0 :=
  jacobiPolynomial_orthogonal_of_ode ha hb
    (jacobiEndpointPolynomial_ode a b ha m) (jacobiEndpointPolynomial_ode a b ha n)
    ((strictMono_jacobiPolynomial_eigenvalue ha hb).injective.ne hmn)

/-- Squared norm with the polynomial's endpoint prefactor removed. -/
def jacobiEndpointSqNorm (a b : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, jacobiWeight a b x * (jacobiEndpointPolynomial a b n).eval x ^ 2

/-- The real Beta integral in the shifted coordinate. -/
theorem integral_jacobiWeight_eq_gamma {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    (∫ x in Ioo (0 : ℝ) 1, jacobiWeight a b x) =
      Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2) := by
  let A : ℂ := (a : ℂ) + 1
  let B : ℂ := (b : ℂ) + 1
  have hA : 0 < A.re := by simp [A]; linarith
  have hB : 0 < B.re := by simp [B]; linarith
  have h := Complex.betaIntegral_eq_Gamma_mul_div A B hA hB
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at h
  have hc : (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (A - 1) * (1 - (x : ℂ)) ^ (B - 1)) =
      ∫ x in Ioo (0 : ℝ) 1, (jacobiWeight a b x : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl]
    simp only [A, B, add_sub_cancel_right, jacobiWeight, Real.rpow_eq_pow, Complex.ofReal_mul,
      ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  rw [hc, integral_complex_ofReal] at h
  have hAB : A + B = ((a + b + 2 : ℝ) : ℂ) := by
    simp only [A, B]
    push_cast
    ring
  have hA' : A = ((a + 1 : ℝ) : ℂ) := by simp [A]
  have hB' : B = ((b + 1 : ℝ) : ℂ) := by simp [B]
  rw [hAB, hA', hB', Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div] at h
  exact Complex.ofReal_injective h

/-- The degree-zero normalization, including `a+b+1=0`. -/
theorem jacobiEndpointSqNorm_zero {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    jacobiEndpointSqNorm a b 0 = Real.Gamma (b + 1) /
      (Real.Gamma (a + 1) * Real.Gamma (a + b + 2)) := by
  have hp : jacobiEndpointPolynomial a b 0 = C (Real.Gamma (a + 1))⁻¹ := by
    simp [jacobiEndpointPolynomial, jacobiEndpointCoefficient, monomial_zero_left]
  unfold jacobiEndpointSqNorm
  simp only [hp, eval_C]
  rw [integral_mul_const, integral_jacobiWeight_eq_gamma ha hb]
  have hG₁ := (Real.Gamma_pos_of_pos (show 0 < a + 1 by linarith)).ne'
  have hG₂ := (Real.Gamma_pos_of_pos (show 0 < a + b + 2 by linarith)).ne'
  field_simp [hG₁, hG₂]

/-- The exact norm recurrence after removing the endpoint prefactor. -/
theorem jacobiEndpointSqNorm_succ {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    jacobiEndpointSqNorm a b (n + 1) = ((n : ℝ) + 1) * (n + a + b + 2) *
      jacobiEndpointSqNorm (a + 1) (b + 1) n := by
  let p := jacobiEndpointPolynomial a b (n + 1)
  let q := jacobiEndpointPolynomial (a + 1) (b + 1) n
  let lam : ℝ := ((n : ℝ) + 1) * (n + a + b + 2)
  have harg : (n : ℝ) + 1 + a + b + 1 = n + a + b + 2 := by ring
  have he : jacobiDifferentialOperator a b p + C lam * p = 0 := by
    have h := jacobiEndpointPolynomial_ode a b ha (n + 1)
    simpa only [p, lam, jacobiDifferentialOperator, Nat.cast_add, Nat.cast_one, harg] using h
  have hd : p.derivative = C (-lam) * q := by
    simpa only [p, q, lam, neg_mul, harg] using derivative_jacobiEndpointPolynomial_succ a b n
  have henergy := jacobiPolynomial_energy_of_ode ha hb he
  change (∫ x in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) x * p.derivative.eval x ^ 2) =
    lam * jacobiEndpointSqNorm a b (n + 1) at henergy
  have hP : (∫ x in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) x * p.derivative.eval x ^ 2) =
      lam ^ 2 * jacobiEndpointSqNorm (a + 1) (b + 1) n := by
    unfold jacobiEndpointSqNorm
    rw [hd, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [eval_mul, eval_C, q]; ring
  rw [hP] at henergy
  have hlam : 0 < lam := by
    unfold lam
    exact mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  apply mul_left_cancel₀ hlam.ne'
  change lam * jacobiEndpointSqNorm a b (n + 1) =
    lam * (lam * jacobiEndpointSqNorm (a + 1) (b + 1) n)
  rw [← henergy]
  ring

private theorem jacobiEndpointSqNorm_gamma_succ (n : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    jacobiEndpointSqNorm a b (n + 1) = ((n + 1).factorial : ℝ) * Real.Gamma (n + b + 2) /
      ((2 * (n : ℝ) + a + b + 3) * Real.Gamma (n + a + 2) * Real.Gamma (n + a + b + 2)) := by
  induction n generalizing a b with
  | zero =>
    rw [jacobiEndpointSqNorm_succ ha hb 0,
      jacobiEndpointSqNorm_zero (show -1 < a + 1 by linarith) (show -1 < b + 1 by linarith)]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_one, Nat.cast_one, one_mul, mul_zero]
    rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
      show a + 1 + (b + 1) + 2 = (a + b + 2 + 1) + 1 by ring,
      Real.Gamma_add_one (show a + b + 2 + 1 ≠ 0 by linarith),
      Real.Gamma_add_one (show a + b + 2 ≠ 0 by linarith)]
    have hG₁ := (Real.Gamma_pos_of_pos (show 0 < a + 2 by linarith)).ne'
    have hG₂ := (Real.Gamma_pos_of_pos (show 0 < a + b + 2 by linarith)).ne'
    field_simp [hG₁, hG₂, show a + b + 2 ≠ 0 by linarith,
      show a + b + 2 + 1 ≠ 0 by linarith, show a + b + 3 ≠ 0 by linarith]
    ring
  | succ n ih =>
    rw [jacobiEndpointSqNorm_succ ha hb (n + 1),
      ih (show -1 < a + 1 by linarith) (show -1 < b + 1 by linarith), Nat.factorial_succ (n + 1)]
    push_cast
    let j : ℝ := n
    have hj : 0 ≤ j := Nat.cast_nonneg _
    change (j + 1 + 1) * (j + 1 + a + b + 2) *
        (↑(n + 1).factorial * Real.Gamma (j + (b + 1) + 2) /
          ((2 * j + (a + 1) + (b + 1) + 3) * Real.Gamma (j + (a + 1) + 2) *
            Real.Gamma (j + (a + 1) + (b + 1) + 2))) =
      ((j + 1 + 1) * ↑(n + 1).factorial) * Real.Gamma (j + 1 + b + 2) /
        ((2 * (j + 1) + a + b + 3) * Real.Gamma (j + 1 + a + 2) *
          Real.Gamma (j + 1 + a + b + 2))
    rw [show j + (b + 1) + 2 = j + 1 + b + 2 by ring,
      show j + (a + 1) + 2 = j + 1 + a + 2 by ring,
      show 2 * j + (a + 1) + (b + 1) + 3 = 2 * (j + 1) + a + b + 3 by ring,
      show j + (a + 1) + (b + 1) + 2 = (j + 1 + a + b + 2) + 1 by ring,
      Real.Gamma_add_one (show j + 1 + a + b + 2 ≠ 0 by linarith)]
    have hG₁ := (Real.Gamma_pos_of_pos (show 0 < j + 1 + a + 2 by linarith)).ne'
    have hG₂ := (Real.Gamma_pos_of_pos (show 0 < j + 1 + a + b + 2 by linarith)).ne'
    field_simp [hG₁, hG₂, show j + 1 + a + b + 2 ≠ 0 by linarith,
      show 2 * (j + 1) + a + b + 3 ≠ 0 by linarith]

/-- The Gamma normalization for positive degree in the shifted variable. -/
theorem jacobiEndpointSqNorm_eq_gamma (n : ℕ) {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hn : 0 < n) :
    jacobiEndpointSqNorm a b n = (n.factorial : ℝ) * Real.Gamma (n + b + 1) /
      ((2 * (n : ℝ) + a + b + 1) * Real.Gamma (n + a + 1) * Real.Gamma (n + a + b + 1)) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    push_cast
    rw [show (n : ℝ) + 1 + b + 1 = n + b + 2 by ring,
      show 2 * ((n : ℝ) + 1) + a + b + 1 = 2 * n + a + b + 3 by ring,
      show (n : ℝ) + 1 + a + 1 = n + a + 2 by ring,
      show (n : ℝ) + 1 + a + b + 1 = n + a + b + 2 by ring]
    exact jacobiEndpointSqNorm_gamma_succ n ha hb

/-- The norms are strictly positive throughout the Jacobi parameter range. -/
theorem jacobiEndpointSqNorm_pos (n : ℕ) {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    0 < jacobiEndpointSqNorm a b n := by
  induction n generalizing a b with
  | zero =>
    rw [jacobiEndpointSqNorm_zero ha hb]
    apply div_pos (Real.Gamma_pos_of_pos (by linarith))
    exact mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  | succ n ih =>
    rw [jacobiEndpointSqNorm_succ ha hb n]
    exact mul_pos (mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (ih (by linarith) (by linarith))

/-- The normalization of the shifted Jacobi polynomials used in the projection limit. -/
theorem tendsto_jacobiEndpointSqNorm_scaled {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Tendsto (fun n : ℕ => jacobiEndpointSqNorm a b n * (n : ℝ) ^ (2 * a + 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  let d := a + b + 1
  have hd : -1 < d := by dsimp [d]; linarith
  let R (s : ℝ) (n : ℕ) := Real.Gamma (n + s + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ s)
  have hR (s : ℝ) (hs : -1 < s) : Tendsto (R s) atTop (𝓝 1) :=
    InverseWishart.tendsto_gammaFactorialRatio s hs
  have hcoef : Tendsto (fun n : ℕ => ((n : ℝ) + d) / (2 * (n : ℝ) + d)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
    have hsmall : Tendsto (fun n : ℕ => d / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat d
    have h1 : Tendsto (fun n : ℕ => 1 + d / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
    have h2 : Tendsto (fun n : ℕ => 2 + d / (n : ℝ)) atTop (𝓝 2) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add hsmall
    refine (h1.div h2 (by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hden : 0 < 2 * (n : ℝ) + d := by linarith
    have hden' : (2 + d / (n : ℝ)) ≠ 0 := by
      rw [show 2 + d / (n : ℝ) = (2 * (n : ℝ) + d) / (n : ℝ) by field_simp [hn'.ne']]
      exact div_ne_zero hden.ne' hn'.ne'
    change (1 + d / (n : ℝ)) / (2 + d / (n : ℝ)) = ((n : ℝ) + d) / (2 * (n : ℝ) + d)
    field_simp [hn'.ne', hden.ne', hden']
  have h := ((hR b hb).div ((hR a ha).mul (hR d hd)) (by norm_num)).mul hcoef
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let j : ℝ := n
  have hj : 0 < j := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast hn
  have hj1 : 1 ≤ j := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hG : 0 < j + d := by linarith
  have hden : 0 < 2 * j + d := by linarith
  have hG₁ : Real.Gamma (j + a + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (show 0 < j + a + 1 by linarith)).ne'
  have hG₂ := (Real.Gamma_pos_of_pos hG).ne'
  have hfact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hpow (s : ℝ) : j ^ s ≠ 0 := (Real.rpow_pos_of_pos hj s).ne'
  have hpowEq : j ^ (2 * a + 1) = j ^ a * j ^ d / j ^ b := by
    rw [← Real.rpow_add hj, ← Real.rpow_sub hj]
    congr 1
    unfold d
    ring
  rw [jacobiEndpointSqNorm_eq_gamma n ha hb hn]
  change ((Real.Gamma (j + b + 1) / ((n.factorial : ℝ) * j ^ b)) /
    ((Real.Gamma (j + a + 1) / ((n.factorial : ℝ) * j ^ a)) *
      (Real.Gamma (j + d + 1) / ((n.factorial : ℝ) * j ^ d)))) * ((j + d) / (2 * j + d)) =
      (n.factorial : ℝ) * Real.Gamma (j + b + 1) /
        ((2 * j + a + b + 1) * Real.Gamma (j + a + 1) * Real.Gamma (j + a + b + 1)) *
          j ^ (2 * a + 1)
  rw [Real.Gamma_add_one hG.ne', hpowEq,
    show 2 * j + a + b + 1 = 2 * j + d by dsimp [d]; ring,
    show j + a + b + 1 = j + d by dsimp [d]; ring]
  field_simp [hfact, hpow, hG₁, hG₂, hG.ne', hden.ne']

/-- Reciprocal Jacobi normalization for each summand of the projection kernel. -/
theorem tendsto_jacobiEndpointSqNorm_inv_scaled {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Tendsto (fun n : ℕ => (jacobiEndpointSqNorm a b n)⁻¹ / (n : ℝ) ^ (2 * a + 1)) atTop (𝓝 2) := by
  have h := (tendsto_jacobiEndpointSqNorm_scaled ha hb).inv₀ (by norm_num)
  rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h
  simpa only [mul_inv_rev, div_eq_mul_inv, mul_comm] using h

end SymplecticOrthogonal
