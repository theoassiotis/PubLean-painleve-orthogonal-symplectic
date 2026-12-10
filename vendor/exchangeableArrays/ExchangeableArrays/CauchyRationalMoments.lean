module

public import ExchangeableArrays.CauchyMomentBounds
public import ExchangeableArrays.NewtonLimits
public import CauchyMoments.CauchyPolynomialIntegral
public import CauchyMoments.PositiveRational
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! Rational Cauchy moments on their full strict degree domain, including odd maximal degrees. The scalar integrals use the bundled `CauchyMoments` modules. 

-/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial CauchyMoments
open scoped BigOperators

namespace ExchangeableArrays

/-- The scalar mass used to cancel the common Gamma factors. -/
def scalarCauchyMass (A : ℝ) : ℝ := ∫ x : ℝ, cauchyWeight A x

def scalarCauchyMoment (A : ℝ) (d : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ d * cauchyWeight A x

theorem scalarCauchyMass_pos {A : ℝ} (hA : 1 / 2 < A) : 0 < scalarCauchyMass A := by
  have h := integral_cauchyMonomial_even A 0 (by norm_num; linarith)
  simp only [Nat.mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add, sub_zero] at h
  unfold scalarCauchyMass
  rw [h]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))

/- The recurrence proof is adapted from
CauchyMoments.GeneralizedCauchyRational.cauchyMonomial_integral_recurrence,
at the same pin. Keeping this scalar argument here avoids importing the
unrelated generalized kernel construction. -/
private theorem scalarCauchyMoment_recurrence (A : ℝ) (d : ℕ)
    (hd : ((d + 2 : ℕ) : ℝ) < 2 * A - 1) :
    (2 * A - (d : ℝ) - 3) * scalarCauchyMoment A (d + 2) =
      ((d : ℝ) + 1) * scalarCauchyMoment A d := by
  have hd0 : (d : ℝ) < 2 * A - 1 := by push_cast at hd; linarith
  unfold scalarCauchyMoment
  rw [integral_cauchyMonomial A (d+2) hd, integral_cauchyMonomial A d hd0]
  have ha : ((d : ℝ) + 1) / 2 ≠ 0 := by positivity
  have hb : A - ((d : ℝ) + 1) / 2 - 1 ≠ 0 := by push_cast at hd; linarith
  have hshift : (((d+2 : ℕ) : ℝ) + 1) / 2 = ((d : ℝ) + 1) / 2 + 1 := by push_cast; ring
  have hgb := Real.Gamma_add_one hb
  rw [show A - ((d : ℝ) + 1) / 2 - 1 + 1 = A - ((d : ℝ) + 1) / 2 by ring] at hgb
  rw [hshift, Real.Gamma_add_one ha]
  rw [show A - (((d : ℝ) + 1) / 2 + 1) = A - ((d : ℝ) + 1) / 2 - 1 by ring, hgb]
  simp only [pow_add, neg_one_sq, mul_one]
  ring

/-- Every normalized scalar moment is rational on the full translated
strict degree domain; no enlargement to an even degree budget is needed. -/
theorem rationalOnPositive_scalarCauchyMomentRatio (a : ℝ) (d : ℕ)
    (hd : (d : ℝ) ≤ 2 * a - 1) :
    RationalOnPositive (fun t : PositiveParameter =>
      scalarCauchyMoment (t.val + a) d / scalarCauchyMass (t.val + a)) := by
  induction d using Nat.twoStepInduction with
  | zero =>
    have he (t : PositiveParameter) :
        scalarCauchyMoment (t.val + a) 0 / scalarCauchyMass (t.val + a) = 1 := by
      have hA : 1 / 2 < t.val + a := by norm_num at hd; linarith [t.property]
      simp only [scalarCauchyMoment, pow_zero, one_mul]
      exact div_self (scalarCauchyMass_pos hA).ne'
    simpa only [he] using RationalOnPositive.const 1
  | one =>
    have he (t : PositiveParameter) :
        scalarCauchyMoment (t.val + a) 1 / scalarCauchyMass (t.val + a) = 0 := by
      have hdeg : (1 : ℝ) < 2 * (t.val + a) - 1 := by norm_num at hd; linarith [t.property]
      unfold scalarCauchyMoment
      rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, integral_cauchyMonomial_odd _ 0 (by simpa using hdeg), zero_div]
    simpa only [he] using RationalOnPositive.const 0
  | more d ih _ =>
    have hprev := ih (by push_cast at hd ⊢; linarith)
    have hden (t : PositiveParameter) : 2 * (t.val + a) - (d : ℝ) - 3 ≠ 0 := by
      push_cast at hd
      linarith [t.property]
    have hfactor : RationalOnPositive (fun t : PositiveParameter =>
        ((d : ℝ) + 1) / (2 * (t.val + a) - (d : ℝ) - 3)) :=
      (RationalOnPositive.const _).div
        (((((RationalOnPositive.parameter.add (RationalOnPositive.const a)).const_mul 2).sub
          (RationalOnPositive.const (d : ℝ))).sub (RationalOnPositive.const 3))) hden
    have he (t : PositiveParameter) :
        scalarCauchyMoment (t.val + a) (d+2) / scalarCauchyMass (t.val + a) =
        (((d : ℝ) + 1) / (2 * (t.val + a) - (d : ℝ) - 3)) *
          (scalarCauchyMoment (t.val + a) d / scalarCauchyMass (t.val + a)) := by
      have hdeg : ((d+2 : ℕ) : ℝ) < 2 * (t.val + a) - 1 := by linarith [t.property]
      have hm := scalarCauchyMoment_recurrence (t.val + a) d hdeg
      rw [div_mul_eq_mul_div, ← mul_div_assoc, ← hm]
      rw [mul_div_assoc, mul_div_cancel_left₀ _ (hden t)]
    simpa only [he] using hfactor.mul hprev


/-- The independent-coordinate weight before insertion of the Vandermonde. -/
def productCauchyWeight {ι : Type*} [Fintype ι] (A : ℝ) (x : ι → ℝ) : ℝ :=
  ∏ i, cauchyWeight A (x i)

/-- Products of scalar moment ratios are rational under the exact
per-coordinate degree budget. -/
theorem rationalOnPositive_productCauchyMomentRatio {ι : Type*} [Fintype ι]
    (a : ℝ) (d : ι → ℕ) (hd : ∀ i, (d i : ℝ) ≤ 2 * a - 1) :
    RationalOnPositive (fun t : PositiveParameter =>
      (∫ x : ι → ℝ, (∏ i, x i ^ d i) * productCauchyWeight (t.val + a) x) /
        scalarCauchyMass (t.val + a) ^ Fintype.card ι) := by
  have hr := RationalOnPositive.finset_prod Finset.univ
    (fun i t => scalarCauchyMoment (t.val + a) (d i) / scalarCauchyMass (t.val + a))
    (fun i _ => rationalOnPositive_scalarCauchyMomentRatio a (d i) (hd i))
  convert hr using 1
  funext t
  simp only [productCauchyWeight, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i : ι => fun y : ℝ => y ^ d i * cauchyWeight (t.val + a) y)]
  simp only [scalarCauchyMoment, scalarCauchyMass, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]

theorem integrable_productCauchyMonomial {ι : Type*} [Fintype ι]
    (a : ℝ) (d : ι → ℕ) (hd : ∀ i, (d i : ℝ) ≤ 2 * a - 1)
    (t : PositiveParameter) :
    Integrable (fun x : ι → ℝ => (∏ i, x i ^ d i) * productCauchyWeight (t.val + a) x) := by
  simp only [productCauchyWeight, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i => integrable_cauchyMonomial (t.val + a) (d i)
    (by linarith [hd i, t.property]))

/-- Arbitrary multivariate polynomial moments, normalized by scalar masses,
are rational with no parity enlargement of their coordinate degrees. -/
theorem rationalOnPositive_cauchyPolynomialIntegral {ι : Type*} [Fintype ι]
    (a : ℝ) (P : MvPolynomial ι ℝ)
    (hP : ∀ i, (P.degreeOf i : ℝ) ≤ 2 * a - 1) :
    RationalOnPositive (fun t : PositiveParameter =>
      (∫ x : ι → ℝ, MvPolynomial.eval x P * productCauchyWeight (t.val + a) x) /
        scalarCauchyMass (t.val + a) ^ Fintype.card ι) := by
  classical
  have hd (d : ι →₀ ℕ) (hds : d ∈ P.support) (i : ι) : (d i : ℝ) ≤ 2 * a - 1 :=
by
      have h : (d i : ℝ) ≤ (P.degreeOf i : ℝ) := by
        exact_mod_cast MvPolynomial.le_degreeOf_of_mem_support i hds
      exact h.trans (hP i)
  have hr := RationalOnPositive.finset_sum P.support
    (fun d t => P.coeff d *
      ((∫ x : ι → ℝ, (∏ i, x i ^ d i) * productCauchyWeight (t.val + a) x) /
        scalarCauchyMass (t.val + a) ^ Fintype.card ι))
    (fun d hds => (rationalOnPositive_productCauchyMomentRatio a d (hd d hds)).const_mul _)
  convert hr using 1
  funext t
  have hexpand (x : ι → ℝ) :
      MvPolynomial.eval x P * productCauchyWeight (t.val + a) x =
      ∑ d ∈ P.support, P.coeff d *
        ((∏ i, x i ^ d i) * productCauchyWeight (t.val + a) x) := by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum, Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro d _
    rw [integral_const_mul, mul_div_assoc]
  · intro d hds
    exact (integrable_productCauchyMonomial a d (hd d hds) t).const_mul _

theorem integrable_cauchyPolynomial {ι : Type*} [Fintype ι]
    (a : ℝ) (P : MvPolynomial ι ℝ)
    (hP : ∀ i, (P.degreeOf i : ℝ) ≤ 2 * a - 1) (t : PositiveParameter) :
    Integrable (fun x : ι → ℝ => MvPolynomial.eval x P * productCauchyWeight (t.val + a) x) := by
  classical
  have hd (d : ι →₀ ℕ) (hds : d ∈ P.support) (i : ι) : (d i : ℝ) ≤ 2 * a - 1 :=
by
      have h : (d i : ℝ) ≤ (P.degreeOf i : ℝ) := by
        exact_mod_cast MvPolynomial.le_degreeOf_of_mem_support i hds
      exact h.trans (hP i)
  simp_rw [MvPolynomial.eval_eq', Finset.sum_mul]
  apply integrable_finsetSum
  intro d hds
  simpa only [mul_assoc] using (integrable_productCauchyMonomial a d (hd d hds) t).const_mul (P.coeff d)

/-- Quotients of polynomial Cauchy integrals are rational whenever the
normalizing polynomial integral never vanishes on the translated domain. -/
theorem rationalOnPositive_cauchyPolynomialRatio {ι : Type*} [Fintype ι]
    (a : ℝ) (P Q : MvPolynomial ι ℝ)
    (hP : ∀ i, (P.degreeOf i : ℝ) ≤ 2 * a - 1)
    (hQ : ∀ i, (Q.degreeOf i : ℝ) ≤ 2 * a - 1)
    (hMass : ∀ t : PositiveParameter, scalarCauchyMass (t.val + a) ^ Fintype.card ι ≠ 0)
    (hQne : ∀ t : PositiveParameter,
      (∫ x : ι → ℝ, MvPolynomial.eval x Q * productCauchyWeight (t.val + a) x) ≠ 0) :
    RationalOnPositive (fun t : PositiveParameter =>
      (∫ x : ι → ℝ, MvPolynomial.eval x P * productCauchyWeight (t.val + a) x) /
        (∫ x : ι → ℝ, MvPolynomial.eval x Q * productCauchyWeight (t.val + a) x)) := by
  have hr := (rationalOnPositive_cauchyPolynomialIntegral a P hP).div
    (rationalOnPositive_cauchyPolynomialIntegral a Q hQ)
    (fun t => div_ne_zero (hQne t) (hMass t))
  convert hr using 1
  funext t
  exact (div_div_div_cancel_right₀ (hMass t) _ _).symm


/- The Vandermonde expansion and coordinate-degree argument follow `CircJacMoments.HuaPickrellRationality` and the expansion in `JointMoments.TraceVandermondeExpansion`. 



-/
/-- The Vandermonde polynomial, with its explicit determinant expansion. -/
def vandermondePolynomial (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  ∑ σ : Equiv.Perm (Fin N), MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ i : Fin N, MvPolynomial.X (σ i) ^ i.val

theorem eval_vandermondePolynomial {N : ℕ} (x : Fin N → ℝ) :
    MvPolynomial.eval x (vandermondePolynomial N) = (Matrix.vandermonde x).det := by
  rw [Matrix.det_apply']
  simp only [vandermondePolynomial, map_sum, map_mul, map_prod, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.vandermonde_apply]

/-- Each variable has degree at most `N-1` in the Vandermonde. -/
theorem degreeOf_vandermondePolynomial (N : ℕ) (i : Fin N) :
    (vandermondePolynomial N).degreeOf i ≤ N - 1 := by
  classical
  open MvPolynomial in
  unfold vandermondePolynomial
  apply (degreeOf_sum_le i Finset.univ _).trans
  apply Finset.sup_le
  intro σ _
  apply (degreeOf_C_mul_le _ i _).trans
  have he : (∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℝ) ^ j.val) =
      ∏ j : Fin N, X j ^ (σ.symm j).val := by
    simpa only [Equiv.symm_apply_apply] using
      Equiv.prod_comp σ (fun j => (X j : MvPolynomial (Fin N) ℝ) ^ (σ.symm j).val)
  rw [he]
  apply (degreeOf_prod_le i Finset.univ _).trans
  have hsum : (∑ j : Fin N, (X j ^ (σ.symm j).val : MvPolynomial (Fin N) ℝ).degreeOf i) =
      (σ.symm i).val := by
    rw [Finset.sum_eq_single i]
    · exact degreeOf_X_self_pow i _
    · intro j _ hji
      exact degreeOf_X_pow_of_ne _ hji.symm
    · simp
  rw [hsum]
  omega

/-- The unnormalized Vandermonde mass is finite and strictly positive on its
full Cauchy domain. This supplies a nonzero denominator for rationality. -/
theorem cauchyVandermonde_mass_pos (N : ℕ) {A : ℝ} (hA : (N : ℝ) - 1 / 2 < A) :
    0 < ∫ x : Fin N → ℝ, squaredVandermonde x * productCauchyWeight A x := by
  have heq (x : Fin N → ℝ) : squaredVandermonde x * productCauchyWeight A x =
      cauchyDensityWeight N (A - N) x := by
    unfold productCauchyWeight cauchyDensityWeight CauchyMoments.cauchyWeight
    congr 2
    funext i
    congr 1
    ring
  simp_rw [heq]
  apply integral_pos_of_integrable_nonneg_nonzero
  · unfold cauchyDensityWeight squaredVandermonde
    simp only [Matrix.det_vandermonde]
    apply Continuous.mul
    · fun_prop
    · apply continuous_finsetProd
      intro i _
      exact (continuous_const.add ((continuous_apply i).pow 2)).rpow_const
        (fun x => Or.inl (by positivity))
  · have hi := integrable_product_abs_rpow_cauchyDensityWeight N (p := 0) (s := A - N)
      le_rfl (by linarith)
    simpa only [Real.rpow_zero, Finset.prod_const_one, one_mul] using hi
  · exact cauchyDensityWeight_nonneg N (A - N)
  · let x : Fin N → ℝ := fun i => (i.val : ℝ)
    have hx : Function.Injective x := by
      intro i j hij
      apply Fin.ext
      dsimp [x] at hij
      exact_mod_cast hij
    have hv := Matrix.det_vandermonde_ne_zero_iff.mpr hx
    exact mul_ne_zero (pow_ne_zero 2 hv)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => (Real.rpow_pos_of_pos (by positivity) _).ne'))


/-- A normalized joint polynomial Cauchy expectation is rational on its full
strict moment half-line. Odd degree budgets are retained exactly. -/
theorem rationalOnPositive_cauchyPolynomialExpectation (N R : ℕ)
    (P : MvPolynomial (Fin N) ℝ) (hP : ∀ i, P.degreeOf i ≤ R) :
    RationalOnPositive (fun t : PositiveParameter =>
      (∫ x : Fin N → ℝ, MvPolynomial.eval x P *
        cauchyDensityWeight N (t.val + ((R : ℝ) - 1) / 2) x) /
      (∫ x : Fin N → ℝ, cauchyDensityWeight N (t.val + ((R : ℝ) - 1) / 2) x)) := by
  let a : ℝ := (N : ℝ) + ((R : ℝ) - 1) / 2
  let V := vandermondePolynomial N
  have ha : (N : ℝ) - 1 / 2 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) R]
  have hV (i : Fin N) : (V ^ 2).degreeOf i ≤ 2 * (N - 1) :=
    (MvPolynomial.degreeOf_pow_le i V 2).trans
      (Nat.mul_le_mul_left 2 (degreeOf_vandermondePolynomial N i))
  have hnum (i : Fin N) : ((P * V ^ 2).degreeOf i : ℝ) ≤ 2 * a - 1 := by
    have h := (MvPolynomial.degreeOf_mul_le i P (V ^ 2)).trans (Nat.add_le_add (hP i) (hV i))
    have hN : 1 ≤ N := by have hi := i.isLt; omega
    have hc : ((P * V ^ 2).degreeOf i : ℝ) ≤ ((R + 2 * (N-1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN] at hc
    norm_num at hc
    dsimp [a]
    linarith
  have hden (i : Fin N) : ((V ^ 2).degreeOf i : ℝ) ≤ 2 * a - 1 := by
    have h := hV i
    have hN : 1 ≤ N := by have hi := i.isLt; omega
    have hc : ((V ^ 2).degreeOf i : ℝ) ≤ ((2 * (N-1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub hN] at hc
    norm_num at hc
    dsimp [a]
    linarith [Nat.cast_nonneg (α := ℝ) R]
  have hMass (t : PositiveParameter) : scalarCauchyMass (t.val + a) ^ N ≠ 0 := by
    by_cases hN : N = 0
    · simp only [hN, pow_zero, ne_eq, one_ne_zero, not_false_eq_true]
    · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
      exact pow_ne_zero N (scalarCauchyMass_pos (by linarith [t.property])).ne'
  have hQne (t : PositiveParameter) :
      (∫ x : Fin N → ℝ, MvPolynomial.eval x (V ^ 2) * productCauchyWeight (t.val + a) x) ≠ 0 := by
    simp only [map_pow, V, eval_vandermondePolynomial]
    exact (cauchyVandermonde_mass_pos N (by linarith [t.property])).ne'
  have hr := rationalOnPositive_cauchyPolynomialRatio a (P * V ^ 2) (V ^ 2) hnum hden
    (by simpa only [Fintype.card_fin] using hMass) hQne
  convert hr using 1
  funext t
  have heq (x : Fin N → ℝ) : productCauchyWeight (t.val + a) x =
      ∏ i, (1 + x i ^ 2) ^ (-((N : ℝ) + (t.val + ((R : ℝ) - 1) / 2))) := by
    unfold productCauchyWeight CauchyMoments.cauchyWeight
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    dsimp [a]
    ring
  simp only [map_mul, map_pow, V, eval_vandermondePolynomial, heq,
    cauchyDensityWeight, squaredVandermonde, mul_assoc]

/-- Polynomial numerator and denominator with no pole anywhere in the exact
moment domain `R < 2s+1`, including odd `R`. -/
theorem cauchyPolynomialExpectation_rational (N R : ℕ)
    (P : MvPolynomial (Fin N) ℝ) (hP : ∀ i, P.degreeOf i ≤ R) :
    ∃ U W : Polynomial ℝ, ∀ s : ℝ, (R : ℝ) < 2 * s + 1 →
      W.eval s ≠ 0 ∧
      (∫ x : Fin N → ℝ, MvPolynomial.eval x P * cauchyDensityWeight N s x) /
        (∫ x : Fin N → ℝ, cauchyDensityWeight N s x) = U.eval s / W.eval s := by
  obtain ⟨U, W, hW, hUW⟩ := rationalOnPositive_cauchyPolynomialExpectation N R P hP
  let c : ℝ := ((R : ℝ) - 1) / 2
  refine ⟨U.comp (Polynomial.X - Polynomial.C c), W.comp (Polynomial.X - Polynomial.C c), ?_⟩
  intro s hs
  let t : PositiveParameter := ⟨s-c, by dsimp [c]; linarith⟩
  have ht : t.val + ((R : ℝ) - 1) / 2 = s := by dsimp [t, c]; ring
  constructor
  · simpa only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      using hW t
  · simpa only [ht, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      using hUW t


/-- Odd scalar degrees vanish on their exact integrability domain. -/
theorem scalarCauchyMoment_odd (A : ℝ) (j : ℕ)
    (hd : ((2 * j + 1 : ℕ) : ℝ) < 2 * A - 1) :
    scalarCauchyMoment A (2 * j + 1) = 0 :=
  integral_cauchyMonomial_odd A j hd

/-- A product monomial with any odd coordinate has zero numerator, even when
its maximal allowed degree is odd. -/
theorem integral_productCauchyMonomial_eq_zero_of_odd {ι : Type*} [Fintype ι]
    (a : ℝ) (d : ι → ℕ) (hd : ∀ i, (d i : ℝ) ≤ 2 * a - 1)
    (t : PositiveParameter) (i : ι) (j : ℕ) (hodd : d i = 2 * j + 1) :
    (∫ x : ι → ℝ, (∏ i, x i ^ d i) * productCauchyWeight (t.val + a) x) = 0 := by
  classical
  simp only [productCauchyWeight, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i : ι => fun y : ℝ => y ^ d i * cauchyWeight (t.val + a) y)]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hodd]
  exact integral_cauchyMonomial_odd _ j (by rw [← hodd]; linarith [hd i, t.property])


/-- Polynomial observables are integrable on the same full strict degree
range used by the rational expectation theorem. -/
theorem integrable_polynomial_cauchyDensityWeight (N R : ℕ)
    (P : MvPolynomial (Fin N) ℝ) (hP : ∀ i, P.degreeOf i ≤ R)
    {s : ℝ} (hs : (R : ℝ) < 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ => MvPolynomial.eval x P * cauchyDensityWeight N s x) := by
  let a : ℝ := (N : ℝ) + ((R : ℝ) - 1) / 2
  let t : PositiveParameter := ⟨s - ((R : ℝ) - 1) / 2, by linarith⟩
  let V := vandermondePolynomial N
  have hnum (i : Fin N) : ((P * V ^ 2).degreeOf i : ℝ) ≤ 2 * a - 1 := by
    have hV : (V ^ 2).degreeOf i ≤ 2 * (N - 1) :=
      (MvPolynomial.degreeOf_pow_le i V 2).trans
        (Nat.mul_le_mul_left 2 (degreeOf_vandermondePolynomial N i))
    have h := (MvPolynomial.degreeOf_mul_le i P (V ^ 2)).trans (Nat.add_le_add (hP i) hV)
    have hN : 1 ≤ N := by have hi := i.isLt; omega
    have hc : ((P * V ^ 2).degreeOf i : ℝ) ≤ ((R + 2 * (N-1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN] at hc
    norm_num at hc
    dsimp [a]
    linarith
  have hi := integrable_cauchyPolynomial a (P * V ^ 2) hnum t
  have heq : t.val + a = (N : ℝ) + s := by dsimp [t, a]; ring
  rw [heq] at hi
  simpa only [map_mul, map_pow, V, eval_vandermondePolynomial, productCauchyWeight,
    cauchyDensityWeight, squaredVandermonde, CauchyMoments.cauchyWeight, mul_assoc] using hi

/-- The finite labelled Cauchy mass cannot vanish anywhere in its domain. -/
theorem cauchyDensityWeight_mass_pos (N : ℕ) {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    0 < ∫ x : Fin N → ℝ, cauchyDensityWeight N s x := by
  simpa only [cauchyDensityWeight, productCauchyWeight, CauchyMoments.cauchyWeight] using
    (cauchyVandermonde_mass_pos N (A := (N : ℝ) + s) (by linarith))


/-- Every elementary symmetric polynomial is affine in each coordinate. -/
theorem degreeOf_esymm_le_one (N d : ℕ) (i : Fin N) :
    (MvPolynomial.esymm (Fin N) ℝ d).degreeOf i ≤ 1 := by
  classical
  unfold MvPolynomial.esymm
  apply (MvPolynomial.degreeOf_sum_le i _ _).trans
  apply Finset.sup_le
  intro J _
  apply (MvPolynomial.degreeOf_prod_le i J _).trans
  simp only [MvPolynomial.degreeOf_X]
  simp only [Finset.sum_ite_eq]
  split_ifs <;> omega

/-- The joint elementary observable as a polynomial in the row coordinates. -/
def rowElementaryProductPolynomial {ι : Type*} [Fintype ι]
    (N : ℕ) (n r : ι → ℕ) : MvPolynomial (Fin N) ℝ :=
  ∏ j, MvPolynomial.esymm (Fin N) ℝ (n j) ^ r j

theorem eval_rowElementaryProductPolynomial {ι : Type*} [Fintype ι]
    (N : ℕ) (n r : ι → ℕ) (x : Fin N → ℝ) :
    MvPolynomial.eval x (rowElementaryProductPolynomial N n r) =
      ∏ j, rowElementary x (n j) ^ r j := by
  simp only [rowElementaryProductPolynomial, map_prod, map_pow, MvPolynomial.esymm,
    MvPolynomial.eval_sum, MvPolynomial.eval_X, rowElementary]

/-- The per-coordinate budget of a joint elementary moment is the unweighted
sum of its multiplicities, independently of the elementary orders. -/
theorem degreeOf_rowElementaryProductPolynomial {ι : Type*} [Fintype ι]
    (N : ℕ) (n r : ι → ℕ) (i : Fin N) :
    (rowElementaryProductPolynomial N n r).degreeOf i ≤ ∑ j, r j := by
  unfold rowElementaryProductPolynomial
  apply (MvPolynomial.degreeOf_prod_le i Finset.univ _).trans
  apply Finset.sum_le_sum
  intro j _
  exact (MvPolynomial.degreeOf_pow_le i _ (r j)).trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (r j) (degreeOf_esymm_le_one N (n j) i))

/-- Joint elementary-symmetric Cauchy expectations are rational throughout
`∑r < 2s+1`, with a denominator free of zeros on that entire domain. -/
theorem cauchyElementaryProductExpectation_rational {ι : Type*} [Fintype ι]
    (N : ℕ) (n r : ι → ℕ) :
    ∃ U W : Polynomial ℝ, ∀ s : ℝ, ((∑ j, r j : ℕ) : ℝ) < 2 * s + 1 →
      W.eval s ≠ 0 ∧
      (∫ x : Fin N → ℝ, (∏ j, rowElementary x (n j) ^ r j) * cauchyDensityWeight N s x) /
        (∫ x : Fin N → ℝ, cauchyDensityWeight N s x) = U.eval s / W.eval s := by
  simpa only [eval_rowElementaryProductPolynomial] using
    cauchyPolynomialExpectation_rational N (∑ j, r j) (rowElementaryProductPolynomial N n r)
      (degreeOf_rowElementaryProductPolynomial N n r)

/-- Joint elementary moments are integrable under the same strict unweighted
multiplicity budget, including odd sums and the rank-zero convention. -/
theorem integrable_elementaryProduct_cauchyDensityWeight {ι : Type*} [Fintype ι]
    (N : ℕ) (n r : ι → ℕ) {s : ℝ} (hs : ((∑ j, r j : ℕ) : ℝ) < 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ =>
      (∏ j, rowElementary x (n j) ^ r j) * cauchyDensityWeight N s x) := by
  simpa only [eval_rowElementaryProductPolynomial] using
    integrable_polynomial_cauchyDensityWeight N (∑ j, r j)
      (rowElementaryProductPolynomial N n r) (degreeOf_rowElementaryProductPolynomial N n r) hs


/-- The elementary-product rationality in a common positive parameter, useful
for finite-rank sums with rational coefficients. -/
theorem rationalOnPositive_cauchyElementaryProductExpectation {ι : Type*} [Fintype ι]
    (N : ℕ) (n r : ι → ℕ) :
    RationalOnPositive (fun t : PositiveParameter =>
      (∫ x : Fin N → ℝ, (∏ j, rowElementary x (n j) ^ r j) *
        cauchyDensityWeight N (t.val + (((∑ j, r j : ℕ) : ℝ) - 1) / 2) x) /
      (∫ x : Fin N → ℝ,
        cauchyDensityWeight N (t.val + (((∑ j, r j : ℕ) : ℝ) - 1) / 2) x)) := by
  simpa only [eval_rowElementaryProductPolynomial] using
    rationalOnPositive_cauchyPolynomialExpectation N (∑ j, r j)
      (rowElementaryProductPolynomial N n r) (degreeOf_rowElementaryProductPolynomial N n r)

end ExchangeableArrays
