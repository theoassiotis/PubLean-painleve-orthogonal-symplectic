module

public import ExchangeableArrays.ShiftedHankel
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic.LinearCombination

/-! Finite generalized Laguerre coefficients for the negative-integer U entries
in equation (43), and their exact scalar shift/differential relations. -/

@[expose] public section
noncomputable section
open Polynomial
open scoped BigOperators

namespace ExchangeableArrays

/-- Rising factorial, evaluated at an arbitrary signed complex parameter. -/
def laguerreRising (z : ℂ) (j : ℕ) : ℂ := (ascPochhammer ℂ j).eval z

@[simp] theorem laguerreRising_zero (z : ℂ) : laguerreRising z 0 = 1 := by
  simp [laguerreRising]

private theorem laguerreRising_difference (z : ℂ) (j : ℕ) :
    laguerreRising z (j+1) - laguerreRising (z-1) (j+1) =
      ((j+1 : ℕ) : ℂ) * laguerreRising z j := by
  have h := congrArg (Polynomial.eval (z-1)) (ascPochhammer_succ_comp_X_add_one ℂ j)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    sub_add_cancel, Polynomial.eval_mul, Polynomial.eval_natCast, nsmul_eq_mul] at h
  exact sub_eq_iff_eq_add.mpr (by simpa only [laguerreRising, add_comm] using h)

private theorem laguerreRising_shift_mul (z : ℂ) (j : ℕ) :
    (z-1) * laguerreRising z j = (z+(j : ℂ)-1) * laguerreRising (z-1) j := by
  have hl := congrArg (Polynomial.eval (z-1)) (ascPochhammer_succ_left ℂ j)
  have hr := ascPochhammer_succ_eval (S := ℂ) j (z-1)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_one, sub_add_cancel] at hl
  unfold laguerreRising
  rw [← hl, hr]
  ring

/-- The monic-in-`2t` finite coefficient form of `(−1)^d d! L_d^α(2t)`,
with parameter `z=−α−d`. -/
def integerLaguerrePolynomial (d : ℕ) (z : ℂ) : Polynomial ℂ := by
  classical
  exact Polynomial.ofFn (d+1) (fun k =>
    (d.choose k.val : ℂ) * laguerreRising z (d-k.val) * 2 ^ k.val)

theorem coeff_integerLaguerrePolynomial (d k : ℕ) (z : ℂ) :
    (integerLaguerrePolynomial d z).coeff k =
      (d.choose k : ℂ) * laguerreRising z (d-k) * 2 ^ k := by
  classical
  unfold integerLaguerrePolynomial
  by_cases hk : k < d+1
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ hk
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk),
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- Literal finite coefficient expansion; there is no convergence hypothesis. -/
theorem eval_integerLaguerrePolynomial (d : ℕ) (z t : ℂ) :
    (integerLaguerrePolynomial d z).eval t =
      ∑ k : Fin (d+1), (d.choose k.val : ℂ) *
        laguerreRising z (d-k.val) * (2*t)^k.val := by
  classical
  unfold integerLaguerrePolynomial
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.eval_monomial, mul_pow]
  ring

/-- Differentiation is the first finite-difference relation in the signed parameter. -/
theorem integerLaguerrePolynomial_derivative (d : ℕ) (z : ℂ) :
    (integerLaguerrePolynomial d z).derivative =
      Polynomial.C 2 * (integerLaguerrePolynomial d z - integerLaguerrePolynomial d (z-1)) := by
  ext k
  rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  simp only [coeff_integerLaguerrePolynomial]
  by_cases hk : k < d
  · have hsub : d-k = (d-(k+1))+1 := by omega
    have hdiff := laguerreRising_difference z (d-(k+1))
    have hbin : (d.choose (k+1) : ℂ) * ((k+1 : ℕ) : ℂ) =
        (d.choose k : ℂ) * ((d-k : ℕ) : ℂ) := by
      exact_mod_cast Nat.choose_succ_right_eq d k
    rw [hsub] at hbin ⊢
    push_cast at hbin hdiff ⊢
    simp only [pow_succ]
    linear_combination -2 * (d.choose k : ℂ) * 2^k * hdiff +
      2 * 2^k * laguerreRising z (d-(k+1)) * hbin
  · by_cases hkd : k = d
    · subst k
      simp
    · have hdk : d < k := by omega
      simp [Nat.choose_eq_zero_of_lt hdk, Nat.choose_eq_zero_of_lt (by omega : d < k+1)]

/-- The scalar contiguous relation, with its denominator cleared. -/
theorem integerLaguerrePolynomial_contiguous (d : ℕ) (z : ℂ) :
    Polynomial.C 2 * Polynomial.X * integerLaguerrePolynomial d (z-2) =
      Polynomial.C (z-1) * integerLaguerrePolynomial d z +
        (Polynomial.C (1-(d : ℂ)-z) + Polynomial.C 2 * Polynomial.X) *
          integerLaguerrePolynomial d (z-1) := by
  ext k
  cases k with
  | zero =>
    simp only [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, coeff_integerLaguerrePolynomial, Nat.choose_zero_right,
      Nat.cast_one, one_mul, pow_zero, mul_one, Nat.sub_zero]
    have h := laguerreRising_shift_mul z d
    linear_combination -h
  | succ k =>
    simp only [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, coeff_integerLaguerrePolynomial]
    by_cases hk : k < d
    · have hsub : d-k = (d-(k+1))+1 := by omega
      have hdiff := laguerreRising_difference (z-1) (d-(k+1))
      have hz : z-1-1 = z-2 := by ring
      rw [hz] at hdiff
      have hshift := laguerreRising_shift_mul z (d-(k+1))
      have hbin : (d.choose (k+1) : ℂ) * ((k+1 : ℕ) : ℂ) =
          (d.choose k : ℂ) * ((d-k : ℕ) : ℂ) := by
        exact_mod_cast Nat.choose_succ_right_eq d k
      have hcast : (d : ℂ) = ((k+1 : ℕ) : ℂ) + ((d-(k+1) : ℕ) : ℂ) := by
        exact_mod_cast (show d = k+1+(d-(k+1)) by omega)
      rw [hsub] at hbin ⊢
      rw [hcast]
      push_cast at hbin hdiff ⊢
      simp only [pow_succ]
      linear_combination
        -2 * (d.choose k : ℂ) * 2^k * hdiff -
        (d.choose (k+1) : ℂ) * (2^k * 2) * hshift +
        (2^k * 2) * laguerreRising (z-1) (d-(k+1)) * hbin
    · by_cases hkd : k = d
      · subst k
        simp
      · have hdk : d < k := by omega
        simp [Nat.choose_eq_zero_of_lt hdk, Nat.choose_eq_zero_of_lt (by omega : d < k+1)]

/-- Finite generalized Laguerre value, with the standard normalization.
The argument is divided by two because `integerLaguerrePolynomial` uses `2t`. -/
def finiteGeneralizedLaguerre (d : ℕ) (α x : ℂ) : ℂ :=
  (-1 : ℂ)^d / (d.factorial : ℂ) *
    (integerLaguerrePolynomial d (-α-(d : ℂ))).eval (x/2)

/-- The usual signed rising-factorial coefficients of a generalized Laguerre polynomial. -/
theorem finiteGeneralizedLaguerre_eq_sum (d : ℕ) (α x : ℂ) :
    finiteGeneralizedLaguerre d α x =
      (-1 : ℂ)^d / (d.factorial : ℂ) *
        ∑ k : Fin (d+1), (d.choose k.val : ℂ) *
          laguerreRising (-α-(d : ℂ)) (d-k.val) * x^k.val := by
  unfold finiteGeneralizedLaguerre
  rw [eval_integerLaguerrePolynomial]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  ring

/-- The scalar entry in (43), for the integer degree `d=N+s−1`. -/
def integerLaguerrePhi (d m : ℕ) (t : ℂ) : ℂ :=
  Complex.exp (-t) *
    (integerLaguerrePolynomial d ((d : ℂ)+1-(m : ℂ))).eval t

theorem integerLaguerrePhi_eq_laguerre (d m : ℕ) (t : ℂ) :
    integerLaguerrePhi d m t =
      (-1 : ℂ)^d * (d.factorial : ℂ) * Complex.exp (-t) *
        finiteGeneralizedLaguerre d ((m : ℂ)-2*(d : ℂ)-1) (2*t) := by
  have hf : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hz : -((m : ℂ)-2*(d : ℂ)-1)-(d : ℂ) = (d : ℂ)+1-(m : ℂ) := by ring
  unfold integerLaguerrePhi finiteGeneralizedLaguerre
  rw [hz]
  have hs : (-1 : ℂ)^d * (-1 : ℂ)^d = 1 := by
    rw [← mul_pow]; simp
  field_simp
  linear_combination -(integerLaguerrePolynomial d ((d : ℂ)+1-(m : ℂ))).eval t * hs

/-- The exact first-time differential shift, before the change `t ↦ t/N`. -/
theorem hasDerivAt_integerLaguerrePhi (d m : ℕ) (t : ℂ) :
    HasDerivAt (integerLaguerrePhi d m)
      (integerLaguerrePhi d m t - 2*integerLaguerrePhi d (m+1) t) t := by
  have hp := (integerLaguerrePolynomial d ((d : ℂ)+1-(m : ℂ))).hasDerivAt t
  rw [integerLaguerrePolynomial_derivative, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub] at hp
  have he := ((hasDerivAt_id t).neg).cexp
  have hz : (d : ℂ)+1-((m+1 : ℕ) : ℂ) = (d : ℂ)+1-(m : ℂ)-1 := by
    push_cast; ring
  convert he.mul hp using 1
  · rfl
  · unfold integerLaguerrePhi; rw [hz]; dsimp; ring

/-- The contiguous relation in (47) with all higher times zero, including `t=0`. -/
theorem integerLaguerrePhi_contiguous (d m : ℕ) (t : ℂ) :
    2*t*integerLaguerrePhi d (m+2) t =
      ((d : ℂ)-(m : ℂ))*integerLaguerrePhi d m t +
        ((m : ℂ)-2*(d : ℂ)+2*t)*integerLaguerrePhi d (m+1) t := by
  have h := congrArg (Polynomial.eval t)
    (integerLaguerrePolynomial_contiguous d ((d : ℂ)+1-(m : ℂ)))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X] at h
  have h1 : (d : ℂ)+1-((m+1 : ℕ) : ℂ) = (d : ℂ)+1-(m : ℂ)-1 := by
    push_cast; ring
  have h2 : (d : ℂ)+1-((m+2 : ℕ) : ℂ) = (d : ℂ)+1-(m : ℂ)-2 := by
    push_cast; ring
  unfold integerLaguerrePhi
  rw [h1, h2]
  linear_combination Complex.exp (-t) * h

/-- The scalar differential identity used in the proof of Proposition 4.2. -/
theorem hasDerivAt_exp_mul_integerLaguerrePhi (d m : ℕ) (t : ℂ) :
    HasDerivAt (fun u : ℂ => Complex.exp (-u)*integerLaguerrePhi d m u)
      (-2*Complex.exp (-t)*integerLaguerrePhi d (m+1) t) t := by
  have h := (((hasDerivAt_id t).neg).cexp).mul (hasDerivAt_integerLaguerrePhi d m t)
  convert h using 1
  · rfl
  · dsimp; ring

/-- The arbitrary-order real-time version of the scalar identity quoted after (43). -/
theorem iteratedDeriv_exp_mul_integerLaguerrePhi (d m : ℕ) :
    iteratedDeriv m (fun t : ℝ => Complex.exp (-(t : ℂ))*integerLaguerrePhi d 0 (t : ℂ)) =
      fun t : ℝ => (-2 : ℂ)^m*Complex.exp (-(t : ℂ))*integerLaguerrePhi d m (t : ℂ) := by
  induction m with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h := ((hasDerivAt_exp_mul_integerLaguerrePhi d m (t : ℂ)).comp_ofReal).const_mul
      ((-2 : ℂ)^m)
    have hfun : (fun u : ℝ => (-2 : ℂ)^m*Complex.exp (-(u : ℂ))*integerLaguerrePhi d m (u : ℂ)) =
        (fun u : ℝ => (-2 : ℂ)^m*(Complex.exp (-(u : ℂ))*integerLaguerrePhi d m (u : ℂ))) := by
      funext u; ring
    rw [hfun, h.deriv, pow_succ]
    ring

/-- The scalar entry after the paper's time change `t ↦ t/N`. -/
def integerLaguerreEntry (N d m : ℕ) (t : ℂ) : ℂ :=
  integerLaguerrePhi d m (t/(N : ℂ))

theorem hasDerivAt_integerLaguerreEntry (N d m : ℕ) (t : ℂ) :
    HasDerivAt (integerLaguerreEntry N d m)
      ((integerLaguerreEntry N d m t - 2*integerLaguerreEntry N d (m+1) t)/(N : ℂ)) t := by
  have h := (hasDerivAt_integerLaguerrePhi d m (t/(N : ℂ))).comp t
    ((hasDerivAt_id t).div_const (N : ℂ))
  convert h using 1
  · rfl
  · simp only [integerLaguerreEntry, div_eq_mul_inv, one_mul]

/-- Equation (46), for complex time. -/
theorem integerLaguerreEntry_shift_eq_deriv (N d m : ℕ) (hN : 0 < N) (t : ℂ) :
    integerLaguerreEntry N d (m+1) t =
      (1/2 : ℂ)*integerLaguerreEntry N d m t -
        (N : ℂ)/2 * deriv (integerLaguerreEntry N d m) t := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [(hasDerivAt_integerLaguerreEntry N d m t).deriv]
  field_simp
  ring

/-- Equation (46) on the real time axis, with complex-valued entries. -/
theorem integerLaguerreEntry_shift_eq_real_deriv (N d m : ℕ) (hN : 0 < N) (t : ℝ) :
    integerLaguerreEntry N d (m+1) (t : ℂ) =
      (1/2 : ℂ)*integerLaguerreEntry N d m (t : ℂ) -
        (N : ℂ)/2 * deriv (fun u : ℝ => integerLaguerreEntry N d m (u : ℂ)) t := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [(hasDerivAt_integerLaguerreEntry N d m (t : ℂ)).comp_ofReal.deriv]
  field_simp
  ring

/-- The zero-higher-time recurrence, scaled by `N` and cleared of its time denominator. -/
theorem integerLaguerreEntry_contiguous (N d m : ℕ) (hN : 0 < N) (t : ℂ) :
    2*t*integerLaguerreEntry N d (m+2) t =
      (N : ℂ)*((d : ℂ)-(m : ℂ))*integerLaguerreEntry N d m t +
        ((N : ℂ)*((m : ℂ)-2*(d : ℂ))+2*t)*integerLaguerreEntry N d (m+1) t := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have h := integerLaguerrePhi_contiguous d m (t/(N : ℂ))
  unfold integerLaguerreEntry
  field_simp at h
  linear_combination h

/-- Equation (47) at zero higher times, in the paper's literal `N,s` parameters.
Clearing the denominator retains the endpoint `t=0`. -/
theorem integerLaguerreEntry_contiguous_paper (N S m : ℕ) (hN : 0 < N) (t : ℂ) :
    2*t*integerLaguerreEntry N (N+S-1) (m+2) t =
      ((N : ℂ)*((N : ℂ)+(S : ℂ)-1-(m : ℂ))) *
        integerLaguerreEntry N (N+S-1) m t +
      ((N : ℂ)*(2-2*(N : ℂ)-2*(S : ℂ)+(m : ℂ))+2*t) *
        integerLaguerreEntry N (N+S-1) (m+1) t := by
  have hd : ((N+S-1 : ℕ) : ℂ) = (N : ℂ)+(S : ℂ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N+S)]
    push_cast; ring
  have h := integerLaguerreEntry_contiguous N (N+S-1) m hN t
  rw [hd] at h
  convert h using 1
  ring

/-- Finite Taylor jet in one higher time, retaining the literal exponential-generating
coefficients from (45). This definition asserts no identity with an infinite series. -/
def integerLaguerreHigherJetPolynomial (N d q L m : ℕ) (t : ℂ) : Polynomial ℂ := by
  classical
  exact Polynomial.ofFn (L+1) (fun j =>
    integerLaguerreEntry N d (m+q*j.val) t / ((N : ℂ)^j.val*(j.val.factorial : ℂ)))

theorem coeff_integerLaguerreHigherJetPolynomial (N d q L m j : ℕ) (t : ℂ) (hj : j ≤ L) :
    (integerLaguerreHigherJetPolynomial N d q L m t).coeff j =
      integerLaguerreEntry N d (m+q*j) t / ((N : ℂ)^j*(j.factorial : ℂ)) := by
  classical
  exact Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega)

@[simp] theorem eval_zero_integerLaguerreHigherJetPolynomial (N d q L m : ℕ) (t : ℂ) :
    (integerLaguerreHigherJetPolynomial N d q L m t).eval 0 = integerLaguerreEntry N d m t := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_integerLaguerreHigherJetPolynomial N d q L m 0 t (by omega)]
  simp

/-- The exact first higher-time coefficient, valid also for the empty rank. -/
theorem eval_zero_derivative_integerLaguerreHigherJetPolynomial
    (N d q L m : ℕ) (t : ℂ) (hL : 1 ≤ L) :
    (integerLaguerreHigherJetPolynomial N d q L m t).derivative.eval 0 =
      (N : ℂ)⁻¹*integerLaguerreEntry N d (m+q) t := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp only [zero_add]
  rw [coeff_integerLaguerreHigherJetPolynomial N d q L m 1 t hL]
  simp [div_eq_mul_inv, mul_comm]

private theorem iteratedDeriv_polynomial_eval_ofReal (P : Polynomial ℂ) (j : ℕ) :
    iteratedDeriv j (fun u : ℝ => P.eval (u : ℂ)) =
      fun u : ℝ => (Polynomial.derivative^[j] P).eval (u : ℂ) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    rw [Function.iterate_succ_apply']
    exact ((Polynomial.derivative^[j] P).hasDerivAt (u : ℂ)).comp_ofReal.deriv

/-- Every retained Taylor coefficient is the corresponding real-time derivative at zero.
No infinite-series assertion is needed, and the formula also includes `N=0`. -/
theorem iteratedDeriv_integerLaguerreHigherJetPolynomial
    (N d q L m j : ℕ) (t : ℂ) (hj : j ≤ L) :
    iteratedDeriv j (fun u : ℝ =>
        (integerLaguerreHigherJetPolynomial N d q L m t).eval (u : ℂ)) 0 =
      ((N : ℂ)^j)⁻¹*integerLaguerreEntry N d (m+q*j) t := by
  rw [iteratedDeriv_polynomial_eval_ofReal]
  simp only [Complex.ofReal_zero]
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  rw [coeff_integerLaguerreHigherJetPolynomial N d q L m j t hj]
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [div_eq_mul_inv, mul_inv_rev]
  calc
    (j.factorial : ℂ) * (integerLaguerreEntry N d (m+q*j) t *
        ((j.factorial : ℂ)⁻¹*((N : ℂ)^j)⁻¹)) =
      ((j.factorial : ℂ)*(j.factorial : ℂ)⁻¹) *
        (((N : ℂ)^j)⁻¹*integerLaguerreEntry N d (m+q*j) t) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hf, one_mul]

/-- The concrete higher-time part of Lemma 4.9 at the origin of a finite Taylor jet. -/
theorem hasDerivAt_integerLaguerreHankelHigherJet (N d q L : ℕ) (hL : 1 ≤ L)
    (lam : HankelPartition) (t : ℂ) :
    HasDerivAt (fun u : ℝ => shiftedHankelDet (fun m =>
        (integerLaguerreHigherJetPolynomial N d q L m t).eval (u : ℂ)) N lam)
      ((N : ℂ)⁻¹*shiftedHankelTrace (fun m => integerLaguerreEntry N d m t) N lam q) 0 := by
  have h := hasDerivAt_shiftedHankelDet_of_shift_jets
    (fun (u : ℝ) (m : ℕ) => (integerLaguerreHigherJetPolynomial N d q L m t).eval (u : ℂ))
    N lam q 0 (fun γ => by
      have hp := ((integerLaguerreHigherJetPolynomial N d q L γ t).hasDerivAt (0 : ℂ)).comp_ofReal
      simpa only [eval_zero_derivative_integerLaguerreHigherJetPolynomial N d q L γ t hL,
        Complex.ofReal_zero, eval_zero_integerLaguerreHigherJetPolynomial] using hp)
  simpa only [Complex.ofReal_zero, eval_zero_integerLaguerreHigherJetPolynomial] using h

/-- The first-time identity of Lemma 4.9 for the concrete integer Laguerre entries.
The empty-rank and oversized-partition conventions are inherited literally. -/
theorem integerLaguerreHankelTrace_one_eq_deriv (N d : ℕ) (lam : HankelPartition) (t : ℝ) :
    shiftedHankelTrace (fun m => integerLaguerreEntry N d m (t : ℂ)) N lam 1 =
      -(N : ℂ)/2 * deriv (fun u : ℝ =>
        shiftedHankelDet (fun m => integerLaguerreEntry N d m (u : ℂ)) N lam) t +
      (N : ℂ)/2 * shiftedHankelDet
        (fun m => integerLaguerreEntry N d m (t : ℂ)) N lam := by
  apply shiftedHankelTrace_one_eq_deriv
    (fun (u : ℝ) (m : ℕ) => integerLaguerreEntry N d m (u : ℂ)) N lam t
  intro γ
  have h := (hasDerivAt_integerLaguerreEntry N d γ (t : ℂ)).comp_ofReal
  convert h using 1
  simp only [div_eq_mul_inv]
  ring

/-- The literal Lemma 4.8 recurrence at zero higher times, for the concrete entries. -/
theorem integerLaguerreHankelTrace_contiguous (N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (r : ℕ) (t : ℂ) (ht : t ≠ 0) :
    let ψ := fun m => integerLaguerreEntry N d m t
    shiftedHankelTrace ψ N lam (r+2) =
      ((N : ℂ)*(d : ℂ)/(2*t))*shiftedHankelTrace ψ N lam r -
      ((N : ℂ)/(2*t))*weightedShiftedHankelTrace ψ N lam r +
      ((N : ℂ)*(-2*(d : ℂ)-1)/(2*t))*shiftedHankelTrace ψ N lam (r+1) +
      ((N : ℂ)/(2*t))*weightedShiftedHankelTrace ψ N lam (r+1) +
      shiftedHankelTrace ψ N lam (r+1) := by
  let ψ := fun m => integerLaguerreEntry N d m t
  let τ : ℕ → ℂ := fun q => if q = 1 then t else 0
  have hτ : τ 1 + τ 2 ≠ 0 := by simpa [τ] using ht
  have hrec (γ : ℕ) : ψ (γ+2) =
      ((N : ℂ)*((N : ℂ)+((d : ℂ)+1-(N : ℂ))-1-(γ : ℂ))/(2*(τ 1+τ 2)))*ψ γ +
      (((N : ℂ)*(2-2*(N : ℂ)-2*((d : ℂ)+1-(N : ℂ))+(γ : ℂ))/(2*(τ 1+τ 2)))+
        τ 1/(τ 1+τ 2))*ψ (γ+1) +
      (1/(2*(τ 1+τ 2)))*∑ q ∈ Finset.Icc 3 2, hankelTimeDifference τ q*ψ (γ+q) +
      ((2 : ℂ)*τ 2/(2*(τ 1+τ 2)))*ψ (γ+2+1) := by
    have h := integerLaguerreEntry_contiguous N d γ hN t
    simp only [τ, ↓reduceIte, Nat.reduceEqDiff,
      Finset.Icc_eq_empty_of_lt (by omega : 2 < 3), Finset.sum_empty,
      mul_zero, zero_div, zero_mul, add_zero, div_self ht]
    dsimp only [ψ]
    field_simp [ht]
    linear_combination h
  have h := shiftedHankelTrace_scalar_recurrence ψ N 2 lam ((d : ℂ)+1-(N : ℂ)) τ r hτ hrec
  simp only [τ, ↓reduceIte, Nat.reduceEqDiff,
    Finset.Icc_eq_empty_of_lt (by omega : 2 < 3), Finset.sum_empty,
    mul_zero, zero_div, zero_mul, add_zero, div_self ht] at h
  dsimp only
  convert h using 1
  congr 2 <;> ring

end ExchangeableArrays
