import ExchangeableArrays.HankelHookInductionOrder
import ExchangeableArrays.HankelPolynomialInductionCoefficients
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Differential expansions for the shifted-hook induction

The polynomial numerator of a differentiated jet is obtained by applying the
Euler derivative to its coefficients and shifting one copy of the family.
The bounds of Lemma 4.17 survive this operation, and the bookkeeping from
(54)–(61) then turns each summand into an expansion at the target index.
-/

open Finset Filter Polynomial
open scoped BigOperators Topology

namespace ExchangeableArrays.HankelPolynomialInduction

noncomputable section

private theorem coeff_euler_sub (P : Coefficients) (m a b c : ℕ) :
    coeff (X * P.derivative - m • P) a b c =
      ((a : ℂ) - (m : ℂ)) * coeff P a b c := by
  have hX : (X * P.derivative).coeff a = a • P.coeff a := by
    cases a with
    | zero => simp
    | succ a =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, nsmul_eq_mul]
      simp [Nat.cast_succ, mul_comm]
  simp only [coeff, Polynomial.coeff_sub, hX, Polynomial.coeff_smul]
  simp only [nsmul_eq_mul, sub_mul]

private theorem Bounds.euler_sub {T D L : ℕ} {P : Coefficients} (hP : Bounds T D L P) (m : ℕ) :
    Bounds T D L (X * P.derivative - m • P) := by
  intro a b c hn
  rw [coeff_euler_sub] at hn
  exact hP a b c (right_ne_zero_of_mul hn)

private theorem timePower_dvd_euler_sub {k : ℕ} {P : Coefficients}
    (h : (X : Coefficients)^k ∣ P) (m : ℕ) :
    (X : Coefficients)^k ∣ X * P.derivative - m • P := by
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro a ha
  rw [Polynomial.coeff_sub, Polynomial.coeff_smul, h a ha, smul_zero, sub_zero]
  cases a with
  | zero => simp
  | succ a => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, h (a+1) ha, zero_mul]

private theorem time_monomial : monomial 1 0 0 1 = (X : Coefficients) := by
  simp [HankelPolynomialInduction.monomial, Polynomial.X, Polynomial.monomial_zero_left]

private theorem evaluation_X (N S : ℕ) (t : ℝ) :
    evaluation N S t X = (t : ℂ) := by
  rw [← time_monomial, evaluation_monomial]
  simp

private theorem hasDerivAt_complex_ofReal (t : ℝ) :
    HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

/-- Evaluation in the first time commutes with differentiation. -/
theorem hasDerivAt_evaluation (N S : ℕ) (P : Coefficients) (t : ℝ) :
    HasDerivAt (fun u => evaluation N S u P) (evaluation N S t P.derivative) t := by
  let e := Polynomial.eval₂RingHom (Polynomial.evalRingHom (N : ℂ)) (S : ℂ)
  have h := ((P.map e).hasDerivAt (t : ℂ)).comp_ofReal
  change HasDerivAt (fun u : ℝ => Polynomial.eval₂ e (u : ℂ) P)
    (Polynomial.eval₂ e (t : ℂ) P.derivative) t
  simpa only [Polynomial.derivative_map, Polynomial.eval_map] using h

private theorem HasExpansion.single_polynomial {A : ℕ → ℕ → Prop}
    {G : ℕ → ℕ → ℕ → ℝ → ℂ} {W D M j : ℕ} {P : Coefficients}
    (hj : j ≤ M) (hP : Bounds (W-1) D (M-1) P) (htime : (X : Coefficients)^(j-1) ∣ P) :
    HasFactoredExpansion A G W D M (fun N S t => evaluation N S t P * G N S j t) := by
  let i : Fin (M+1) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
  refine ⟨fun k => if k = i then P else 0, ?_, ?_⟩
  · intro k
    change Bounds _ _ _ (if k = i then P else 0) ∧
      (X : Coefficients)^(k.val-1) ∣ (if k = i then P else 0)
    split_ifs with hk
    · subst k
      exact ⟨hP, htime⟩
    · exact ⟨Bounds.zero _ _ _, dvd_zero _⟩
  · intro N S _ _ t _
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro k _ hk
      simp [hk]
    · simp

/-- One monomial times a single base derivative is a differential expansion. -/
theorem HasExpansion.single_jet {A : ℕ → ℕ → Prop} {G : ℕ → ℕ → ℕ → ℝ → ℂ}
    {W D M j x y z : ℕ} (c : ℂ) (hj : j ≤ M) (hT : x ≤ W-1) (hS : y ≤ D)
    (hN : z ≤ D) (hL : z = D → x ≤ M-1) (hMin : j-1 ≤ x) :
    HasFactoredExpansion A G W D M
      (fun N S t => (c * (N : ℂ)^z * (S : ℂ)^y * (t : ℂ)^x) * G N S j t) := by
  have htime : (X : Coefficients)^(j-1) ∣ monomial x y z c := by
    rw [Polynomial.X_pow_dvd_iff]
    intro a ha
    simp [monomial, Polynomial.coeff_monomial, ne_of_gt (lt_of_lt_of_le ha hMin)]
  simpa only [evaluation_monomial] using
    (HasExpansion.single_polynomial hj (Bounds.monomial (z := c) hT hS hN hL) htime :
      HasFactoredExpansion A G W D M
        (fun N S t => evaluation N S t (monomial x y z c) * G N S j t))

/-- The zeroth coefficient of the unshifted determinant is the base function. -/
theorem HasExpansion.baseJet (A : ℕ → ℕ → Prop) (G : ℕ → ℕ → ℕ → ℝ → ℂ) :
    HasFactoredExpansion A G 0 0 0 (fun N S t => G N S 0 t) := by
  simpa using (HasExpansion.single_jet (A := A) (G := G)
    (W := 0) (D := 0) (M := 0) (j := 0) (x := 0) (y := 0) (z := 0)
    1 (by decide) (by decide) (by decide) (by decide) (by simp) (by decide))

private theorem mul_natCast_pow_pred (t : ℂ) (m : ℕ) :
    t * ((m : ℂ) * t^(m-1)) = (m : ℂ) * t^m := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one, pow_succ']; ring

/-- Differentiate an expansion whose first-time denominator is (t^{W-1}).
The new numerator has denominator (t^W) and one more base derivative. -/
theorem HasExpansion.cleared_deriv
    {A : ℕ → ℕ → Prop} {G : ℕ → ℕ → ℕ → ℝ → ℂ} {W D M : ℕ}
    {F : ℕ → ℕ → ℝ → ℂ} (hW : 0 < W) (hM : 0 < M)
    (hA : ∀ S, A (W+1) S → A W S)
    (hG : ∀ N S, 0 < N → A (W+1) S → ∀ t : ℝ, 0 < t → ∀ j ≤ M,
      HasDerivAt (G N S j) (G N S (j+1) t) t)
    (hF : HasFactoredExpansion A G W D M (fun N S t => (t : ℂ)^(W-1) * F N S t)) :
    HasFactoredExpansion A G (W+1) D (M+1) (fun N S t => (t : ℂ)^W * deriv (F N S) t) := by
  obtain ⟨P, hP, hF⟩ := hF
  let m := W-1
  let Q0 (i : Fin (M+1+1)) :=
    if hi : i ≠ Fin.last (M+1) then
      X * (P (i.castPred hi)).derivative - m • P (i.castPred hi)
    else 0
  let Q1 (i : Fin (M+1+1)) :=
    if hi : i ≠ 0 then X * P (i.pred hi) else 0
  have hQ0 (j : Fin (M+1)) :
      Q0 j.castSucc = X * (P j).derivative - m • P j := by
    simp [Q0, (Fin.lt_last_iff_ne_last.mp (Fin.castSucc_lt_last j))]
  have hQ1 (j : Fin (M+1)) : Q1 j.succ = X * P j := by simp [Q1]
  have hQ0last : Q0 (Fin.last (M+1)) = 0 := by simp [Q0]
  have hQ1zero : Q1 0 = 0 := by simp [Q1]
  refine ⟨fun j => Q0 j + Q1 j, ?_, ?_⟩
  · intro j
    have h₀ : Bounds (W+1-1) D (M+1-1) (Q0 j) ∧ (X : Coefficients)^(j.val-1) ∣ Q0 j := by
      unfold Q0
      split_ifs with hj
      · refine ⟨?_, timePower_dvd_euler_sub (hP _).2 m⟩
        intro a b c hn
        obtain ⟨ht, hs, hr, hl⟩ := ((hP _).1.euler_sub m) a b c hn
        exact ⟨by omega, hs, hr, fun hc => by have := hl hc; omega⟩
      · exact ⟨Bounds.zero _ _ _, dvd_zero _⟩
    have h₁ : Bounds (W+1-1) D (M+1-1) (Q1 j) ∧ (X : Coefficients)^(j.val-1) ∣ Q1 j := by
      unfold Q1
      split_ifs with hj
      · refine ⟨?_, ?_⟩
        · rw [← time_monomial]
          exact (hP _).1.monomial_mul (v := (1 : ℂ)) (by omega) (by omega) (by omega)
            (fun _ => by omega)
        · have hj' : j.val-1 ≤ ((j.pred hj).val-1)+1 := by simp [Fin.val_pred]; omega
          apply (pow_dvd_pow (X : Coefficients) hj').trans
          rw [pow_succ']
          obtain ⟨R, hR⟩ := (hP (j.pred hj)).2
          use R
          rw [hR, mul_assoc]
      · exact ⟨Bounds.zero _ _ _, dvd_zero _⟩
    exact ⟨h₀.1.add h₁.1, dvd_add h₀.2 h₁.2⟩
  · intro N S hN hS t ht
    let B (u : ℝ) := ∑ j, evaluation N S u (P j) * G N S j.val u
    let B' := ∑ j, (evaluation N S t (P j).derivative * G N S j.val t +
      evaluation N S t (P j) * G N S (j.val+1) t)
    have hB : HasDerivAt B B' t := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_evaluation N S (P j) t).fun_mul
        (hG N S hN hS t ht j.val (Nat.le_of_lt_succ j.isLt))
    have hPow : HasDerivAt (fun u : ℝ => (u : ℂ)^m) ((m : ℂ)*(t : ℂ)^(m-1)) t := by
      simpa only [mul_one] using! (hasDerivAt_complex_ofReal t).fun_pow m
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    have hEq : (fun u : ℝ => (u : ℂ)^m * F N S u) =ᶠ[𝓝 t] B := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hF N S hN (hA S hS) u hu
    have hQuot : (F N S) =ᶠ[𝓝 t] (fun u => B u / (u : ℂ)^m) := by
      filter_upwards [Ioi_mem_nhds ht, hEq] with u hu he
      exact (eq_div_iff (pow_ne_zero m (Complex.ofReal_ne_zero.mpr (ne_of_gt hu)))).mpr
        (by simpa [mul_comm] using he)
    have hDF := (hB.fun_div hPow (pow_ne_zero m htC)).congr_of_eventuallyEq hQuot
    have hEqD := (hPow.fun_mul hDF.differentiableAt.hasDerivAt).unique
      (hB.congr_of_eventuallyEq hEq)
    have hV : (t : ℂ)^W * deriv (F N S) t = (t : ℂ) * B' - (m : ℂ) * B t := by
      rw [← hEqD, ← hEq.eq_of_nhds, show W = m+1 by dsimp [m]; omega]
      rw [mul_add, ← mul_assoc (t : ℂ) ((m : ℂ)*(t : ℂ)^(m-1)), mul_natCast_pow_pred, pow_succ']
      ring
    change (t : ℂ)^W * deriv (F N S) t = ∑ j, evaluation N S t (Q0 j + Q1 j) * G N S j.val t
    rw [hV]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc (fun i => evaluation N S t (Q0 i) * G N S i.val t),
      Fin.sum_univ_succ (fun i => evaluation N S t (Q1 i) * G N S i.val t)]
    simp only [hQ0, hQ1, hQ0last, hQ1zero, map_zero, zero_mul, add_zero, zero_add,
      Fin.val_castSucc, Fin.val_succ]
    unfold B B'
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sub (evaluation N S t), map_nsmul (evaluation N S t), map_mul (evaluation N S t),
      map_mul (evaluation N S t), evaluation_X, nsmul_eq_mul]
    ring

/-- Repeated differentiation, at first-time weight (W+q). -/
theorem HasExpansion.cleared_iteratedDeriv
    {A : ℕ → ℕ → Prop} {G : ℕ → ℕ → ℕ → ℝ → ℂ} {W D M : ℕ}
    {F : ℕ → ℕ → ℝ → ℂ} (hW : 0 < W) (hM : 0 < M)
    (hA : ∀ {w w'}, w ≤ w' → ∀ S, A w' S → A w S)
    (q : ℕ)
    (hG : ∀ N S, 0 < N → A W S → ∀ t : ℝ, 0 < t → ∀ j < M+q,
      HasDerivAt (G N S j) (G N S (j+1) t) t)
    (hF : HasFactoredExpansion A G W D M (fun N S t => (t : ℂ)^(W-1) * F N S t)) :
    HasFactoredExpansion A G (W+q) D (M+q)
      (fun N S t => (t : ℂ)^(W+q-1) * iteratedDeriv q (F N S) t) := by
  induction q with
  | zero => simpa using hF
  | succ q ih =>
    have h₁ := ih (fun N S hN hS t ht j hj => hG N S hN hS t ht j (by omega))
    have hG' N S (hN : 0 < N) (hS : A (W+q+1) S) t (ht : 0 < t) j (hj : j ≤ M+q) :
        HasDerivAt (G N S j) (G N S (j+1) t) t :=
      hG N S hN (hA (by omega) S hS) t ht j (by omega)
    have hh := h₁.cleared_deriv (by omega : 0 < W+q) (by omega : 0 < M+q)
      (fun S => hA (Nat.le_succ (W+q)) S) hG'
    simpa only [Nat.add_succ, Nat.succ_sub_one, iteratedDeriv_succ] using hh

end

end ExchangeableArrays.HankelPolynomialInduction

namespace ExchangeableArrays.HankelHookInduction

open HankelPolynomialInduction

noncomputable section

private theorem clearMonomial_eq {t c f : ℂ} {a p pole source target : ℕ}
    (ht : t ≠ 0) (h : p + source + pole = target) :
    t^target * ((c * t^a * f) / t^pole) =
      c * t^(p+a) * (t^source * f) := by
  rw [← mul_div_assoc]
  apply (div_eq_iff (pow_ne_zero _ ht)).mpr
  rw [← h]
  simp only [pow_add]
  ring

/-- A positive-weight child contributes its differentiated jet with the exact
weight, derivative, and top-rank bounds of the target. -/
theorem TermBudget.expansion {d : ℕ} {child target : Index d} {pole v a n s : ℕ}
    {A : ℕ → ℕ → Prop} {G : ℕ → ℕ → ℕ → ℝ → ℂ}
    {F : ℕ → ℕ → ℝ → ℂ}
    (h : TermBudget child target pole v a n s) (hc : 0 < child.weight) (c : ℂ)
    (hA : ∀ {w w'}, w ≤ w' → ∀ S, A w' S → A w S)
    (hG : ∀ N S, 0 < N → A child.weight S → ∀ t : ℝ, 0 < t →
      ∀ j < child.rank+v, HasDerivAt (G N S j) (G N S (j+1) t) t)
    (hF : HasFactoredExpansion A G child.weight child.coefficientDegree child.rank
      (fun N S t => (t : ℂ)^(child.weight-1) * F N S t)) :
    HasFactoredExpansion A G target.weight target.coefficientDegree target.rank
      (fun N S t => (t : ℂ)^(target.weight-1) *
        ((c * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a * iteratedDeriv v (F N S) t) / (t : ℂ)^pole)) := by
  let p := target.weight - (child.weight + pole + v)
  obtain ⟨hp, hT, hL⟩ := h.clear hc
  change p + (child.weight - 1) + pole + v = target.weight-1 at hp
  change p + a + (child.weight - 1) + v ≤ target.weight-1 at hT
  change child.coefficientDegree + n = target.coefficientDegree →
    p+a+(child.rank-1)+v ≤ target.rank-1 at hL
  have hW := h.weight
  have hR := child.rank_pos_of_weight_pos hc
  have hF' := hF.cleared_iteratedDeriv hc hR hA v hG
  have hN := h.rank
  have hS := h.parameter
  have hP := hF'.monomial_mul (W := target.weight) (D := target.coefficientDegree)
    (M := target.rank) (x := p+a) (y := s) (z := n) (v := c)
    (fun S => hA (by omega) S) h.jet (by omega) (by omega) (by omega)
    (fun he => by have := hL (by omega); omega)
  refine hP.congr ?_
  intro N S _ _ t ht
  exact clearMonomial_eq
    (c := c * (N : ℂ)^n * (S : ℂ)^s)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) (by omega)

/-- The unmarked, unshifted child is a base jet. Its derivatives come directly
from the base derivative family. -/
theorem TermBudget.expansion_empty {d : ℕ} {target : Index d} {pole v a n s : ℕ}
    {A : ℕ → ℕ → Prop} {G : ℕ → ℕ → ℕ → ℝ → ℂ}
    (h : TermBudget ⟨0, 0⟩ target pole v a n s)
    (hpole : pole ≤ target.weight-1) (hW : 0 < target.weight) (c : ℂ) :
    HasFactoredExpansion A G target.weight target.coefficientDegree target.rank
      (fun N S t => (t : ℂ)^(target.weight-1) *
        ((c * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a * G N S v t) / (t : ℂ)^pole)) := by
  let p := target.weight - 1 - pole
  obtain ⟨hp, hT, hL⟩ := h.clear_empty hpole hW
  change p + pole = target.weight-1 at hp
  change p + a ≤ target.weight-1 at hT
  change n = target.coefficientDegree → p+a ≤ target.rank-1 at hL
  have hj : v ≤ target.rank := by simpa [Index.rank] using h.jet
  have hn : n ≤ target.coefficientDegree := by simpa using h.rank
  have hs : s ≤ target.coefficientDegree := by simpa using h.parameter
  have hMin : v-1 ≤ p+a := by
    have hz : (Index.mk 0 (0 : Times d)).weight = 0 := (Index.weight_eq_zero _).mpr ⟨rfl, rfl⟩
    have hv : pole+v ≤ target.weight := by simpa only [hz, zero_add] using h.weight
    omega
  refine (HasExpansion.single_jet (A := A) (G := G) (x := p+a) c hj hT hs hn hL hMin).congr ?_
  intro N S _ _ t ht
  simpa only [pow_zero, one_mul] using
    (clearMonomial_eq (c := c * (N : ℂ)^n * (S : ℂ)^s) (f := G N S v t) (a := a)
      (p := p) (pole := pole) (source := 0) (target := target.weight-1)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) (by omega))

/-- Use the same term constructor at every child index when the base family is
given by iterated derivatives of the unmarked determinant. -/
theorem TermBudget.expansion_with_base {d : ℕ} {child target : Index d}
    {pole v a n s : ℕ} {A : ℕ → ℕ → Prop}
    {F G : ℕ → ℕ → ℝ → ℂ}
    (h : TermBudget child target pole v a n s) (hW : 0 < target.weight) (c : ℂ)
    (hA : ∀ {w w'}, w ≤ w' → ∀ S, A w' S → A w S)
    (hG : ∀ N S, 0 < N → A child.weight S → ∀ t : ℝ, 0 < t →
      ∀ j < child.rank+v, HasDerivAt (iteratedDeriv j (G N S))
        (iteratedDeriv (j+1) (G N S) t) t)
    (hF : HasFactoredExpansion A (fun N S j => iteratedDeriv j (G N S))
      child.weight child.coefficientDegree child.rank
      (fun N S t => (t : ℂ)^(child.weight-1) * F N S t))
    (hbase : child.weight = 0 → F = G)
    (hpole : child.weight = 0 → pole ≤ target.weight-1) :
    HasFactoredExpansion A (fun N S j => iteratedDeriv j (G N S))
      target.weight target.coefficientDegree target.rank
      (fun N S t => (t : ℂ)^(target.weight-1) *
        ((c * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a * iteratedDeriv v (F N S) t) / (t : ℂ)^pole)) := by
  by_cases hc : 0 < child.weight
  · exact h.expansion hc c hA hG hF
  have hz : child.weight = 0 := by omega
  obtain ⟨l, α⟩ := child
  obtain ⟨rfl, rfl⟩ := (Index.weight_eq_zero _).mp hz
  rw [hbase hz]
  exact h.expansion_empty (hpole hz) hW c

end

end ExchangeableArrays.HankelHookInduction
