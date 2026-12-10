module

public import ExchangeableArrays.HankelTraceUnrolling
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-! The multiplicity expansion of the trace translations in Lemma 4.14. -/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped BigOperators

namespace ExchangeableArrays

private def evaluateShiftMonomials {R : Type*} [CommSemiring R] (f : ℕ → R) (r : ℕ) :
    R[X] →ₗ[R] R :=
  Polynomial.lsum (fun e => f (r+e) • LinearMap.id)

private theorem evaluateShiftMonomials_monomial {R : Type*} [CommSemiring R]
    (f : ℕ → R) (r e : ℕ) (c : R) :
    evaluateShiftMonomials f r (monomial e c) = c * f (r+e) := by
  simp [evaluateShiftMonomials, Polynomial.sum_monomial_index, smul_eq_mul, mul_comm]

private theorem shift_prod_monomial {J R : Type*} [CommSemiring R]
    (s : Finset J) (δ : J → ℕ) (c : J → R) :
    (∏ j ∈ s, monomial (δ j) (c j)) = monomial (∑ j ∈ s, δ j) (∏ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj, ih,
      monomial_mul_monomial]

/-- Regroup a finite translation word sum by multiplicities. The finset of
multiplicities is the full finite antidiagonal, including for an empty alphabet. -/
theorem hankelShiftWordSum_eq_multinomial {J R : Type*} [Fintype J] [DecidableEq J]
    [CommSemiring R] (δ : J → ℕ) (c : J → R) (f : ℕ → R) (i r : ℕ) :
    hankelShiftWordSum δ c f i r =
      ∑ a ∈ (Finset.univ : Finset J).piAntidiag i,
        (Nat.multinomial Finset.univ a : R) * (∏ j, c j ^ a j) *
          f (r + ∑ j, δ j * a j) := by
  classical
  let Z (j : J) := monomial (δ j) (c j)
  let E := evaluateShiftMonomials f r
  have hP := Fintype.prod_sum (fun (_ : Fin i) j => Z j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hP
  have hWord : E ((∑ j : J, Z j)^i) = hankelShiftWordSum δ c f i r := by
    rw [hP, map_sum, hankelShiftWordSum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Z, E, shift_prod_monomial, evaluateShiftMonomials_monomial]
  rw [← hWord, Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Z, monomial_pow, shift_prod_monomial]
  rw [← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial,
    evaluateShiftMonomials_monomial]

/-- Expanding each adjacent difference into its upper and lower choices is
equivalent to giving every translation letter a Boolean sign. -/
theorem hankelShiftWordSum_sub_split {J R : Type*} [Fintype J] [CommRing R]
    (δ : J → ℕ) (a b : J → R) (f : ℕ → R) (i r : ℕ) :
    hankelShiftWordSum δ (fun j => a j - b j) f i r =
      hankelShiftWordSum (fun p : J × Bool => δ p.1)
        (fun p => if p.2 then -b p.1 else a p.1) f i r := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    rw [hankelShiftWordSum_succ, hankelShiftWordSum_succ, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Fintype.sum_bool]
    simp [sub_eq_add_neg, add_mul, add_comm]

/-- Each adjacent translation has one positive-time and one negative-time term. -/
abbrev HankelAdjacentLetter (k : ℕ) := {q : ℕ // q ∈ Finset.Icc 3 k} × Bool

/-- The time used by a letter after its adjacent-time difference is expanded. -/
def hankelAdjacentLetterTime (k : ℕ) (x : HankelAdjacentLetter k) : ℕ :=
  if x.2 then x.1.val else x.1.val-1

/-- The number of negative choices in a vector of expanded multiplicities. -/
def hankelAdjacentNegativeCount (k : ℕ) (a : HankelAdjacentLetter k → ℕ) : ℕ :=
  ∑ q : {q : ℕ // q ∈ Finset.Icc 3 k}, a (q, true)

/-- The signed factorial quotient (59), indexed by positive and negative
occurrences. Their totals at an interior time give the paper's two counts. -/
def hankelAdjacentSignedFactor (k i : ℕ) (a : HankelAdjacentLetter k → ℕ) : ℂ :=
  (i.factorial : ℂ) * (-1 : ℂ)^hankelAdjacentNegativeCount k a /
    (∏ p : HankelAdjacentLetter k, ((a p).factorial : ℂ))

private theorem hankelAdjacent_multinomial_sign (k i : ℕ) (τ : ℕ → ℂ)
    (a : HankelAdjacentLetter k → ℕ) (ha : a ∈ (Finset.univ : Finset (HankelAdjacentLetter k)).piAntidiag i) :
    (Nat.multinomial Finset.univ a : ℂ) *
      (∏ p : HankelAdjacentLetter k,
        (if p.2 then -(p.1.val : ℂ)*τ p.1.val else ((p.1.val-1 : ℕ) : ℂ)*τ (p.1.val-1)) ^ a p) =
      hankelAdjacentSignedFactor k i a *
        ∏ p : HankelAdjacentLetter k,
          ((hankelAdjacentLetterTime k p : ℂ)*τ (hankelAdjacentLetterTime k p)) ^ a p := by
  have hf : (∏ p : HankelAdjacentLetter k, ((a p).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by exact_mod_cast Nat.factorial_ne_zero (a p)
  have hfac : (Nat.multinomial (Finset.univ : Finset (HankelAdjacentLetter k)) a : ℂ) =
      (i.factorial : ℂ) / ∏ p : HankelAdjacentLetter k, ((a p).factorial : ℂ) := by
    apply (eq_div_iff hf).mpr
    rw [mul_comm]
    have h := Nat.multinomial_spec (Finset.univ : Finset (HankelAdjacentLetter k)) a
    rw [(Finset.mem_piAntidiag.mp ha).1] at h
    exact_mod_cast h
  have hC (p : HankelAdjacentLetter k) :
      (if p.2 then -(p.1.val : ℂ)*τ p.1.val else ((p.1.val-1 : ℕ) : ℂ)*τ (p.1.val-1)) =
        (-1 : ℂ)^(if p.2 then 1 else 0 : ℕ) *
          ((hankelAdjacentLetterTime k p : ℂ)*τ (hankelAdjacentLetterTime k p)) := by
    obtain ⟨q,b⟩ := p
    cases b <;> simp [hankelAdjacentLetterTime]
  have hS : (∑ p : HankelAdjacentLetter k, (if p.2 then 1 else 0 : ℕ) * a p) =
      hankelAdjacentNegativeCount k a := by
    rw [Fintype.sum_prod_type]
    simp [hankelAdjacentNegativeCount]
  simp_rw [hC, mul_pow, ← pow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hS, hfac, hankelAdjacentSignedFactor]
  ring

/-- The adjacent-time part of the word expansion, with the signs and all
factorials of (59) made explicit. No positivity hypothesis on the length is
needed, so the empty-alphabet and empty-word conventions agree. -/
theorem hankelAdjacentWordSum_eq_signedMultinomial (k : ℕ) (τ : ℕ → ℂ)
    (f : ℕ → ℂ) (i r : ℕ) :
    hankelShiftWordSum (fun q : {q : ℕ // q ∈ Finset.Icc 3 k} => q.val-2)
      (fun q => hankelTimeDifference τ q.val) f i r =
      ∑ a ∈ (Finset.univ : Finset (HankelAdjacentLetter k)).piAntidiag i,
        hankelAdjacentSignedFactor k i a *
          (∏ p : HankelAdjacentLetter k,
            ((hankelAdjacentLetterTime k p : ℂ)*τ (hankelAdjacentLetterTime k p)) ^ a p) *
          f (r + ∑ p : HankelAdjacentLetter k, (p.1.val-2)*a p) := by
  unfold hankelTimeDifference
  rw [hankelShiftWordSum_sub_split, hankelShiftWordSum_eq_multinomial]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  simpa only [neg_mul] using hankelAdjacent_multinomial_sign k i τ a ha

/-- Positive occurrences of time n come from the letter at n+1. -/
def hankelAdjacentPositiveAt (k : ℕ) (a : HankelAdjacentLetter k → ℕ) (n : ℕ) : ℕ :=
  if h : n+1 ∈ Finset.Icc 3 k then a (⟨n+1,h⟩, false) else 0

/-- Negative occurrences of time n come from the letter at n. -/
def hankelAdjacentNegativeAt (k : ℕ) (a : HankelAdjacentLetter k → ℕ) (n : ℕ) : ℕ :=
  if h : n ∈ Finset.Icc 3 k then a (⟨n,h⟩, true) else 0

/-- The total multiplicity of time n, denoted by h_n in (59). -/
def hankelAdjacentTimeCount (k : ℕ) (a : HankelAdjacentLetter k → ℕ) (n : ℕ) : ℕ :=
  hankelAdjacentPositiveAt k a n + hankelAdjacentNegativeAt k a n

private def adjacentPositiveFiber (k n : ℕ) : Finset (HankelAdjacentLetter k) :=
  if h : n+1 ∈ Finset.Icc 3 k then {(⟨n+1,h⟩, false)} else ∅

private def adjacentNegativeFiber (k n : ℕ) : Finset (HankelAdjacentLetter k) :=
  if h : n ∈ Finset.Icc 3 k then {(⟨n,h⟩, true)} else ∅

private theorem adjacent_time_fiber (k n : ℕ) :
    (Finset.univ : Finset (HankelAdjacentLetter k)).filter
        (fun p => hankelAdjacentLetterTime k p = n) =
      adjacentPositiveFiber k n ∪ adjacentNegativeFiber k n := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨⟨q,hq⟩,b⟩ := p
  have hq3 := (Finset.mem_Icc.mp hq).1
  cases b
  · by_cases hp : n+1 ∈ Finset.Icc 3 k
    · by_cases hn : n ∈ Finset.Icc 3 k <;>
        simp [adjacentPositiveFiber, adjacentNegativeFiber, hankelAdjacentLetterTime,
          hp, hn, Subtype.ext_iff] <;> omega
    · have he : q-1 ≠ n := fun he => hp (by simpa [show n+1=q by omega] using hq)
      by_cases hn : n ∈ Finset.Icc 3 k <;>
        simp [adjacentPositiveFiber, adjacentNegativeFiber, hankelAdjacentLetterTime, hp, hn, he]
  · by_cases hn : n ∈ Finset.Icc 3 k
    · by_cases hp : n+1 ∈ Finset.Icc 3 k <;>
        simp [adjacentPositiveFiber, adjacentNegativeFiber, hankelAdjacentLetterTime,
          hp, hn, Subtype.ext_iff]
    · have he : q ≠ n := by rintro rfl; contradiction
      by_cases hp : n+1 ∈ Finset.Icc 3 k <;>
        simp [adjacentPositiveFiber, adjacentNegativeFiber, hankelAdjacentLetterTime, hp, hn, he]

private theorem adjacent_fibers_disjoint (k n : ℕ) :
    Disjoint (adjacentPositiveFiber k n) (adjacentNegativeFiber k n) := by
  classical
  unfold adjacentPositiveFiber adjacentNegativeFiber
  split_ifs <;> simp

private theorem sum_adjacent_time_fiber (k n : ℕ) (a : HankelAdjacentLetter k → ℕ) :
    (∑ p ∈ (Finset.univ : Finset (HankelAdjacentLetter k)).filter
        (fun p => hankelAdjacentLetterTime k p = n), a p) = hankelAdjacentTimeCount k a n := by
  classical
  rw [adjacent_time_fiber, Finset.sum_union (adjacent_fibers_disjoint k n)]
  unfold adjacentPositiveFiber adjacentNegativeFiber hankelAdjacentTimeCount
    hankelAdjacentPositiveAt hankelAdjacentNegativeAt
  split_ifs <;> simp

private theorem prod_factorial_adjacent_time_fiber (k n : ℕ) (a : HankelAdjacentLetter k → ℕ) :
    (∏ p ∈ (Finset.univ : Finset (HankelAdjacentLetter k)).filter
        (fun p => hankelAdjacentLetterTime k p = n), ((a p).factorial : ℂ)) =
      ((hankelAdjacentPositiveAt k a n).factorial : ℂ) *
        ((hankelAdjacentNegativeAt k a n).factorial : ℂ) := by
  classical
  rw [adjacent_time_fiber, Finset.prod_union (adjacent_fibers_disjoint k n)]
  unfold adjacentPositiveFiber adjacentNegativeFiber hankelAdjacentPositiveAt hankelAdjacentNegativeAt
  split_ifs <;> simp

private theorem adjacent_time_mem_Icc (k : ℕ) (p : HankelAdjacentLetter k) :
    hankelAdjacentLetterTime k p ∈ Finset.Icc 2 k := by
  have hq := Finset.mem_Icc.mp p.1.property
  unfold hankelAdjacentLetterTime
  split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem sum_hankelAdjacentTimeCount (k : ℕ) (a : HankelAdjacentLetter k → ℕ) :
    (∑ n ∈ Finset.Icc 2 k, hankelAdjacentTimeCount k a n) = ∑ p, a p := by
  classical
  simp_rw [← sum_adjacent_time_fiber]
  exact Finset.sum_fiberwise_of_maps_to (fun p _ => adjacent_time_mem_Icc k p) a

/-- Group the time factors of an expanded multiplicity vector by their time indices. -/
theorem prod_hankelAdjacentTimeCount {R : Type*} [CommMonoid R] (k : ℕ)
    (x : ℕ → R) (a : HankelAdjacentLetter k → ℕ) :
    (∏ p : HankelAdjacentLetter k, x (hankelAdjacentLetterTime k p)^a p) =
      ∏ n ∈ Finset.Icc 2 k, x n ^ hankelAdjacentTimeCount k a n := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (fun p _ => adjacent_time_mem_Icc k p)]
  apply Finset.prod_congr rfl
  intro n _
  rw [← sum_adjacent_time_fiber, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]

private theorem hankelAdjacentNegativeCount_eq_sum (k : ℕ) (a : HankelAdjacentLetter k → ℕ) :
    hankelAdjacentNegativeCount k a = ∑ n ∈ Finset.Icc 3 k, hankelAdjacentNegativeAt k a n := by
  rw [Finset.sum_subtype (Finset.Icc 3 k) (fun _ => Iff.rfl) (hankelAdjacentNegativeAt k a)]
  unfold hankelAdjacentNegativeCount
  apply Finset.sum_congr rfl
  intro q _
  simp [hankelAdjacentNegativeAt, q.property]

/-- The occurrence-based factor is the literal coefficient (59). Here i is
the number of adjacent letters, namely the numerator's factorial index. -/
theorem hankelAdjacentSignedFactor_eq_timeCounts (k i : ℕ) (hk : 3 ≤ k)
    (a : HankelAdjacentLetter k → ℕ) :
    let h := hankelAdjacentTimeCount k a
    let h' := hankelAdjacentNegativeAt k a
    hankelAdjacentSignedFactor k i a =
      (i.factorial : ℂ) * (-1 : ℂ)^((∑ n ∈ Finset.Icc 3 (k-1), h' n) + h k) /
        (((h 2).factorial : ℂ) * ((h k).factorial : ℂ) *
          ∏ n ∈ Finset.Icc 3 (k-1), (((h n-h' n).factorial : ℂ) * ((h' n).factorial : ℂ))) := by
  classical
  let h := hankelAdjacentTimeCount k a
  let h' := hankelAdjacentNegativeAt k a
  have hkZero : hankelAdjacentPositiveAt k a k = 0 := by
    unfold hankelAdjacentPositiveAt
    rw [dite_eq_right (fun h => by have := (Finset.mem_Icc.mp h).2; omega)]
  have h2Zero : h' 2 = 0 := by simp [h', hankelAdjacentNegativeAt]
  have hkCount : h k = h' k := by simp [h, h', hankelAdjacentTimeCount, hkZero]
  have h2Count : h 2 = hankelAdjacentPositiveAt k a 2 := by
    simp [h, hankelAdjacentTimeCount, show hankelAdjacentNegativeAt k a 2 = 0 from h2Zero]
  have hI₃ : Finset.Icc 3 k = insert k (Finset.Icc 3 (k-1)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hI₂ : Finset.Icc 2 k = insert 2 (insert k (Finset.Icc 3 (k-1))) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hkNot : k ∉ Finset.Icc 3 (k-1) := by simp only [Finset.mem_Icc]; omega
  have h2Not : 2 ∉ insert k (Finset.Icc 3 (k-1)) := by simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hSign : hankelAdjacentNegativeCount k a = (∑ n ∈ Finset.Icc 3 (k-1), h' n) + h k := by
    rw [hankelAdjacentNegativeCount_eq_sum, hI₃, Finset.sum_insert hkNot, hkCount, add_comm]
  have hFactorial :
      (∏ p : HankelAdjacentLetter k, ((a p).factorial : ℂ)) =
        ((h 2).factorial : ℂ) * ((h k).factorial : ℂ) *
          ∏ n ∈ Finset.Icc 3 (k-1), (((h n-h' n).factorial : ℂ) * ((h' n).factorial : ℂ)) := by
    rw [← Finset.prod_fiberwise_of_maps_to (fun p _ => adjacent_time_mem_Icc k p)]
    simp_rw [prod_factorial_adjacent_time_fiber]
    rw [hI₂, Finset.prod_insert h2Not, Finset.prod_insert hkNot,
      show hankelAdjacentNegativeAt k a k = h k from hkCount.symm, ← h2Count, hkZero]
    simp only [show hankelAdjacentNegativeAt k a 2 = 0 from h2Zero, Nat.factorial_zero,
      Nat.cast_one, one_mul, mul_one, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro n _
    simp [h, h', hankelAdjacentTimeCount]
  unfold hankelAdjacentSignedFactor
  rw [hSign, hFactorial]

private theorem sum_weighted_hankelAdjacentTimeCount (k : ℕ) (w : ℕ → ℕ)
    (a : HankelAdjacentLetter k → ℕ) :
    (∑ n ∈ Finset.Icc 2 k, w n * hankelAdjacentTimeCount k a n) =
      ∑ p, w (hankelAdjacentLetterTime k p) * a p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun p _ => adjacent_time_mem_Icc k p)
    (fun p => w (hankelAdjacentLetterTime k p) * a p)]
  apply Finset.sum_congr rfl
  intro n _
  rw [← sum_adjacent_time_fiber, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]

private theorem sum_adjacent_interior_negative (k : ℕ) (a : HankelAdjacentLetter k → ℕ) :
    (∑ p : HankelAdjacentLetter k, if p.2 = true ∧ p.1.val < k then a p else 0) =
      ∑ n ∈ Finset.Icc 3 (k-1), hankelAdjacentNegativeAt k a n := by
  classical
  let F (n : ℕ) := if n < k then hankelAdjacentNegativeAt k a n else 0
  have hP :
      (∑ p : HankelAdjacentLetter k, if p.2 = true ∧ p.1.val < k then a p else 0) =
        ∑ q : {q : ℕ // q ∈ Finset.Icc 3 k}, F q.val := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    simp [F, hankelAdjacentNegativeAt, Finset.mem_Icc.mp q.property]
  have hI : (Finset.Icc 3 k).filter (· < k) = Finset.Icc 3 (k-1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hP, ← Finset.sum_subtype (Finset.Icc 3 k) (fun _ => Iff.rfl) F]
  unfold F
  rw [← Finset.sum_filter, hI]

/-- Rewrite the total translation using the time counts of (59). -/
theorem hankelAdjacentTranslation_eq_timeCounts (k : ℕ) (hk : 3 ≤ k)
    (a : HankelAdjacentLetter k → ℕ) :
    let h := hankelAdjacentTimeCount k a
    let h' := hankelAdjacentNegativeAt k a
    (∑ p : HankelAdjacentLetter k, (p.1.val-2)*a p) =
      (∑ n ∈ Finset.Icc 2 (k-1), (n-1)*h n) + (k-2)*h k -
        ∑ n ∈ Finset.Icc 3 (k-1), h' n := by
  classical
  let h := hankelAdjacentTimeCount k a
  let h' := hankelAdjacentNegativeAt k a
  let w (n : ℕ) := if n=k then k-2 else n-1
  have hw (p : HankelAdjacentLetter k) :
      p.1.val-2 + (if p.2 = true ∧ p.1.val < k then 1 else 0) =
        w (hankelAdjacentLetterTime k p) := by
    obtain ⟨q,b⟩ := p
    have hq := Finset.mem_Icc.mp q.property
    cases b
    · have hne : q.val-1 ≠ k := by omega
      simp [w, hankelAdjacentLetterTime, hne]
      omega
    · by_cases hqk : q.val < k
      · simp [w, hankelAdjacentLetterTime, hqk, hqk.ne]
        omega
      · have he : q.val = k := by omega
        simp [w, hankelAdjacentLetterTime, he]
  have hSum := Finset.sum_congr (s₁ := (Finset.univ : Finset (HankelAdjacentLetter k))) rfl
    (fun p _ => congrArg (fun v : ℕ => v*a p) (hw p))
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul] at hSum
  rw [sum_adjacent_interior_negative, ← sum_weighted_hankelAdjacentTimeCount] at hSum
  have hI : Finset.Icc 2 k = insert k (Finset.Icc 2 (k-1)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : k ∉ Finset.Icc 2 (k-1) := by simp only [Finset.mem_Icc]; omega
  rw [hI, Finset.sum_insert hn] at hSum
  have hW :
      (∑ n ∈ Finset.Icc 2 (k-1), w n * h n) =
        ∑ n ∈ Finset.Icc 2 (k-1), (n-1)*h n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnk := (Finset.mem_Icc.mp hn).2
    have hne : n ≠ k := by omega
    simp [w, hne]
  change (∑ p, (p.1.val-2)*a p) + (∑ n ∈ Finset.Icc 3 (k-1), h' n) =
    w k * h k + (∑ n ∈ Finset.Icc 2 (k-1), w n * h n) at hSum
  rw [hW, show w k = k-2 by simp [w]] at hSum
  rw [add_comm ((k-2)*h k)] at hSum
  exact Nat.eq_sub_of_add_eq hSum

/-- The adjacent multinomial sum in the printed signed-factorial form. -/
def hankelAdjacentTimeMultinomial (k : ℕ) (τ : ℕ → ℂ) (f : ℕ → ℂ) (i r : ℕ) : ℂ :=
      ∑ a ∈ (Finset.univ : Finset (HankelAdjacentLetter k)).piAntidiag i,
        let h := hankelAdjacentTimeCount k a
        let h' := hankelAdjacentNegativeAt k a
        ((i.factorial : ℂ) * (-1 : ℂ)^((∑ n ∈ Finset.Icc 3 (k-1), h' n) + h k) /
          (((h 2).factorial : ℂ) * ((h k).factorial : ℂ) *
            ∏ n ∈ Finset.Icc 3 (k-1), (((h n-h' n).factorial : ℂ) * ((h' n).factorial : ℂ)))) *
          (∏ n ∈ Finset.Icc 2 k, ((n : ℂ)*τ n)^h n) *
          f (r + ((∑ n ∈ Finset.Icc 2 (k-1), (n-1)*h n) + (k-2)*h k -
            ∑ n ∈ Finset.Icc 3 (k-1), h' n))

/-- The expanded adjacent word sum, written with the time counts of (59). -/
theorem hankelAdjacentWordSum_eq_timeMultinomial (k : ℕ) (hk : 3 ≤ k) (τ : ℕ → ℂ)
    (f : ℕ → ℂ) (i r : ℕ) :
    hankelShiftWordSum (fun q : {q : ℕ // q ∈ Finset.Icc 3 k} => q.val-2)
      (fun q => hankelTimeDifference τ q.val) f i r =
      hankelAdjacentTimeMultinomial k τ f i r := by
  rw [hankelAdjacentWordSum_eq_signedMultinomial, hankelAdjacentTimeMultinomial]
  apply Finset.sum_congr rfl
  intro a _
  rw [hankelAdjacentSignedFactor_eq_timeCounts k i hk a,
    prod_hankelAdjacentTimeCount k (fun n => (n : ℂ)*τ n) a,
    hankelAdjacentTranslation_eq_timeCounts k hk a]

/-- The full multinomial word sum, including the binomial choice of final letters. -/
def hankelTraceTimeMultinomial (k : ℕ) (τ : ℕ → ℂ) (f : ℕ → ℂ) (i r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (i+1), (i.choose j : ℂ)*((k : ℂ)*τ k)^j *
    hankelAdjacentTimeMultinomial k τ f (i-j) (r+j*(k-1))

theorem hankelTracePreMultinomialSum_eq_timeMultinomial (k : ℕ) (hk : 3 ≤ k)
    (τ : ℕ → ℂ) (f : ℕ → ℂ) (i r : ℕ) :
    hankelTracePreMultinomialSum k τ f i r = hankelTraceTimeMultinomial k τ f i r := by
  unfold hankelTracePreMultinomialSum hankelTraceTimeMultinomial
  apply Finset.sum_congr rfl
  intro j _
  rw [← hankelAdjacentWordSum_eq_timeMultinomial k hk]
  rfl

/-- Lemma 4.14 after expansion of the adjacent-time factors, with the
signed factorial weights of (59). The index before the forcing term is q−2. -/
theorem shiftedHankelHigherDeriv_unroll_multinomial (ψ : ℂ → ℕ → ℂ)
    (N k : ℕ) (hN : 0 < N) (hk : 3 ≤ k) (q : ℕ) (hq : 2 ≤ q)
    (s : ℂ) (τ : ℕ → ℂ) (hT : τ 1+τ 2 ≠ 0)
    (hrec : HankelScalarTimeRecurrence (ψ (τ q)) N k s τ)
    (hψ : ∀ γ, HasDerivAt (fun u => ψ u γ) ((N : ℂ)⁻¹*ψ (τ q) (γ+q)) (τ q))
    (m : ℕ) (hm : 0 < m) :
    let T := shiftedHankelTrace (ψ (τ q)) N emptyHankelPartition
    let D := hankelTraceForcing (ψ (τ q)) N emptyHankelPartition s (τ 1)
    let a := 2*(τ 1+τ 2)
    (N : ℂ)*deriv (fun u => shiftedHankelDet (ψ u) N emptyHankelPartition) (τ q) =
      D (q-2)/a +
      (∑ i ∈ Icc 2 m, (1/a^i)*hankelTraceTimeMultinomial k τ D (i-1) (q-2)) +
      (1/a^m)*hankelTraceTimeMultinomial k τ (fun j => T (j+2)) m (q-2) := by
  simpa only [hankelTracePreMultinomialSum_eq_timeMultinomial k hk] using
    shiftedHankelHigherDeriv_unroll_preMultinomial ψ N k hN (by omega) q hq s τ hT hrec hψ m hm

/-- The time totals and the interior negative counts retain every occurrence count. -/
theorem hankelAdjacent_counts_injective (k : ℕ) {a b : HankelAdjacentLetter k → ℕ}
    (h : hankelAdjacentTimeCount k a = hankelAdjacentTimeCount k b)
    (h' : ∀ n ∈ Finset.Icc 3 (k-1),
      hankelAdjacentNegativeAt k a n = hankelAdjacentNegativeAt k b n) :
    a = b := by
  funext p
  obtain ⟨q,sign⟩ := p
  have ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp q.property
  cases sign
  · let n := q.val-1
    have hnq : n+1 = q.val := by dsimp [n]; omega
    have hp : n+1 ∈ Finset.Icc 3 k := by rw [hnq]; exact q.property
    have hneg : hankelAdjacentNegativeAt k a n = hankelAdjacentNegativeAt k b n := by
      by_cases he : n ∈ Finset.Icc 3 (k-1)
      · exact h' n he
      · have hbad : n ∉ Finset.Icc 3 k := fun hl => he (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hl).1, by dsimp [n]; omega⟩)
        simp only [hankelAdjacentNegativeAt, dite_eq_right hbad]
    have hT := congrFun h n
    have hP (u : HankelAdjacentLetter k → ℕ) :
        hankelAdjacentPositiveAt k u n = u (q,false) := by
      unfold hankelAdjacentPositiveAt
      rw [dite_eq_left hp]
      congr 1
      exact Prod.ext (Subtype.ext hnq) rfl
    simp only [hankelAdjacentTimeCount, hP, hneg] at hT
    exact Nat.add_right_cancel hT
  · by_cases he : q.val = k
    · have hbad : q.val+1 ∉ Finset.Icc 3 k := fun hl => by
        have := (Finset.mem_Icc.mp hl).2
        omega
      have hT := congrFun h q.val
      simp only [hankelAdjacentTimeCount, hankelAdjacentPositiveAt, dite_eq_right hbad,
        zero_add, hankelAdjacentNegativeAt, dite_eq_left q.property] at hT
      exact hT
    · have hn : q.val ∈ Finset.Icc 3 (k-1) := Finset.mem_Icc.mpr ⟨hq₁, by omega⟩
      simpa only [hankelAdjacentNegativeAt, dite_eq_left q.property] using h' q.val hn

/-- Every admissible time-count vector and every choice of interior negative
counts occur exactly once. Thus the occurrence antidiagonal is a one-to-one
indexing of the two nested multiplicity sums in (59). -/
theorem existsUnique_hankelAdjacent_counts (k i : ℕ) (hk : 3 ≤ k) (h h' : ℕ → ℕ)
    (hi : h ∈ (Finset.Icc 2 k).piAntidiag i)
    (h'le : ∀ n ∈ Finset.Icc 3 (k-1), h' n ≤ h n)
    (h'zero : ∀ n ∉ Finset.Icc 3 (k-1), h' n = 0) :
    ∃! a : HankelAdjacentLetter k → ℕ,
      a ∈ (Finset.univ : Finset (HankelAdjacentLetter k)).piAntidiag i ∧
        hankelAdjacentTimeCount k a = h ∧
        ∀ n ∈ Finset.Icc 3 (k-1), hankelAdjacentNegativeAt k a n = h' n := by
  let a (p : HankelAdjacentLetter k) :=
    if p.2 then (if p.1.val=k then h k else h' p.1.val)
    else h (p.1.val-1)-h' (p.1.val-1)
  have hT : hankelAdjacentTimeCount k a = h := by
    funext n
    by_cases h₂ : n = 2
    · subst n
      have hp : 2+1 ∈ Finset.Icc 3 k := Finset.mem_Icc.mpr ⟨by decide,hk⟩
      have hn : 2 ∉ Finset.Icc 3 k := by simp
      have h'z : h' 2 = 0 := h'zero 2 (by simp)
      simp only [hankelAdjacentTimeCount, hankelAdjacentPositiveAt, hankelAdjacentNegativeAt,
        dite_eq_left hp, dite_eq_right hn, add_zero]
      simp [a, h'z]
    · by_cases hₖ : n = k
      · subst n
        have hp : k+1 ∉ Finset.Icc 3 k := fun h => by
          have := (Finset.mem_Icc.mp h).2
          omega
        have hn : k ∈ Finset.Icc 3 k := Finset.mem_Icc.mpr ⟨hk,le_rfl⟩
        simp only [hankelAdjacentTimeCount, hankelAdjacentPositiveAt, hankelAdjacentNegativeAt,
          dite_eq_right hp, dite_eq_left hn, zero_add]
        simp [a]
      · by_cases hm : n ∈ Finset.Icc 3 (k-1)
        · have ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hm
          have hp : n+1 ∈ Finset.Icc 3 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hn : n ∈ Finset.Icc 3 k := Finset.mem_Icc.mpr ⟨hn₁,by omega⟩
          simp only [hankelAdjacentTimeCount, hankelAdjacentPositiveAt, hankelAdjacentNegativeAt,
            dite_eq_left hp, dite_eq_left hn]
          simp [a, hₖ, Nat.sub_add_cancel (h'le n hm)]
        · have hout : n ∉ Finset.Icc 2 k := fun hn => hm (Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
              by have := (Finset.mem_Icc.mp hn).2; omega⟩)
          have hp : n+1 ∉ Finset.Icc 3 k := fun hn => hout (Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
              by have := (Finset.mem_Icc.mp hn).2; omega⟩)
          have hn : n ∉ Finset.Icc 3 k := fun hn => hout
            (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2⟩)
          have hz : h n = 0 := by
            by_contra hne
            exact hout ((Finset.mem_piAntidiag.mp hi).2 n hne)
          simp only [hankelAdjacentTimeCount, hankelAdjacentPositiveAt, hankelAdjacentNegativeAt,
            dite_eq_right hp, dite_eq_right hn, zero_add,hz]
  have hN (n : ℕ) (hn : n ∈ Finset.Icc 3 (k-1)) : hankelAdjacentNegativeAt k a n = h' n := by
    have ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have hmem : n ∈ Finset.Icc 3 k := Finset.mem_Icc.mpr ⟨hn₁,by omega⟩
    have hne : n ≠ k := by omega
    simp only [hankelAdjacentNegativeAt, dite_eq_left hmem, a, ite_true, ite_eq_right hne]
  have hMass : a ∈ (Finset.univ : Finset (HankelAdjacentLetter k)).piAntidiag i := by
    refine Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ => Finset.mem_univ _⟩
    rw [← sum_hankelAdjacentTimeCount, hT]
    exact (Finset.mem_piAntidiag.mp hi).1
  refine ⟨a, ⟨hMass,hT,hN⟩, ?_⟩
  intro b hb
  exact hankelAdjacent_counts_injective k (hb.2.1.trans hT.symm)
    (fun n hn => (hb.2.2 n hn).trans (hN n hn).symm)

/-- When k=2 there is no adjacent letter, so only the empty word survives. -/
theorem hankelAdjacentWordSum_two (τ : ℕ → ℂ) (f : ℕ → ℂ) (i r : ℕ) :
    hankelShiftWordSum (fun q : {q : ℕ // q ∈ Finset.Icc 3 2} => q.val-2)
      (fun q => hankelTimeDifference τ q.val) f i r =
      if i=0 then f r else 0 := by
  let : IsEmpty {q : ℕ // q ∈ Finset.Icc 3 2} := ⟨fun q => by
    have hq := Finset.mem_Icc.mp q.property
    omega⟩
  cases i with
  | zero => simp
  | succ i => rw [hankelShiftWordSum_succ]; simp

private abbrev AdjacentInterior (k : ℕ) := ↥(Finset.Icc 3 (k-1))

private abbrev AdjacentPrintedIndex (k i : ℕ) :=
  Σ h : ↥((Finset.Icc 2 k).piAntidiag i), (n : AdjacentInterior k) → Fin (h.val n.val+1)

private def packAdjacentCounts (k i : ℕ)
    (a : ↥((Finset.univ : Finset (HankelAdjacentLetter k)).piAntidiag i)) :
    AdjacentPrintedIndex k i := by
  let h := hankelAdjacentTimeCount k a.val
  have hs : h ∈ (Finset.Icc 2 k).piAntidiag i := by
    refine Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩
    · change (∑ n ∈ Finset.Icc 2 k, hankelAdjacentTimeCount k a.val n) = i
      rw [sum_hankelAdjacentTimeCount]
      exact (Finset.mem_piAntidiag.mp a.property).1
    · intro n hn
      by_contra hbad
      have hp : n+1 ∉ Finset.Icc 3 k := fun he => hbad
        (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp he).1; omega,
          by have := (Finset.mem_Icc.mp he).2; omega⟩)
      have hm : n ∉ Finset.Icc 3 k := fun he => hbad
        (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp he).1; omega, (Finset.mem_Icc.mp he).2⟩)
      exact hn (by simp [h, hankelAdjacentTimeCount, hankelAdjacentPositiveAt,
        hankelAdjacentNegativeAt, hp, hm])
  refine ⟨⟨h,hs⟩, fun n => ⟨hankelAdjacentNegativeAt k a.val n.val, ?_⟩⟩
  dsimp [h, hankelAdjacentTimeCount]
  omega

private theorem packAdjacentCounts_injective (k i : ℕ) :
    Function.Injective (packAdjacentCounts k i) := by
  intro a b he
  apply Subtype.ext
  apply hankelAdjacent_counts_injective k
  · exact congrArg (fun z : AdjacentPrintedIndex k i => z.1.val) he
  · intro n hn
    exact congrArg (fun z : AdjacentPrintedIndex k i => (z.2 ⟨n,hn⟩).val) he

private theorem packAdjacentCounts_surjective (k i : ℕ) (hk : 3 ≤ k) :
    Function.Surjective (packAdjacentCounts k i) := by
  intro z
  let b (n : ℕ) := if hn : n∈Finset.Icc 3 (k-1) then (z.2 ⟨n,hn⟩).val else 0
  have hb n (hn : n ∈ Finset.Icc 3 (k-1)) : b n ≤ z.1.val n := by
    simp only [b, dite_eq_left hn]
    exact Nat.le_of_lt_succ (z.2 ⟨n,hn⟩).isLt
  obtain ⟨a, ha, _⟩ := existsUnique_hankelAdjacent_counts k i hk z.1.val b z.1.property hb
    (fun n hn => by simp only [b, dite_eq_right hn])
  refine ⟨⟨a,ha.1⟩, ?_⟩
  have h : (packAdjacentCounts k i ⟨a,ha.1⟩).1 = z.1 := Subtype.ext ha.2.1
  apply Sigma.ext h
  have dep_ext {x y : ↥((Finset.Icc 2 k).piAntidiag i)} (e : x = y)
      (f : (n : AdjacentInterior k) → Fin (x.val n.val+1))
      (g : (n : AdjacentInterior k) → Fin (y.val n.val+1))
      (he : ∀ n, (f n).val = (g n).val) : HEq f g := by
    subst y
    exact heq_of_eq (funext fun n => Fin.ext (he n))
  refine dep_ext h _ _ (fun n => ?_)
  change hankelAdjacentNegativeAt k a n.val = (z.2 n).val
  rw [ha.2.2 n.val n.property]
  simp only [b, dite_eq_left n.property]

/-- The finite sum indexed literally by the time totals and independent
bounded choices of the interior negative counts in the paper. -/
theorem hankelAdjacentTimeMultinomial_eq_nested (k : ℕ) (hk : 3 ≤ k)
    (τ : ℕ → ℂ) (f : ℕ → ℂ) (i r : ℕ) :
    hankelAdjacentTimeMultinomial k τ f i r =
      ∑ h : ↥((Finset.Icc 2 k).piAntidiag i),
        ∑ b : (n : ↥(Finset.Icc 3 (k-1))) → Fin (h.val n.val+1),
          ((i.factorial : ℂ) * (-1 : ℂ)^((∑ n, (b n).val) + h.val k) /
            (((h.val 2).factorial : ℂ) * ((h.val k).factorial : ℂ) *
              ∏ n, (((h.val n.val-(b n).val).factorial : ℂ) * (((b n).val).factorial : ℂ)))) *
            (∏ n ∈ Finset.Icc 2 k, ((n : ℂ)*τ n)^h.val n) *
            f (r + ((∑ n ∈ Finset.Icc 2 (k-1), (n-1)*h.val n) + (k-2)*h.val k -
              ∑ n, (b n).val)) := by
  have hb : Function.Bijective (packAdjacentCounts k i) :=
    ⟨packAdjacentCounts_injective k i, packAdjacentCounts_surjective k i hk⟩
  let e := Equiv.ofBijective (packAdjacentCounts k i) hb
  rw [hankelAdjacentTimeMultinomial, ← Finset.sum_coe_sort, ← Fintype.sum_sigma']
  apply Fintype.sum_equiv e
  intro a
  have he : e a = packAdjacentCounts k i a := rfl
  rw [he]
  dsimp only [packAdjacentCounts]
  simp only [Finset.sum_coe_sort]
  rw [← Finset.prod_subtype (Finset.Icc 3 (k-1)) (fun _ => Iff.rfl)
    (fun n =>
      ((hankelAdjacentTimeCount k a.val n - hankelAdjacentNegativeAt k a.val n).factorial : ℂ) *
        ((hankelAdjacentNegativeAt k a.val n).factorial : ℂ))]

end ExchangeableArrays
