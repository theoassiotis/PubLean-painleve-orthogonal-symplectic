import ExchangeableArrays.HankelPolynomialInductionCoefficients

/-!
The shifted Hankel recurrence determines uniform polynomial numerators by induction
on the sum of the orders. The argument tracks the derivative order and the time
degree at the top rank independently of the analytic proof of the recurrence.
-/

open Finset
open scoped BigOperators

namespace ExchangeableArrays.HankelPolynomialInduction

noncomputable section

def Positive (q : List ℕ) : Prop := ∀ x ∈ q, 0 < x

/-- The sum of orders. -/
def weight (q : List ℕ) : ℕ := q.sum

/-- For a positive list, the sum of the orders minus one per part. -/
def excess (q : List ℕ) : ℕ := weight q - q.length

/-- The number of parts of order at least two. -/
def higher (q : List ℕ) : ℕ := q.countP (fun x => 2 ≤ x)

/-- The derivative budget. Each part of order at least two uses one unit of weight. -/
def budget (q : List ℕ) : ℕ := weight q - higher q

@[simp] theorem weight_cons (a : ℕ) (q : List ℕ) : weight (a :: q) = a + weight q := rfl

@[simp] theorem positive_cons {a : ℕ} {q : List ℕ} :
    Positive (a :: q) ↔ 0 < a ∧ Positive q := by
  simp only [Positive, List.mem_cons, forall_eq_or_imp]

theorem positive_perm {q r : List ℕ} (h : q.Perm r) : Positive q ↔ Positive r := by
  simp only [Positive, h.mem_iff]

theorem weight_perm {q r : List ℕ} (h : q.Perm r) : weight q = weight r := h.sum_eq

theorem excess_perm {q r : List ℕ} (h : q.Perm r) : excess q = excess r := by
  rw [excess, excess, weight_perm h, h.length_eq]

theorem higher_perm {q r : List ℕ} (h : q.Perm r) : higher q = higher r :=
  h.countP_eq _

theorem budget_perm {q r : List ℕ} (h : q.Perm r) : budget q = budget r := by
  rw [budget, budget, weight_perm h, higher_perm h]

theorem length_le_weight {q : List ℕ} (h : Positive q) : q.length ≤ weight q := by
  induction q with
  | nil => simp [weight]
  | cons a q ih =>
    obtain ⟨ha, hq⟩ := positive_cons.mp h
    have := ih hq
    simp only [List.length_cons, weight_cons]
    omega

theorem excess_cons {a : ℕ} {q : List ℕ} (ha : 0 < a) (hq : Positive q) :
    excess (a :: q) = a - 1 + excess q := by
  unfold excess
  rw [weight_cons, List.length_cons]
  have := length_le_weight hq
  omega

theorem higher_cons (a : ℕ) (q : List ℕ) :
    higher (a :: q) = higher q + if 2 ≤ a then 1 else 0 := by
  simp [higher, List.countP_cons]

theorem higher_le_cons (a : ℕ) (q : List ℕ) : higher q ≤ higher (a :: q) := by
  rw [higher_cons]
  omega

theorem two_mul_higher_le_weight (q : List ℕ) : 2 * higher q ≤ weight q := by
  induction q with
  | nil => decide
  | cons a q ih =>
    rw [higher_cons, weight_cons]
    split_ifs <;> omega

theorem budget_eq_excess_add_count_one {q : List ℕ} (hq : Positive q) :
    budget q = excess q + q.count 1 := by
  have h : higher q + q.count 1 = q.length := by
    induction q with
    | nil => decide
    | cons a q ih =>
      obtain ⟨ha, hq⟩ := positive_cons.mp hq
      have hq' := ih hq
      rw [higher_cons, List.count_cons, List.length_cons]
      by_cases he : a = 1
      · simp [he, ← hq', Nat.add_assoc]
      · have h₂ : 2 ≤ a := by omega
        simp [he, h₂]
        omega
  have := length_le_weight hq
  unfold budget excess
  omega

private theorem higher_mono_cons {a b : ℕ} (h : a ≤ b) (q : List ℕ) :
    higher (a :: q) ≤ higher (b :: q) := by
  rw [higher_cons, higher_cons]
  split_ifs <;> omega

@[simp] theorem weight_replicate_one (m : ℕ) : weight (List.replicate m 1) = m := by
  simp [weight]

@[simp] theorem excess_replicate_one (m : ℕ) : excess (List.replicate m 1) = 0 := by
  simp [excess]

@[simp] theorem higher_replicate_one (m : ℕ) : higher (List.replicate m 1) = 0 := by
  simp [higher, List.countP_replicate]

@[simp] theorem budget_replicate_one (m : ℕ) : budget (List.replicate m 1) = m := by
  simp [budget]

abbrev MomentFamily := ℕ → ℕ → List ℕ → ℝ → ℂ
abbrev JetFamily := ℕ → ℕ → ℕ → ℝ → ℂ

/-- Permuting the orders leaves the family unchanged. -/
def PermutationInvariant (F : MomentFamily) : Prop :=
  ∀ N S {q r : List ℕ}, q.Perm r → F N S q = F N S r

/-- The base recurrence, the binomial expansion when all orders equal one. -/
def AllOnesRule (A : ℕ → ℕ → Prop) (F : MomentFamily) (G : JetFamily) : Prop :=
  ∀ m N S : ℕ, 0 < N → A m S → ∀ t : ℝ, 0 < t →
    F N S (List.replicate m 1) t =
      ∑ j : Fin (m + 1), ((m.choose j.val : ℂ) * (-1)^j.val / (2 : ℂ)^m) * G N S j.val t

/-- The shifted recurrence when the distinguished order is two. -/
def SecondOrderRule (A : ℕ → ℕ → Prop) (F : MomentFamily) : Prop :=
  ∀ q : List ℕ, Positive q → ∀ N S : ℕ, 0 < N → A (weight (2 :: q)) S →
    ∀ t : ℝ, 0 < t →
      2 * (t : ℂ) * F N S (2 :: q) t =
        (N : ℂ) * (S : ℂ) * F N S q t
        + (-2 * (N : ℂ) * (S : ℂ) + 2 * (t : ℂ)) * F N S (1 :: q) t
        + ∑ j : Fin q.length, (q[j.val] : ℂ) *
          (F N S ((q[j.val] + 1) :: q.eraseIdx j.val) t -
            F N S (q[j.val] :: q.eraseIdx j.val) t)

/-- The shifted recurrence when the distinguished order is at least three. -/
def HigherOrderRule (A : ℕ → ℕ → Prop) (F : MomentFamily) : Prop :=
  ∀ (a : ℕ) (q : List ℕ), 0 < a → Positive q →
    ∀ N S : ℕ, 0 < N → A (weight ((a + 2) :: q)) S → ∀ t : ℝ, 0 < t →
      2 * (t : ℂ) * F N S ((a + 2) :: q) t =
        (N : ℂ) * ((S : ℂ) - (N : ℂ)) * F N S (a :: q) t
        + (-2 * (N : ℂ) * (S : ℂ) + 2 * (t : ℂ)) * F N S ((a + 1) :: q) t
        + (N : ℂ)^2 *
          ((∑ i ∈ Finset.Icc 1 a, F N S (i :: (a + 1 - i) :: q) t) -
           (∑ i ∈ Finset.Icc 1 (a - 1), F N S (i :: (a - i) :: q) t))
        + ∑ j : Fin q.length, (q[j.val] : ℂ) *
          (F N S ((q[j.val] + a + 1) :: q.eraseIdx j.val) t -
            F N S ((q[j.val] + a) :: q.eraseIdx j.val) t)

/-- The time-cleared expansion at the grades of a positive list of orders. -/
def HasPolynomialWitness (A : ℕ → ℕ → Prop) (F : MomentFamily) (G : JetFamily)
    (q : List ℕ) : Prop :=
  HasExpansion A G (weight q) (excess q) (budget q)
    (fun N S t => (t : ℂ) ^ (weight q - 1) * F N S q t)

private theorem witness_perm {A : ℕ → ℕ → Prop} {F : MomentFamily} {G : JetFamily}
    (hF : PermutationInvariant F) {q r : List ℕ} (h : q.Perm r)
    (hr : HasPolynomialWitness A F G r) : HasPolynomialWitness A F G q := by
  rw [HasPolynomialWitness, weight_perm h, excess_perm h, budget_perm h]
  exact HasExpansion.congr hr (fun N S _ _ t _ => by rw [hF N S h])

private theorem allOnes_witness {A : ℕ → ℕ → Prop} {F : MomentFamily} {G : JetFamily}
    (h : AllOnesRule A F G) (m : ℕ) : HasPolynomialWitness A F G (List.replicate m 1) := by
  simp only [HasPolynomialWitness, weight_replicate_one, excess_replicate_one, budget_replicate_one]
  refine ⟨fun j => monomial (m - 1) 0 0 ((m.choose j.val : ℂ) * (-1)^j.val / (2 : ℂ)^m),
    fun _ => ⟨Bounds.monomial le_rfl le_rfl le_rfl (fun _ => le_rfl), by simp⟩, ?_⟩
  intro N S hN hS t ht
  change (t : ℂ) ^ (m - 1) * F N S (List.replicate m 1) t = _
  rw [h m N S hN hS t ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [evaluation_monomial, pow_zero, mul_one]
  ring

private def Contribution (A : ℕ → ℕ → Prop) (G : JetFamily) (q : List ℕ)
    (f : ℕ → ℕ → ℝ → ℂ) : Prop :=
  HasExpansion A G (weight q) (excess q) (budget q)
    (fun N S t => (t : ℂ) ^ (weight q - 2) / 2 * f N S t)

private theorem Contribution.congr {A : ℕ → ℕ → Prop} {G : JetFamily}
    {q : List ℕ} {f g : ℕ → ℕ → ℝ → ℂ} (hf : Contribution A G q f)
    (h : ∀ N S t, g N S t = f N S t) : Contribution A G q g :=
  HasExpansion.congr hf fun N S _ _ t _ => by rw [h N S t]

private theorem Contribution.add {A : ℕ → ℕ → Prop} {G : JetFamily}
    {q : List ℕ} {f g : ℕ → ℕ → ℝ → ℂ}
    (hf : Contribution A G q f) (hg : Contribution A G q g) :
    Contribution A G q (fun N S t => f N S t + g N S t) :=
  HasExpansion.congr (HasExpansion.add hf hg) (fun N S _ _ t _ => by dsimp; rw [mul_add])

private theorem Contribution.sum {A : ℕ → ℕ → Prop} {G : JetFamily} {q : List ℕ}
    {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℕ → ℝ → ℂ}
    (h : ∀ i ∈ s, Contribution A G q (f i)) :
    Contribution A G q (fun N S t => ∑ i ∈ s, f i N S t) :=
  HasExpansion.congr (HasExpansion.sum (s := s) h)
    (fun N S _ _ t _ => by dsimp; rw [mul_sum])

/-- The weight, higher-order count, and monomial degrees for an individual recurrence term. -/
private structure Fits (q r : List ℕ) (x y z : ℕ) : Prop where
  weight_lt : weight r < weight q
  higher_le : higher q ≤ higher r + 1
  time_le : x ≤ 1
  parameter_le : y + excess r ≤ excess q
  rank_le : z + excess r ≤ excess q
  time_eq_zero : z + excess r = excess q → x = 0

private abbrev InductionHypothesis (A : ℕ → ℕ → Prop) (F : MomentFamily) (G : JetFamily)
    (q : List ℕ) :=
  ∀ r, Positive r → weight r < weight q → HasPolynomialWitness A F G r

private theorem contribution_of_monomial {A : ℕ → ℕ → Prop} {F : MomentFamily} {G : JetFamily}
    {q r : List ℕ} {x y z : ℕ} (v : ℂ)
    (hA : ∀ w w' S, w' ≤ w → A w S → A w' S)
    (hW : 2 ≤ weight q) (hr : Positive r)
    (ih : InductionHypothesis A F G q) (h : Fits q r x y z) :
    Contribution A G q
      (fun N S t => v * (N : ℂ)^z * (S : ℂ)^y * (t : ℂ)^x * F N S r t) := by
  have hWr := h.weight_lt
  have hHr := two_mul_higher_le_weight r
  have hHq := h.higher_le
  have hx := h.time_le
  let k := weight q - 2 - (weight r - 1)
  have hk : k + (weight r - 1) = weight q - 2 := by
    dsimp [k]
    omega
  have hM : budget r ≤ budget q := by
    unfold budget
    omega
  have hL (he : z + excess r = excess q) :
      k + x + (budget r - 1) ≤ budget q - 1 := by
    have hzero := h.time_eq_zero he
    unfold budget
    by_cases h0 : weight r = 0 <;> omega
  have hMul := HasExpansion.monomial_mul
    (x := k + x) (v := v / 2) (ih r hr hWr)
    (fun S hS => hA _ _ S hWr.le hS) hM (by omega) h.parameter_le h.rank_le hL
  refine HasExpansion.congr hMul ?_
  intro N S _ _ t _
  change (t : ℂ) ^ (weight q - 2) / 2 *
    (v * (N : ℂ)^z * (S : ℂ)^y * (t : ℂ)^x * F N S r t) =
    v / 2 * (N : ℂ)^z * (S : ℂ)^y * (t : ℂ) ^ (k + x) *
      ((t : ℂ) ^ (weight r - 1) * F N S r t)
  rw [← hk, pow_add, pow_add]
  ring

private theorem fits_lower_one {a : ℕ} {q : List ℕ} (hq : Positive q) :
    Fits ((a + 2) :: q) ((a + 1) :: q) 0 1 1 := by
  refine ⟨by simp, ?_, by decide, ?_, ?_, by simp⟩
  · rw [higher_cons (a + 2), ite_eq_left (by omega : 2 ≤ a + 2)]
    have := higher_le_cons (a + 1) q
    omega
  all_goals
    rw [excess_cons (by omega : 0 < a + 1) hq, excess_cons (by omega : 0 < a + 2) hq]
    omega

private theorem fits_time {a : ℕ} {q : List ℕ} (hq : Positive q) :
    Fits ((a + 2) :: q) ((a + 1) :: q) 1 0 0 := by
  obtain ⟨hw, hh, _, hs, hn, _⟩ := fits_lower_one (a := a) hq
  refine ⟨hw, hh, by decide, by omega, by omega, by omega⟩

private theorem fits_lower_two {a : ℕ} {q : List ℕ} (ha : 0 < a) (hq : Positive q)
    {y z : ℕ} (hy : y ≤ 2) (hz : z ≤ 2) : Fits ((a + 2) :: q) (a :: q) 0 y z := by
  refine ⟨by simp, ?_, by decide, ?_, ?_, by simp⟩
  · rw [higher_cons (a + 2), ite_eq_left (by omega : 2 ≤ a + 2)]
    have := higher_le_cons a q
    omega
  all_goals
    rw [excess_cons ha hq, excess_cons (by omega : 0 < a + 2) hq]
    omega

private theorem fits_remove_two {q : List ℕ} (hq : Positive q) : Fits (2 :: q) q 0 1 1 := by
  refine ⟨by simp, by simp [higher_cons], by decide, ?_, ?_, by simp⟩
  all_goals rw [excess_cons (by decide : 0 < 2) hq]

private theorem fits_split {a u v : ℕ} {q : List ℕ}
    (hu : 0 < u) (hv : 0 < v) (hq : Positive q) (h : u + v ≤ a + 1) :
    Fits ((a + 2) :: q) (u :: v :: q) 0 0 2 := by
  refine ⟨?_, ?_, by decide, ?_, ?_, by simp⟩
  · simp only [weight_cons]
    omega
  · rw [higher_cons (a + 2), ite_eq_left (by omega : 2 ≤ a + 2)]
    exact Nat.add_le_add_right ((higher_le_cons v q).trans (higher_le_cons u (v :: q))) 1
  all_goals
    rw [excess_cons hu (positive_cons.mpr ⟨hv, hq⟩), excess_cons hv hq,
      excess_cons (by omega : 0 < a + 2) hq]
    omega

private theorem positive_join {q : List ℕ} (hq : Positive q) (j : Fin q.length) (a δ : ℕ) :
    Positive ((q[j.val] + a + δ) :: q.eraseIdx j.val) := by
  have hp := List.getElem_cons_eraseIdx_perm j.isLt
  obtain ⟨hj, hrest⟩ := positive_cons.mp ((positive_perm hp).mpr hq)
  exact positive_cons.mpr ⟨by omega, hrest⟩

private theorem fits_join {a δ : ℕ} {q : List ℕ} (hq : Positive q) (j : Fin q.length)
    (hδ : δ ≤ 1) : Fits ((a + 2) :: q) ((q[j.val] + a + δ) :: q.eraseIdx j.val) 0 0 0 := by
  have hp := List.getElem_cons_eraseIdx_perm j.isLt
  obtain ⟨hj, hrest⟩ := positive_cons.mp ((positive_perm hp).mpr hq)
  have hw := weight_perm hp
  rw [weight_cons] at hw
  have hD := excess_perm hp
  rw [excess_cons hj hrest] at hD
  have hh := higher_perm hp
  refine ⟨?_, ?_, by decide, ?_, ?_, by simp⟩
  · simp only [weight_cons]
    omega
  · rw [higher_cons (a + 2), ite_eq_left (by omega : 2 ≤ a + 2), ← hh]
    exact Nat.add_le_add_right (higher_mono_cons (by omega) _) 1
  all_goals
    rw [excess_cons (by omega : 0 < q[j.val] + a + δ) hrest,
      excess_cons (by omega : 0 < a + 2) hq]
    omega

section Recurrence

variable {A : ℕ → ℕ → Prop} {F : MomentFamily} {G : JetFamily}
variable (hA : ∀ w w' S, w' ≤ w → A w S → A w' S)

include hA

private theorem contribution_lower_one {a : ℕ} {q : List ℕ} (hq : Positive q)
    (ih : InductionHypothesis A F G ((a + 2) :: q)) :
    Contribution A G ((a + 2) :: q)
      (fun N S t => (-2 * (N : ℂ) * (S : ℂ) + 2 * (t : ℂ)) * F N S ((a + 1) :: q) t) := by
  have hW : 2 ≤ weight ((a + 2) :: q) := by simp only [weight_cons]; omega
  have hp : Positive ((a + 1) :: q) := positive_cons.mpr ⟨by omega, hq⟩
  have hNS := contribution_of_monomial (-2) hA hW hp ih (fits_lower_one hq)
  have ht := contribution_of_monomial 2 hA hW hp ih (fits_time hq)
  apply Contribution.congr (Contribution.add hNS ht)
  intro N S t
  simp only [pow_one, pow_zero, mul_one, add_mul]

private theorem contribution_lower_two {a : ℕ} {q : List ℕ} (ha : 0 < a) (hq : Positive q)
    (ih : InductionHypothesis A F G ((a + 2) :: q)) :
    Contribution A G ((a + 2) :: q)
      (fun N S t => (N : ℂ) * ((S : ℂ) - (N : ℂ)) * F N S (a :: q) t) := by
  have hW : 2 ≤ weight ((a + 2) :: q) := by simp only [weight_cons]; omega
  have hp : Positive (a :: q) := positive_cons.mpr ⟨ha, hq⟩
  have hNS := contribution_of_monomial 1 hA hW hp ih
    (fits_lower_two ha hq (y := 1) (z := 1) (by decide) (by decide))
  have hNN := contribution_of_monomial (-1) hA hW hp ih
    (fits_lower_two ha hq (y := 0) (z := 2) (by decide) (by decide))
  apply Contribution.congr (Contribution.add hNS hNN)
  intro N S t
  simp only [pow_zero, pow_one, one_mul, mul_one]
  ring

private theorem contribution_joins {a : ℕ} {q : List ℕ} (hq : Positive q)
    (ih : InductionHypothesis A F G ((a + 2) :: q)) :
    Contribution A G ((a + 2) :: q)
      (fun N S t => ∑ j : Fin q.length, (q[j.val] : ℂ) *
          (F N S ((q[j.val] + a + 1) :: q.eraseIdx j.val) t -
            F N S ((q[j.val] + a) :: q.eraseIdx j.val) t)) := by
  have hW : 2 ≤ weight ((a + 2) :: q) := by simp only [weight_cons]; omega
  refine Contribution.sum (s := Finset.univ) fun j _ => ?_
  have hPlus := contribution_of_monomial (q[j.val] : ℂ) hA hW (positive_join hq j a 1) ih
    (fits_join hq j (δ := 1) (by decide))
  have hMinus := contribution_of_monomial (-(q[j.val] : ℂ)) hA hW (positive_join hq j a 0) ih
    (fits_join hq j (δ := 0) (by decide))
  apply Contribution.congr (Contribution.add hPlus hMinus)
  intro N S t
  simp only [pow_zero, mul_one, Nat.add_zero]
  ring

private theorem contribution_splits {a : ℕ} {q : List ℕ} (hq : Positive q)
    (ih : InductionHypothesis A F G ((a + 2) :: q)) :
    Contribution A G ((a + 2) :: q)
      (fun N S t => (N : ℂ)^2 *
        ((∑ i ∈ Finset.Icc 1 a, F N S (i :: (a + 1 - i) :: q) t) -
         (∑ i ∈ Finset.Icc 1 (a - 1), F N S (i :: (a - i) :: q) t))) := by
  have hW : 2 ≤ weight ((a + 2) :: q) := by simp only [weight_cons]; omega
  have hPlus : Contribution A G ((a + 2) :: q)
      (fun N S t => ∑ i ∈ Finset.Icc 1 a, (N : ℂ)^2 * F N S (i :: (a + 1 - i) :: q) t) := by
    refine Contribution.sum fun i hi => ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    have hp : Positive (i :: (a + 1 - i) :: q) :=
      positive_cons.mpr ⟨by omega, positive_cons.mpr ⟨by omega, hq⟩⟩
    have hfit : Fits ((a + 2) :: q) (i :: (a + 1 - i) :: q) 0 0 2 :=
      fits_split (by omega) (by omega) hq (by omega)
    simpa only [pow_zero, one_mul, mul_one] using contribution_of_monomial 1 hA hW hp ih hfit
  have hMinus : Contribution A G ((a + 2) :: q)
      (fun N S t => ∑ i ∈ Finset.Icc 1 (a - 1), (-(N : ℂ)^2) * F N S (i :: (a - i) :: q) t) := by
    refine Contribution.sum fun i hi => ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    have hp : Positive (i :: (a - i) :: q) :=
      positive_cons.mpr ⟨by omega, positive_cons.mpr ⟨by omega, hq⟩⟩
    have hfit : Fits ((a + 2) :: q) (i :: (a - i) :: q) 0 0 2 :=
      fits_split (by omega) (by omega) hq (by omega)
    simpa only [pow_zero, neg_one_mul, mul_one] using
      contribution_of_monomial (-1) hA hW hp ih hfit
  apply Contribution.congr (Contribution.add hPlus hMinus)
  intro N S t
  simp only [← Finset.mul_sum]
  ring

omit hA in
private theorem witness_of_contribution {q : List ℕ} {f : ℕ → ℕ → ℝ → ℂ}
    (hW : 2 ≤ weight q) (hf : Contribution A G q f)
    (hRec : ∀ N S, 0 < N → A (weight q) S → ∀ t : ℝ, 0 < t →
      2 * (t : ℂ) * F N S q t = f N S t) :
    HasPolynomialWitness A F G q := by
  apply HasExpansion.congr hf
  intro N S hN hS t ht
  change (t : ℂ) ^ (weight q - 1) * F N S q t = (t : ℂ) ^ (weight q - 2) / 2 * f N S t
  rw [← hRec N S hN hS t ht, show weight q - 1 = weight q - 2 + 1 by omega, pow_succ]
  ring

private theorem witness_two {q : List ℕ} (hq : Positive q) (hRec : SecondOrderRule A F)
    (ih : InductionHypothesis A F G (2 :: q)) :
    HasPolynomialWitness A F G (2 :: q) := by
  have hW : 2 ≤ weight (2 :: q) := by simp
  have h₁ : Contribution A G (2 :: q) (fun N S t => (N : ℂ) * (S : ℂ) * F N S q t) := by
    simpa only [pow_zero, pow_one, one_mul, mul_one] using
      contribution_of_monomial 1 hA hW hq ih (fits_remove_two hq)
  exact witness_of_contribution hW
    (Contribution.add (Contribution.add h₁ (contribution_lower_one hA (a := 0) hq ih))
      (contribution_joins hA (a := 0) hq ih)) (hRec q hq)

private theorem witness_higher {a : ℕ} {q : List ℕ} (ha : 0 < a) (hq : Positive q)
    (hRec : HigherOrderRule A F) (ih : InductionHypothesis A F G ((a + 2) :: q)) :
    HasPolynomialWitness A F G ((a + 2) :: q) := by
  have hW : 2 ≤ weight ((a + 2) :: q) := by simp only [weight_cons]; omega
  have h₁ := contribution_lower_two hA ha hq ih
  have h₂ := contribution_lower_one hA hq ih
  have h₃ := contribution_splits hA hq ih
  have h₄ := contribution_joins hA hq ih
  exact witness_of_contribution hW
    (Contribution.add (Contribution.add (Contribution.add h₁ h₂) h₃) h₄) (hRec a q ha hq)

/-- The two shifted recurrences and the all-ones rule give a uniform polynomial witness
at every positive list of orders. The parameter domain can depend on the weight. -/
theorem hasPolynomialWitness_of_recurrence
    (hF : PermutationInvariant F) (hOnes : AllOnesRule A F G)
    (hTwo : SecondOrderRule A F) (hHigher : HigherOrderRule A F)
    (q : List ℕ) (hq : Positive q) :
    HasPolynomialWitness A F G q := by
  suffices h : ∀ w r, weight r = w → Positive r → HasPolynomialWitness A F G r from
    h (weight q) q rfl hq
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro r hw hr
    by_cases h : ∃ a ∈ r, 2 ≤ a
    · obtain ⟨a, ha, ha₂⟩ := h
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
      let s := r.erase (b + 2)
      have hp : r.Perm ((b + 2) :: s) := List.perm_cons_erase ha
      have hs := (positive_cons.mp ((positive_perm hp).mp hr)).2
      have hws := weight_perm hp
      have hsmall : InductionHypothesis A F G ((b + 2) :: s) :=
        fun t ht hwt => ih (weight t) (by omega) t rfl ht
      apply witness_perm hF hp
      by_cases hb : b = 0
      · subst b
        exact witness_two hA hs hTwo hsmall
      · exact witness_higher hA (a := b) (by omega) hs hHigher hsmall
    · have hr' : r = List.replicate r.length 1 := List.eq_replicate_length.mpr fun a ha => by
        have hpos := hr a ha
        have hlt : ¬ 2 ≤ a := fun hn => h ⟨a, ha, hn⟩
        omega
      rw [hr']
      exact allOnes_witness hOnes r.length

end Recurrence

/-- The coefficientwise bounds imply all three polynomial degree bounds and the
sharper time bound at top rank. -/
theorem HasPolynomialWitness.exists_polynomials {A : ℕ → ℕ → Prop} {F : MomentFamily}
    {G : JetFamily} {q : List ℕ} (h : HasPolynomialWitness A F G q) :
    ∃ P : Fin (budget q + 1) → Proposal.FiniteCoefficients,
      (∀ j, (P j).natDegree ≤ weight q - 1) ∧
      (∀ j a, ((P j).coeff a).natDegree ≤ excess q) ∧
      (∀ j a b, (((P j).coeff a).coeff b).natDegree ≤ excess q) ∧
      (∀ j a b, budget q - 1 < a → coeff (P j) a b (excess q) = 0) ∧
      ∀ N S : ℕ, 0 < N → A (weight q) S → ∀ t : ℝ, 0 < t →
        (t : ℂ) ^ (weight q - 1) * F N S q t =
          ∑ j, Proposal.evalFiniteCoefficients (P j) N (S : ℂ) t * G N S j.val t := by
  obtain ⟨P, hP, hEq⟩ := h
  exact ⟨P, fun j => (hP j).1.natDegree_time, fun j => (hP j).1.natDegree_parameter,
    fun j => (hP j).1.natDegree_rank, fun j _ b ha => (hP j).1.coeff_top_rank_eq_zero ha b, hEq⟩

/-- The list of insertion orders associated to a multiplicity vector in §4.4. -/
def partitionOrders {l : ℕ} (n : Fin l → ℕ) : List ℕ :=
  (List.finRange l).flatMap fun j => List.replicate (n j) (Proposal.order j)

theorem two_le_of_mem_partitionOrders {l : ℕ} {n : Fin l → ℕ} {a : ℕ}
    (ha : a ∈ partitionOrders n) : 2 ≤ a := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ha
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hj
  simp [Proposal.order]

theorem partitionOrders_positive {l : ℕ} (n : Fin l → ℕ) : Positive (partitionOrders n) :=
  fun _ ha => (by decide : 0 < 2).trans_le (two_le_of_mem_partitionOrders ha)

@[simp] theorem partitionOrders_length {l : ℕ} (n : Fin l → ℕ) :
    (partitionOrders n).length = Proposal.totalMultiplicity n := by
  simp [partitionOrders, Proposal.totalMultiplicity, ← Fin.sum_univ_def]

@[simp] theorem partitionOrders_weight {l : ℕ} (n : Fin l → ℕ) :
    weight (partitionOrders n) = Proposal.weightedDegree n := by
  simp [weight, partitionOrders, List.flatMap_def, List.sum_flatten, List.map_map,
    Function.comp_def, Proposal.weightedDegree, ← Fin.sum_univ_def, Nat.mul_comm]

theorem excess_eq_sum_sub_one {q : List ℕ} (hq : Positive q) :
    excess q = (q.map fun a => a - 1).sum := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    obtain ⟨ha, hq⟩ := positive_cons.mp hq
    rw [excess_cons ha hq, ih hq]
    rfl

@[simp] theorem partitionOrders_excess {l : ℕ} (n : Fin l → ℕ) :
    excess (partitionOrders n) = Proposal.maxDeriv n := by
  rw [excess_eq_sum_sub_one (partitionOrders_positive n)]
  simp [partitionOrders, List.flatMap_def, List.sum_flatten, List.map_map,
    Function.comp_def, Proposal.maxDeriv, ← Fin.sum_univ_def, Nat.mul_comm]

@[simp] theorem partitionOrders_higher {l : ℕ} (n : Fin l → ℕ) :
    higher (partitionOrders n) = Proposal.totalMultiplicity n := by
  rw [← partitionOrders_length n]
  exact List.countP_eq_length.mpr fun _ ha => by simpa using two_le_of_mem_partitionOrders ha

@[simp] theorem partitionOrders_budget {l : ℕ} (n : Fin l → ℕ) :
    budget (partitionOrders n) = Proposal.maxDeriv n := by
  rw [← partitionOrders_excess n, budget, excess, partitionOrders_higher, partitionOrders_length]

/-- Convert the list induction to the multiplicity-vector bounds in §4.4. -/
theorem exists_partition_polynomials_of_recurrence
    {A : ℕ → ℕ → Prop} {F : MomentFamily} {G : JetFamily}
    (hA : ∀ w w' S, w' ≤ w → A w S → A w' S)
    (hF : PermutationInvariant F) (hOnes : AllOnesRule A F G)
    (hTwo : SecondOrderRule A F) (hHigher : HigherOrderRule A F)
    {l : ℕ} (n : Fin l → ℕ) :
    let W := Proposal.weightedDegree n
    let D := Proposal.maxDeriv n
    ∃ P : Fin (D + 1) → Proposal.FiniteCoefficients,
      (∀ j, (P j).natDegree ≤ W - 1) ∧
      (∀ j a, ((P j).coeff a).natDegree ≤ D) ∧
      (∀ j a b, (((P j).coeff a).coeff b).natDegree ≤ D) ∧
      (∀ j a b, D - 1 < a → (((P j).coeff a).coeff b).coeff D = 0) ∧
      ∀ N S : ℕ, 0 < N → A W S → ∀ t : ℝ, 0 < t →
        (t : ℂ) ^ (W - 1) * F N S (partitionOrders n) t =
          ∑ j, Proposal.evalFiniteCoefficients (P j) N (S : ℂ) t * G N S j.val t := by
  have h := hasPolynomialWitness_of_recurrence hA hF hOnes hTwo hHigher
    (partitionOrders n) (partitionOrders_positive n)
  unfold HasPolynomialWitness at h
  rw [partitionOrders_excess, partitionOrders_budget] at h
  simp only [partitionOrders_weight] at h
  obtain ⟨P, hP, hEq⟩ := h
  exact ⟨P, fun j => (hP j).1.natDegree_time, fun j => (hP j).1.natDegree_parameter,
    fun j => (hP j).1.natDegree_rank, fun j _ b ha => (hP j).1.coeff_top_rank_eq_zero ha b, hEq⟩

end
end ExchangeableArrays.HankelPolynomialInduction
