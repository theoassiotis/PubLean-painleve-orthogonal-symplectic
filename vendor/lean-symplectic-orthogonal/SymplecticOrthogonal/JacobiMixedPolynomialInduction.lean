module

public import SymplecticOrthogonal.JacobiPolynomialWitness

/-! The degree-counting induction for (7) and (77), with the Jacobi rank
scalings. List weights and their elementary lemmas follow the checked
`ExchangeableArrays.HankelPolynomialInduction` argument; the recurrences
and the two shape parameters here are those of the Jacobi ensemble. -/

open Finset
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal.JacobiMixedPolynomialInduction

def Positive (q : List ℕ) : Prop := ∀ x ∈ q, 0 < x

def weight (q : List ℕ) : ℕ := q.sum

def excess (q : List ℕ) : ℕ := weight q - q.length

def higher (q : List ℕ) : ℕ := q.countP (fun x => 2 ≤ x)

def budget (q : List ℕ) : ℕ := weight q - higher q

abbrev MomentFamily := ℕ → ℝ → ℝ → List ℕ → ℝ → ℝ

def PermutationInvariant (F : MomentFamily) : Prop :=
  ∀ N a b {q r : List ℕ}, q.Perm r → F N a b q = F N a b r

def AllOnesRule (F : MomentFamily) (J : JacobiMomentJets) : Prop :=
  ∀ (m N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
    F N a b (List.replicate m 1) t = (-1 : ℝ) ^ m * J N a b m t

def SecondOrderRule (F : MomentFamily) : Prop :=
  ∀ q : List ℕ, Positive q → ∀ (N : ℕ) (a b t : ℝ),
    0 < N → -1 < b → -1 < a → 0 < t →
    t * F N a b (2 :: q) t =
      (N : ℝ) * (a + b + N) * F N a b q t +
      (t - a * (N : ℝ)^2) * F N a b (1 :: q) t +
      ∑ j : Fin q.length, (q[j.val] : ℝ) *
        (F N a b ((q[j.val] + 1) :: q.eraseIdx j.val) t -
          F N a b (q[j.val] :: q.eraseIdx j.val) t)

def HigherOrderRule (F : MomentFamily) : Prop :=
  ∀ (d : ℕ) (q : List ℕ), 0 < d → Positive q →
    ∀ (N : ℕ) (a b t : ℝ),
      0 < N → -1 < b → -1 < a → 0 < t →
      t * F N a b ((d + 2) :: q) t =
        (N : ℝ)^2 * (a + b) * F N a b (d :: q) t +
        (t - a * (N : ℝ)^2) * F N a b ((d + 1) :: q) t +
        (N : ℝ)^4 *
          ((∑ i ∈ Finset.Icc 1 d, F N a b (i :: (d + 1 - i) :: q) t) -
           (∑ i ∈ Finset.Icc 1 (d - 1), F N a b (i :: (d - i) :: q) t)) +
        ∑ j : Fin q.length, (q[j.val] : ℝ) *
          (F N a b ((q[j.val] + d + 1) :: q.eraseIdx j.val) t -
            F N a b ((q[j.val] + d) :: q.eraseIdx j.val) t)

def HasPolynomialWitness (F : MomentFamily) (J : JacobiMomentJets) (q : List ℕ) : Prop :=
  JacobiMonomialExpansion (weight q) (excess q) (budget q) J
    (fun N a b t => t ^ weight q * F N a b q t)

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

private theorem witness_perm {F : MomentFamily} {J : JacobiMomentJets}
    (hF : PermutationInvariant F) {q r : List ℕ} (h : q.Perm r)
    (hr : HasPolynomialWitness F J r) : HasPolynomialWitness F J q := by
  unfold HasPolynomialWitness
  rw [weight_perm h, excess_perm h, budget_perm h]
  exact hr.congr (fun N a b t _ _ _ _ => by
    rw [hF N a b h])

private theorem allOnes_witness {F : MomentFamily} {J : JacobiMomentJets}
    (h : AllOnesRule F J) (m : ℕ) : HasPolynomialWitness F J (List.replicate m 1) := by
  simp only [HasPolynomialWitness, weight_replicate_one, excess_replicate_one, budget_replicate_one]
  let u : JacobiRecurrenceMonomial := ⟨(-1 : ℝ)^m, m, 0, 0, 0, m⟩
  refine ⟨[u], ?_, ?_⟩
  · intro v hv
    have hv' : v = u := List.mem_singleton.mp hv
    subst v
    exact ⟨le_rfl, id, Nat.zero_le _, le_rfl, le_rfl, le_rfl, fun _ => le_rfl, fun _ => rfl⟩
  · intro N a b t hN hb ha ht
    change t ^ m * F N a b (List.replicate m 1) t = _
    rw [h m N a b t hN hb ha ht]
    simp only [u, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      JacobiRecurrenceMonomial.eval, pow_zero, mul_one]
    ring

private def Contribution (J : JacobiMomentJets) (q : List ℕ) (f : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  JacobiMonomialExpansion (weight q) (excess q) (budget q) J
    (fun N a b t => t ^ (weight q - 1) * f N a b t)

private theorem Contribution.congr {J : JacobiMomentJets}
    {q : List ℕ} {f g : ℕ → ℝ → ℝ → ℝ → ℝ} (hf : Contribution J q f)
    (h : ∀ N a b t, g N a b t = f N a b t) : Contribution J q g :=
  JacobiMonomialExpansion.congr hf fun N a b t _ _ _ _ =>
    congrArg (fun x => t ^ (weight q - 1) * x) (h N a b t)

private theorem Contribution.add {J : JacobiMomentJets}
    {q : List ℕ} {f g : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hf : Contribution J q f) (hg : Contribution J q g) :
    Contribution J q (fun N a b t => f N a b t + g N a b t) :=
  JacobiMonomialExpansion.congr (JacobiMonomialExpansion.add hf hg)
    (fun N a b t _ _ _ _ => by dsimp only; rw [mul_add])

private theorem Contribution.sum {J : JacobiMomentJets} {q : List ℕ}
    {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ s, Contribution J q (f i)) :
    Contribution J q (fun N a b t => ∑ i ∈ s, f i N a b t) :=
  JacobiMonomialExpansion.congr (JacobiMonomialExpansion.sum (s := s) h)
    (fun N a b t _ _ _ _ => by dsimp only; rw [mul_sum])

private structure Fits (q r : List ℕ) (x z u v : ℕ) : Prop where
  weight_lt : weight r < weight q
  higher_le : higher q ≤ higher r + 1
  time_le : x ≤ 1
  shape_le : u + v + excess r ≤ excess q
  rank_le : z + 2 * excess r ≤ 2 * excess q
  time_eq_zero : z + 2 * excess r = 2 * excess q → x = 0
  second_shape_eq_zero : z + 2 * excess r = 2 * excess q → v = 0

private abbrev InductionHypothesis (F : MomentFamily) (J : JacobiMomentJets) (q : List ℕ) :=
  ∀ r, Positive r → weight r < weight q → HasPolynomialWitness F J r

private theorem contribution_of_monomial {F : MomentFamily} {J : JacobiMomentJets}
    {q r : List ℕ} {x z u v : ℕ} (c : ℝ)
    (hW : 2 ≤ weight q) (hr : Positive r)
    (ih : InductionHypothesis F J q) (h : Fits q r x z u v) :
    Contribution J q
      (fun N a b t => c * t ^ x * (N : ℝ)^z * a ^ u * b ^ v * F N a b r t) := by
  have hWr := h.weight_lt
  have hHr := two_mul_higher_le_weight r
  have hHq := h.higher_le
  have hx := h.time_le
  let k := weight q - 1 - weight r
  have hk : k + weight r = weight q - 1 := by
    dsimp [k]
    omega
  have hB : budget r ≤ budget q := by
    unfold budget
    omega
  have hTop (he : z + 2 * excess r = 2 * excess q) : k + x + budget r ≤ budget q := by
    have hzero := h.time_eq_zero he
    unfold budget
    omega
  have hMul := JacobiMonomialExpansion.multiply (W := weight q)
    (i := k + x) (ih r hr hWr) c
    (by omega) (by omega) h.rank_le h.shape_le hB hTop h.second_shape_eq_zero
  refine JacobiMonomialExpansion.congr hMul ?_
  intro N a b t _ _ _ _
  change t ^ (weight q - 1) *
    (c * t ^ x * (N : ℝ)^z * a ^ u * b ^ v * F N a b r t) =
    c * t ^ (k + x) * (N : ℝ)^z * a ^ u * b ^ v *
      (t ^ weight r * F N a b r t)
  rw [← hk, pow_add, pow_add]
  ring

private theorem fits_lower_one {d : ℕ} {q : List ℕ} (hq : Positive q)
    {x z u : ℕ} (hx : x ≤ 1) (hz : z ≤ 2) (hu : u ≤ 1) (hzx : z = 2 → x = 0) :
    Fits ((d+2) :: q) ((d+1) :: q) x z u 0 := by
  refine ⟨by simp, ?_, hx, ?_, ?_, ?_, by simp⟩
  · rw [higher_cons (d+2), ite_eq_left (by omega : 2 ≤ d+2)]
    have := higher_le_cons (d+1) q
    omega
  all_goals
    rw [excess_cons (by omega : 0 < d+1) hq, excess_cons (by omega : 0 < d+2) hq]
    omega

private theorem fits_lower_two {d : ℕ} {q : List ℕ} (hd : 0 < d) (hq : Positive q)
    {u v : ℕ} (huv : u + v ≤ 1) : Fits ((d+2) :: q) (d :: q) 0 2 u v := by
  refine ⟨by simp, ?_, by decide, ?_, ?_, by simp, ?_⟩
  · rw [higher_cons (d+2), ite_eq_left (by omega : 2 ≤ d+2)]
    have := higher_le_cons d q
    omega
  all_goals
    rw [excess_cons hd hq, excess_cons (by omega : 0 < d+2) hq]
    omega

private theorem fits_remove_two {q : List ℕ} (hq : Positive q)
    {z u v : ℕ} (hz : z ≤ 2) (huv : u + v ≤ 1) (hTop : z = 2 → v = 0) :
    Fits (2 :: q) q 0 z u v := by
  refine ⟨by simp, by simp [higher_cons], by decide, ?_, ?_, by simp, ?_⟩
  all_goals rw [excess_cons (by decide : 0 < 2) hq]
  · omega
  · omega
  · intro h
    exact hTop (by omega)

private theorem fits_split {d u v : ℕ} {q : List ℕ}
    (hu : 0 < u) (hv : 0 < v) (hq : Positive q) (h : u + v ≤ d+1) :
    Fits ((d+2) :: q) (u :: v :: q) 0 4 0 0 := by
  refine ⟨?_, ?_, by decide, ?_, ?_, by simp, by simp⟩
  · simp only [weight_cons]
    omega
  · rw [higher_cons (d+2), ite_eq_left (by omega : 2 ≤ d+2)]
    exact Nat.add_le_add_right ((higher_le_cons v q).trans (higher_le_cons u (v :: q))) 1
  all_goals
    rw [excess_cons hu (positive_cons.mpr ⟨hv, hq⟩), excess_cons hv hq,
      excess_cons (by omega : 0 < d+2) hq]
    omega

private theorem positive_join {q : List ℕ} (hq : Positive q) (j : Fin q.length) (d δ : ℕ) :
    Positive ((q[j.val] + d + δ) :: q.eraseIdx j.val) := by
  have hp := List.getElem_cons_eraseIdx_perm j.isLt
  obtain ⟨hj, hrest⟩ := positive_cons.mp ((positive_perm hp).mpr hq)
  exact positive_cons.mpr ⟨by omega, hrest⟩

private theorem fits_join {d δ : ℕ} {q : List ℕ} (hq : Positive q) (j : Fin q.length)
    (hδ : δ ≤ 1) :
    Fits ((d+2) :: q) ((q[j.val] + d + δ) :: q.eraseIdx j.val) 0 0 0 0 := by
  have hp := List.getElem_cons_eraseIdx_perm j.isLt
  obtain ⟨hj, hrest⟩ := positive_cons.mp ((positive_perm hp).mpr hq)
  have hw := weight_perm hp
  rw [weight_cons] at hw
  have hD := excess_perm hp
  rw [excess_cons hj hrest] at hD
  have hh := higher_perm hp
  refine ⟨?_, ?_, by decide, ?_, ?_, by simp, by simp⟩
  · simp only [weight_cons]
    omega
  · rw [higher_cons (d+2), ite_eq_left (by omega : 2 ≤ d+2), ← hh]
    exact Nat.add_le_add_right (higher_mono_cons (by omega) _) 1
  all_goals
    rw [excess_cons (by omega : 0 < q[j.val] + d + δ) hrest,
      excess_cons (by omega : 0 < d+2) hq]
    omega

section Recurrence

variable {F : MomentFamily} {J : JacobiMomentJets}

private theorem contribution_lower_one {d : ℕ} {q : List ℕ} (hq : Positive q)
    (ih : InductionHypothesis F J ((d+2) :: q)) :
    Contribution J ((d+2) :: q)
      (fun N a b t => (t - a * (N : ℝ)^2) * F N a b ((d+1) :: q) t) := by
  have hW : 2 ≤ weight ((d+2) :: q) := by simp only [weight_cons]; omega
  have hp : Positive ((d+1) :: q) := positive_cons.mpr ⟨by omega, hq⟩
  have hNt := contribution_of_monomial (-1) hW hp ih
    (fits_lower_one hq (x := 0) (z := 2) (u := 1) (by decide) (by decide) (by decide) (by simp))
  have ht := contribution_of_monomial 1 hW hp ih
    (fits_lower_one hq (x := 1) (z := 0) (u := 0) (by decide) (by decide) (by decide) (by simp))
  apply Contribution.congr (Contribution.add hNt ht)
  intro N a b t
  simp only [pow_one, pow_zero, mul_one, one_mul]
  ring

private theorem contribution_lower_two {d : ℕ} {q : List ℕ} (hd : 0 < d) (hq : Positive q)
    (ih : InductionHypothesis F J ((d+2) :: q)) :
    Contribution J ((d+2) :: q)
      (fun N a b t => (N : ℝ)^2 * (a + b) * F N a b (d :: q) t) := by
  have hW : 2 ≤ weight ((d+2) :: q) := by simp only [weight_cons]; omega
  have hp : Positive (d :: q) := positive_cons.mpr ⟨hd, hq⟩
  have hA := contribution_of_monomial 1 hW hp ih
    (fits_lower_two hd hq (u := 1) (v := 0) (by decide))
  have hB := contribution_of_monomial 1 hW hp ih
    (fits_lower_two hd hq (u := 0) (v := 1) (by decide))
  apply Contribution.congr (Contribution.add hA hB)
  intro N a b t
  simp only [pow_zero, pow_one, one_mul, mul_one]
  ring

private theorem contribution_remove_two {q : List ℕ} (hq : Positive q)
    (ih : InductionHypothesis F J (2 :: q)) :
    Contribution J (2 :: q)
      (fun N a b t => (N : ℝ) * (a + b + N) * F N a b q t) := by
  have hW : 2 ≤ weight (2 :: q) := by simp
  have hA := contribution_of_monomial 1 hW hq ih
    (fits_remove_two hq (z := 1) (u := 1) (v := 0) (by decide) (by decide) (by simp))
  have hB := contribution_of_monomial 1 hW hq ih
    (fits_remove_two hq (z := 1) (u := 0) (v := 1) (by decide) (by decide) (by simp))
  have hN := contribution_of_monomial 1 hW hq ih
    (fits_remove_two hq (z := 2) (u := 0) (v := 0) (by decide) (by decide) (by simp))
  apply Contribution.congr (Contribution.add (Contribution.add hA hB) hN)
  intro N a b t
  simp only [pow_zero, pow_one, one_mul, mul_one]
  ring

private theorem contribution_joins {d : ℕ} {q : List ℕ} (hq : Positive q)
    (ih : InductionHypothesis F J ((d+2) :: q)) :
    Contribution J ((d+2) :: q)
      (fun N a b t => ∑ j : Fin q.length, (q[j.val] : ℝ) *
          (F N a b ((q[j.val] + d + 1) :: q.eraseIdx j.val) t -
           F N a b ((q[j.val] + d) :: q.eraseIdx j.val) t)) := by
  have hW : 2 ≤ weight ((d+2) :: q) := by simp only [weight_cons]; omega
  refine Contribution.sum (s := Finset.univ) fun j _ => ?_
  have hPlus := contribution_of_monomial (q[j.val] : ℝ) hW (positive_join hq j d 1) ih
    (fits_join hq j (δ := 1) (by decide))
  have hMinus := contribution_of_monomial (-(q[j.val] : ℝ)) hW (positive_join hq j d 0) ih
    (fits_join hq j (δ := 0) (by decide))
  apply Contribution.congr (Contribution.add hPlus hMinus)
  intro N a b t
  simp only [pow_zero, mul_one, Nat.add_zero]
  ring

private theorem contribution_splits {d : ℕ} {q : List ℕ} (hq : Positive q)
    (ih : InductionHypothesis F J ((d+2) :: q)) :
    Contribution J ((d+2) :: q)
      (fun N a b t => (N : ℝ)^4 *
        ((∑ i ∈ Finset.Icc 1 d, F N a b (i :: (d+1-i) :: q) t) -
         (∑ i ∈ Finset.Icc 1 (d-1), F N a b (i :: (d-i) :: q) t))) := by
  have hW : 2 ≤ weight ((d+2) :: q) := by simp only [weight_cons]; omega
  have hPlus : Contribution J ((d+2) :: q)
      (fun N a b t => ∑ i ∈ Finset.Icc 1 d, (N : ℝ)^4 * F N a b (i :: (d+1-i) :: q) t) := by
    refine Contribution.sum fun i hi => ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    have hp : Positive (i :: (d+1-i) :: q) :=
      positive_cons.mpr ⟨by omega, positive_cons.mpr ⟨by omega, hq⟩⟩
    have hfit : Fits ((d+2) :: q) (i :: (d+1-i) :: q) 0 4 0 0 :=
      fits_split (by omega) (by omega) hq (by omega)
    simpa only [pow_zero, one_mul, mul_one] using contribution_of_monomial 1 hW hp ih hfit
  have hMinus : Contribution J ((d+2) :: q)
      (fun N a b t => ∑ i ∈ Finset.Icc 1 (d-1), (-(N : ℝ)^4) * F N a b (i :: (d-i) :: q) t) := by
    refine Contribution.sum fun i hi => ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    have hp : Positive (i :: (d-i) :: q) :=
      positive_cons.mpr ⟨by omega, positive_cons.mpr ⟨by omega, hq⟩⟩
    have hfit : Fits ((d+2) :: q) (i :: (d-i) :: q) 0 4 0 0 :=
      fits_split (by omega) (by omega) hq (by omega)
    simpa only [pow_zero, neg_one_mul, mul_one] using
      contribution_of_monomial (-1) hW hp ih hfit
  apply Contribution.congr (Contribution.add hPlus hMinus)
  intro N a b t
  simp only [← Finset.mul_sum]
  ring

private theorem witness_of_contribution {q : List ℕ} {f : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hW : 2 ≤ weight q) (hf : Contribution J q f)
    (hRec : ∀ N a b t, 0 < N → -1 < b → -1 < a → 0 < t →
      t * F N a b q t = f N a b t) :
    HasPolynomialWitness F J q := by
  apply JacobiMonomialExpansion.congr hf
  intro N a b t hN hb ha ht
  rw [← hRec N a b t hN hb ha ht, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ weight q)]

private theorem witness_two {q : List ℕ} (hq : Positive q) (hRec : SecondOrderRule F)
    (ih : InductionHypothesis F J (2 :: q)) :
    HasPolynomialWitness F J (2 :: q) := by
  have hW : 2 ≤ weight (2 :: q) := by simp
  exact witness_of_contribution hW
    (Contribution.add (Contribution.add (contribution_remove_two hq ih)
      (contribution_lower_one (d := 0) hq ih)) (contribution_joins (d := 0) hq ih))
    (hRec q hq)

private theorem witness_higher {d : ℕ} {q : List ℕ} (hd : 0 < d) (hq : Positive q)
    (hRec : HigherOrderRule F) (ih : InductionHypothesis F J ((d+2) :: q)) :
    HasPolynomialWitness F J ((d+2) :: q) := by
  have hW : 2 ≤ weight ((d+2) :: q) := by simp only [weight_cons]; omega
  have h₁ := contribution_lower_two hd hq ih
  have h₂ := contribution_lower_one hq ih
  have h₃ := contribution_splits hq ih
  have h₄ := contribution_joins hq ih
  exact witness_of_contribution hW
    (Contribution.add (Contribution.add (Contribution.add h₁ h₂) h₃) h₄) (hRec d q hd hq)

/-- Weight induction over positive orders, including the stronger top-rank time bound. -/
theorem hasPolynomialWitness_of_recurrence
    (hF : PermutationInvariant F) (hOnes : AllOnesRule F J)
    (hTwo : SecondOrderRule F) (hHigher : HigherOrderRule F)
    (q : List ℕ) (hq : Positive q) :
    HasPolynomialWitness F J q := by
  suffices h : ∀ w r, weight r = w → Positive r → HasPolynomialWitness F J r from
    h (weight q) q rfl hq
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro r hw hr
    by_cases h : ∃ d ∈ r, 2 ≤ d
    · obtain ⟨d, hd, hd₂⟩ := h
      obtain ⟨b, rfl⟩ : ∃ b, d = b+2 := ⟨d-2, by omega⟩
      let s := r.erase (b+2)
      have hp : r.Perm ((b+2) :: s) := List.perm_cons_erase hd
      have hs := (positive_cons.mp ((positive_perm hp).mp hr)).2
      have hws := weight_perm hp
      have hsmall : InductionHypothesis F J ((b+2) :: s) :=
        fun t ht hwt => ih (weight t) (by omega) t rfl ht
      apply witness_perm hF hp
      by_cases hb : b = 0
      · subst b
        exact witness_two hs hTwo hsmall
      · exact witness_higher (d := b) (by omega) hs hHigher hsmall
    · have hr' : r = List.replicate r.length 1 := List.eq_replicate_length.mpr fun d hd => by
        have hpos := hr d hd
        have hlt : ¬ 2 ≤ d := fun hn => h ⟨d, hd, hn⟩
        omega
      rw [hr']
      exact allOnes_witness hOnes r.length

end Recurrence

end SymplecticOrthogonal.JacobiMixedPolynomialInduction
