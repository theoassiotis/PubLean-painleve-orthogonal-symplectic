import ExchangeableArrays.ApplicationStatements
import ExchangeableArrays.HankelMixedTimeCoefficients
import Mathlib.Order.PiLex

/-!
# Indices in the shifted-hook induction

The dependencies in (54)–(57) and (60)–(61) are ordered by highest changed
time, then by the stages of Lemma 4.17. A stage begins with the empty and
size-one hooks at a given second-time exponent and continues with the larger
hooks at the preceding exponent. The associated weight bounds control
clearing powers of the first time and extracting the top rank coefficient.
-/

open Finset
open scoped BigOperators

namespace ExchangeableArrays.HankelHookInduction

noncomputable section

/-- The shifted Hankel coefficient with the given hook size and marked time orders.
Size zero denotes the unshifted determinant. -/
structure Index (d : ℕ) where
  size : ℕ
  times : Fin (d+1) →₀ ℕ

variable {d : ℕ}

abbrev Times (d : ℕ) := Fin (d+1) →₀ ℕ

/-- The sum of the marked orders minus one per mark. -/
def markedRank : Times d →+ ℕ := Finsupp.weight fun j => j.val + 1

theorem markedRank_eq_maxDeriv (α : Times d) : markedRank α = Proposal.maxDeriv α := by
  rw [markedRank, Finsupp.weight_eq_sum, Proposal.maxDeriv]
  apply Finset.sum_congr rfl
  intro j _
  simp [Proposal.order, smul_eq_mul, mul_comm]

@[simp]
theorem markedRank_single (j : Fin (d+1)) (a : ℕ) :
    markedRank (Finsupp.single j a) = (j.val+1)*a := by
  rw [markedRank, Finsupp.weight_single, smul_eq_mul, mul_comm]

theorem markedRank_add_degree (α : Times d) :
    markedRank α + α.degree = Proposal.weightedDegree α := by
  rw [markedRank_eq_maxDeriv, Finsupp.degree_eq_sum, Proposal.maxDeriv,
    Proposal.weightedDegree, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Proposal.order, show j.val + 2 - 1 = j.val + 1 by omega, Nat.add_mul, one_mul]
  omega

/-- The maximal rank degree and derivative order. -/
def Index.rank (i : Index d) : ℕ := i.size + markedRank i.times

/-- The first-time denominator exponent is one below this weight. -/
def Index.weight (i : Index d) : ℕ := i.rank + i.times.degree

theorem Index.weight_eq (i : Index d) :
    i.weight = i.size + Proposal.weightedDegree i.times := by
  rw [Index.weight, Index.rank, add_assoc, markedRank_add_degree]

/-- The paper's second-time stages. At exponent `a`, the empty determinant
and the size-one hook precede the higher hooks at exponent `a-1`. -/
def Index.stage (i : Index d) : ℕ × ℕ :=
  (i.times 0 + if 2 ≤ i.size then 1 else 0, i.size)

private abbrev NatPairEarlier := Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)

private def Index.key (i : Index d) (j : Fin (d+1)) : ℕ × ℕ :=
  if j = 0 then i.stage else (i.times j, 0)

/-- The higher exponents are compared starting from the largest order. -/
def Earlier (x y : Index d) : Prop :=
  Pi.Lex (· > ·) NatPairEarlier x.key y.key

theorem earlier_wellFounded (d : ℕ) : WellFounded (Earlier (d := d)) := by
  let : ∀ _ : Fin (d+1), WellFounded NatPairEarlier :=
    fun _ => Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf
  have h := Pi.Lex.wellFounded (ι := Fin (d+1)) (α := fun _ => ℕ × ℕ)
    (s := fun _ => NatPairEarlier) (· > ·)
  exact InvImage.wf Index.key h

/-- A strict drop at the highest changed marked time (j>0) advances the induction. -/
theorem earlier_of_higher {x y : Index d} (j : Fin (d+1)) (hj : j ≠ 0)
    (hlt : x.times j < y.times j)
    (heq : ∀ a, j < a → x.times a = y.times a) : Earlier x y := by
  refine ⟨j, ?_, ?_⟩
  · intro a ha
    have ha0 : a ≠ 0 := by
      intro hz
      subst a
      exact (not_lt_of_ge (Fin.zero_le j)) ha
    simp [Index.key, ha0, heq a ha]
  · simp only [Index.key, hj, ite_false]
    exact Prod.Lex.left _ _ hlt

/-- If all higher times agree, compare the second-time stage. -/
theorem earlier_of_stage {x y : Index d}
    (heq : ∀ a, a ≠ 0 → x.times a = y.times a)
    (hlt : NatPairEarlier x.stage y.stage) : Earlier x y := by
  refine ⟨0, ?_, ?_⟩
  · intro a ha
    simp [Index.key, ne_of_gt ha, heq a (ne_of_gt ha)]
  · simpa [Index.key] using hlt

/-- Componentwise decrease with a strict change at a higher time is enough for
the higher-time hypothesis of Lemma 4.17, at arbitrary hook size. -/
theorem earlier_of_le_higher {x y : Index d} (hle : x.times ≤ y.times)
    (hex : ∃ j : Fin (d+1), j ≠ 0 ∧ x.times j < y.times j) : Earlier x y := by
  classical
  let S := univ.filter fun j => j ≠ 0 ∧ x.times j < y.times j
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hlt⟩ := hex
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj, hlt⟩⟩
  let j := S.max' hS
  obtain ⟨_, hj, hlt⟩ := mem_filter.mp (Finset.max'_mem S hS)
  apply earlier_of_higher j hj hlt
  intro a ha
  refine (hle a).antisymm ?_
  by_contra! h
  have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) ha)
  have haS : a ∈ S := mem_filter.mpr ⟨mem_univ _, ha0, h⟩
  exact (not_le_of_gt ha) (Finset.le_max' S a haS)

theorem degree_le_markedRank (α : Times d) : α.degree ≤ markedRank α := by
  rw [Finsupp.degree_eq_sum, markedRank, Finsupp.weight_eq_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [smul_eq_mul]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem Index.weight_eq_zero (i : Index d) :
    i.weight = 0 ↔ i.size = 0 ∧ i.times = 0 := by
  constructor
  · intro h
    simp only [Index.weight, Index.rank, Nat.add_eq_zero_iff, Finsupp.degree_eq_zero_iff] at h
    exact ⟨h.1.1, h.2⟩
  · rintro ⟨hsize, htimes⟩
    simp [Index.weight, Index.rank, hsize, htimes]

theorem Index.rank_pos_of_weight_pos (i : Index d) (h : 0 < i.weight) : 0 < i.rank := by
  have := degree_le_markedRank i.times
  unfold Index.weight Index.rank at *
  omega

/-- Rank and parameter degree for the unshifted determinant and for each
positive-size hook divided by the rank. -/
def Index.coefficientDegree (i : Index d) : ℕ := i.rank - min i.size 1

@[simp] theorem Index.coefficientDegree_empty (α : Times d) :
    (Index.mk 0 α).coefficientDegree = markedRank α := by
  simp [Index.coefficientDegree, Index.rank]

theorem Index.coefficientDegree_hook (l : ℕ) (α : Times d) (hl : 0 < l) :
    (Index.mk l α).coefficientDegree = l + markedRank α - 1 := by
  simp [Index.coefficientDegree, Index.rank, Nat.min_eq_right (Nat.succ_le_of_lt hl)]

/-- Bounds for one summand consisting of a monomial times a differentiated
child jet, divided by a power of the first time. -/
structure TermBudget (child target : Index d)
    (pole derivative timeDegree rankDegree parameterDegree : ℕ) : Prop where
  weight : child.weight + pole + derivative ≤ target.weight
  jet : child.rank + derivative ≤ target.rank
  rank : child.coefficientDegree + rankDegree ≤ target.coefficientDegree
  parameter : child.coefficientDegree + parameterDegree ≤ target.coefficientDegree
  time : timeDegree ≤ pole
  top : child.coefficientDegree + rankDegree = target.coefficientDegree →
    target.times.degree + timeDegree ≤ child.times.degree + pole

/-- Clear the denominator of a positive-weight child. The derivative applied to
a child numerator may use one extra time power per differentiation. -/
theorem TermBudget.clear {child target : Index d} {pole derivative t n s : ℕ}
    (h : TermBudget child target pole derivative t n s) (hc : 0 < child.weight) :
    let p := target.weight - (child.weight + pole + derivative)
    p + (child.weight - 1) + pole + derivative = target.weight - 1 ∧
      p + t + (child.weight - 1) + derivative ≤ target.weight - 1 ∧
      (child.coefficientDegree + n = target.coefficientDegree →
        p + t + (child.rank - 1) + derivative ≤ target.rank - 1) := by
  dsimp
  have hw := h.weight
  have ht := h.time
  have hr := child.rank_pos_of_weight_pos hc
  refine ⟨by omega, by omega, ?_⟩
  intro hn
  have htop := h.top hn
  simp only [Index.weight] at *
  omega

/-- Replace the exponent of the second time by a smaller exponent. -/
def lowerSecond (α : Times d) (a : ℕ) : Times d :=
  α.erase 0 + Finsupp.single 0 a

@[simp] theorem lowerSecond_zero (α : Times d) (a : ℕ) :
    lowerSecond α a 0 = a := by simp [lowerSecond]

theorem lowerSecond_ne_zero (α : Times d) (a : ℕ) (j : Fin (d+1)) (hj : j ≠ 0) :
    lowerSecond α a j = α j := by simp [lowerSecond, hj]

theorem lowerSecond_add_single (α : Times d) (a : ℕ) (ha : a ≤ α 0) :
    lowerSecond α a + Finsupp.single 0 (α 0-a) = α := by
  ext j
  by_cases hj : j = 0
  · subst j
    simp [Nat.add_sub_of_le ha]
  · simp [lowerSecond_ne_zero, hj]

theorem lowerSecond_le (α : Times d) (a : ℕ) (ha : a ≤ α 0) :
    lowerSecond α a ≤ α := by
  calc
    _ ≤ lowerSecond α a + Finsupp.single 0 (α 0-a) := le_self_add
    _ = α := lowerSecond_add_single α a ha

private theorem lowerSecond_grades (α : Times d) (a : ℕ) (ha : a ≤ α 0) :
    markedRank α = markedRank (lowerSecond α a) + (α 0-a) ∧
      α.degree = (lowerSecond α a).degree + (α 0-a) := by
  have hr := congrArg markedRank (lowerSecond_add_single α a ha)
  have hd := congrArg Finsupp.degree (lowerSecond_add_single α a ha)
  simp only [map_add, markedRank_single, Fin.val_zero, zero_add, one_mul,
    Finsupp.degree_single] at hr hd
  exact ⟨hr.symm, hd.symm⟩

/-- The term outside the sum in (54) decreases the hook size without changing
any marked exponent. -/
theorem lower54_direct (α : Times d) (l v : ℕ) (hl : 3 ≤ l) (hv : v ≤ 1) :
    Earlier ⟨l-1, α⟩ ⟨l, α⟩ ∧ TermBudget ⟨l-1, α⟩ ⟨l, α⟩ 0 v 0 1 0 := by
  have h₂ : 2 ≤ l-1 := by omega
  have h₃ : 2 ≤ l := by omega
  refine ⟨earlier_of_stage (fun _ _ => rfl) ?_, ?_⟩
  · simpa [NatPairEarlier, Prod.lex_def, Index.stage, h₂, h₃] using
      (show l-1 < l by omega)
  · constructor <;>
      simp (config := { failIfUnchanged := false }) only [Index.weight, Index.rank,
        Index.coefficientDegree_hook,
        (show 0 < l-1 by omega), (show 0 < l by omega)] <;> omega

/-- The terms of (54) involving (Q_1,Q_0,Q_2), and the unchanged vector
multiplying the sum of the marked exponents. -/
theorem lower54_coefficient (α : Times d) (a l b t n s : ℕ)
    (ha : a ≤ α 0) (hl : 3 ≤ l) (hb₁ : 0 < b) (hb₂ : b ≤ 2)
    (ht : t ≤ 1) (hn : n ≤ b) (hs : s ≤ b) :
    Earlier ⟨l-b, lowerSecond α a⟩ ⟨l, α⟩ ∧
      TermBudget ⟨l-b, lowerSecond α a⟩ ⟨l, α⟩ (α 0-a+1) 0 t n s := by
  have h₃ : 2 ≤ l := by omega
  have hp : 0 < l-b := by omega
  obtain ⟨hr, hd⟩ := lowerSecond_grades α a ha
  refine ⟨earlier_of_stage (lowerSecond_ne_zero α a) ?_, ?_⟩
  · simp only [NatPairEarlier, Prod.lex_def, Index.stage, h₃, ite_true, lowerSecond_zero]
    split_ifs <;> omega
  · constructor <;>
      simp (config := { failIfUnchanged := false }) only [Index.weight, Index.rank,
        Index.coefficientDegree_hook, hp,
        (show 0 < l by omega), hr, hd] <;> omega

/-- The guard on a derivative of (X_j) ensures exact subtraction of a mark. -/
theorem subtractMark_add_single (α : Times d) (j : Fin (d+1)) (hj : 0 < α j) :
    α - Finsupp.single j 1 + Finsupp.single j 1 = α :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)

private theorem subtractMark_grades (α : Times d) (j : Fin (d+1)) (hj : 0 < α j) :
    markedRank α = markedRank (α - Finsupp.single j 1) + (j.val+1) ∧
      α.degree = (α - Finsupp.single j 1).degree + 1 := by
  have hr := congrArg markedRank (subtractMark_add_single α j hj)
  have hd := congrArg Finsupp.degree (subtractMark_add_single α j hj)
  simp only [map_add, markedRank_single, mul_one, Finsupp.degree_single] at hr hd
  exact ⟨hr.symm, hd.symm⟩

/-- Terms of (54) that consume a mark and increase the hook size.
The derivative terms admit one less unit of hook growth than the (Q) terms. -/
theorem lower54_delete (α : Times d) (a l g v n : ℕ) (j : Fin (d+1))
    (ha : a ≤ α 0) (hl : 3 ≤ l) (hj : 0 < lowerSecond α a j)
    (hv : g + v ≤ j.val + 1) (hn : g + n ≤ j.val + 1) :
    Earlier ⟨l+g, lowerSecond α a - Finsupp.single j 1⟩ ⟨l, α⟩ ∧
      TermBudget ⟨l+g, lowerSecond α a - Finsupp.single j 1⟩ ⟨l, α⟩
        (α 0-a+1) v 0 n 0 := by
  let β := lowerSecond α a
  let γ := β - Finsupp.single j 1
  obtain ⟨hr, hd⟩ := lowerSecond_grades α a ha
  obtain ⟨hr', hd'⟩ := subtractMark_grades β j hj
  change markedRank α = markedRank β + (α 0-a) at hr
  change α.degree = β.degree + (α 0-a) at hd
  change markedRank β = markedRank γ + (j.val+1) at hr'
  change β.degree = γ.degree + 1 at hd'
  have h₂ : 2 ≤ l+g := by omega
  have h₃ : 2 ≤ l := by omega
  change Earlier ⟨l+g, γ⟩ ⟨l, α⟩ ∧ TermBudget ⟨l+g, γ⟩ ⟨l, α⟩ _ _ _ _ _
  refine ⟨?_, ?_⟩
  · by_cases hj0 : j = 0
    · subst j
      apply earlier_of_stage
      · intro k hk
        simp [γ, β, hk, lowerSecond_ne_zero]
      · have hγ : γ 0 = a-1 := by simp [γ, β]
        have ha' : 0 < a := by simpa using hj
        simp only [NatPairEarlier, Prod.lex_def, Index.stage, h₂, h₃, ite_true, hγ]
        omega
    · apply earlier_of_higher j hj0
      · simpa [γ, β, hj0, lowerSecond_ne_zero] using
          (Nat.sub_lt (by simpa [lowerSecond_ne_zero α a j hj0] using hj) (by decide) :
            α j - 1 < α j)
      · intro k hk
        have hk0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hk)
        simp [γ, β, hk0, lowerSecond_ne_zero, ne_of_gt hk]
  · constructor <;>
      simp (config := { failIfUnchanged := false }) only [Index.weight, Index.rank,
        Index.coefficientDegree_hook,
        (show 0 < l + g by omega), (show 0 < l by omega), hr, hd, hr', hd'] <;> omega

/-- Terms of (54) that move a derivative to a smaller order, including the
adjacent move. The removed coordinate has a positive exponent. -/
theorem lower54_reassign (α : Times d) (a l l' : ℕ) (j k : Fin (d+1))
    (ha : a ≤ α 0) (hl : 3 ≤ l) (hl' : 0 < l') (hkj : k < j)
    (hj : 0 < lowerSecond α a j) (hg : l' + k.val + 1 ≤ l + j.val) :
    Earlier ⟨l', lowerSecond α a - Finsupp.single j 1 + Finsupp.single k 1⟩ ⟨l, α⟩ ∧
      TermBudget ⟨l', lowerSecond α a - Finsupp.single j 1 + Finsupp.single k 1⟩
        ⟨l, α⟩ (α 0-a+1) 0 0 1 0 := by
  let β := lowerSecond α a
  let γ := β - Finsupp.single j 1
  obtain ⟨hr, hd⟩ := lowerSecond_grades α a ha
  obtain ⟨hr', hd'⟩ := subtractMark_grades β j hj
  change markedRank α = markedRank β + (α 0-a) at hr
  change α.degree = β.degree + (α 0-a) at hd
  change markedRank β = markedRank γ + (j.val+1) at hr'
  change β.degree = γ.degree + 1 at hd'
  have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hkj)
  change Earlier ⟨l', γ + Finsupp.single k 1⟩ ⟨l, α⟩ ∧
    TermBudget ⟨l', γ + Finsupp.single k 1⟩ ⟨l, α⟩ _ _ _ _ _
  refine ⟨earlier_of_higher j hj0 ?_ ?_, ?_⟩
  · simpa [γ, β, hj0, lowerSecond_ne_zero, ne_of_gt hkj] using
      (Nat.sub_lt (by simpa [lowerSecond_ne_zero α a j hj0] using hj) (by decide) :
        α j - 1 < α j)
  · intro b hb
    have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hb)
    simp [γ, β, hb0, lowerSecond_ne_zero, ne_of_gt hb,
      ne_of_gt (lt_trans hkj hb)]
  · constructor <;>
      simp (config := { failIfUnchanged := false }) only [Index.weight, Index.rank,
        Index.coefficientDegree_hook, hl',
        (show 0 < l by omega), hr, hd, hr', hd', map_add, markedRank_single, mul_one,
        Finsupp.degree_single] <;> omega

/-- The two initial hook sizes in (55) use derivatives of the unshifted
coefficient with the same exponents. -/
theorem initial55_derivative (α : Times d) (l v : ℕ) (hl₁ : 0 < l) (hl₂ : l ≤ 2)
    (hv : v ≤ l) :
    Earlier ⟨0, α⟩ ⟨l, α⟩ ∧ TermBudget ⟨0, α⟩ ⟨l, α⟩ 0 v 0 (l-1) 0 := by
  refine ⟨earlier_of_stage (fun _ _ => rfl) ?_, ?_⟩
  · simp only [NatPairEarlier, Prod.lex_def, Index.stage]
    split_ifs <;> omega
  · constructor <;> simp (config := { failIfUnchanged := false }) only
      [Index.weight, Index.rank, Index.coefficientDegree_empty, Index.coefficientDegree_hook,
        hl₁, zero_add] <;> omega

/-- The size-two formulas in (55) use the next unshifted second-time coefficient.
This dependency has equal weight and belongs to an earlier stage. -/
theorem initial55_next (α : Times d) :
    Earlier ⟨0, α + Finsupp.single 0 1⟩ ⟨2, α⟩ ∧
      TermBudget ⟨0, α + Finsupp.single 0 1⟩ ⟨2, α⟩ 0 0 0 0 0 := by
  refine ⟨earlier_of_stage (fun j hj => by simp [hj]) ?_, ?_⟩
  · simp [NatPairEarlier, Prod.lex_def, Index.stage]
  · constructor <;> simp (config := { failIfUnchanged := false }) only
      [Index.weight, Index.rank, Index.coefficientDegree_empty, Index.coefficientDegree_hook,
        Finsupp.degree_single, markedRank_single, Fin.val_zero, zero_add, one_mul, map_add,
        (show 0 < (2 : ℕ) by decide)] <;> omega

private theorem mixed61_remaining_add (α β : Times d) (q : Fin (d+1)) (e : ℕ)
    (hβ : β ≤ α) (he : e ≤ (α-β) 0) :
    α - β - Finsupp.single 0 e + (Finsupp.single 0 e + β + Finsupp.single q 1) =
      α + Finsupp.single q 1 := by
  have he' := Finsupp.single_le_iff.mpr he
  rw [← add_assoc, ← add_assoc, tsub_add_cancel_of_le he', tsub_add_cancel_of_le hβ]

/-- The deleted exponents in (60)–(61) are exactly the primary derivative, the
adjacent/top marks, and the derivatives applied to the denominator. -/
theorem mixed61_grades (α β : Times d) (q : Fin (d+1)) (e : ℕ)
    (hβ : β ≤ α) (he : e ≤ (α-β) 0) :
    let γ := α - β - Finsupp.single 0 e
    let σ := α + Finsupp.single q 1
    markedRank σ = markedRank γ + markedRank β + e + q.val + 1 ∧
      σ.degree = γ.degree + (β.degree+1+e) := by
  dsimp
  have hr := congrArg markedRank (mixed61_remaining_add α β q e hβ he)
  have hd := congrArg Finsupp.degree (mixed61_remaining_add α β q e hβ he)
  simp only [map_add, markedRank_single, Fin.val_zero, zero_add, one_mul, mul_one,
    Finsupp.degree_single] at hr hd ⊢
  omega

/-- The positive-depth terms in (60)–(61) have a strict higher-time drop or use
a second-time exponent two below that of the target. At depth zero the
unshifted and size-one coefficients also belong to an earlier stage. -/
theorem mixed61_earlier (α β : Times d) (q : Fin (d+1)) (e l : ℕ)
    (hβ : β ≤ α) (he : e ≤ (α-β) 0) (hl : l ≤ 1 ∨ q ≠ 0 ∨ 0 < β.degree) :
    Earlier ⟨l, α - β - Finsupp.single 0 e⟩ ⟨0, α + Finsupp.single q 1⟩ := by
  let γ := α - β - Finsupp.single 0 e
  let σ := α + Finsupp.single q 1
  have hsum := mixed61_remaining_add α β q e hβ he
  change γ + (Finsupp.single 0 e + β + Finsupp.single q 1) = σ at hsum
  have hle : γ ≤ σ := hsum ▸ le_self_add
  by_cases hex : ∃ j, j ≠ 0 ∧ γ j < σ j
  · exact earlier_of_le_higher hle hex
  · have hEq (j : Fin (d+1)) (hj : j ≠ 0) : γ j = σ j := by
      exact (hle j).antisymm (Nat.le_of_not_gt fun hh => hex ⟨j, hj, hh⟩)
    have hq : q = 0 := by
      by_contra hq
      have hq' := congrArg (fun f : Times d => f q) hsum
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hEq q hq] at hq'
      omega
    have hsum' : γ + Finsupp.single 0 (σ 0 - γ 0) = σ := by
      ext j
      by_cases hj : j = 0
      · subst j
        simp [Nat.add_sub_of_le (hle 0)]
      · simp [hj, hEq j hj]
    have hδ := (mixed61_grades α β q e hβ he).2
    change σ.degree = γ.degree + (β.degree+1+e) at hδ
    have h0 := congrArg Finsupp.degree hsum'
    simp only [map_add, Finsupp.degree_single] at h0
    change Earlier ⟨l, γ⟩ ⟨0, σ⟩
    apply earlier_of_stage hEq
    simp only [NatPairEarlier, Prod.lex_def, Index.stage]
    rcases hl with h | h | h
    · have hl' : ¬ 2 ≤ l := by omega
      simp only [hl', ite_false, add_zero]
      omega
    · exact (h hq).elim
    · split_ifs <;> omega

/-- For positive forcing index, this covers the three normalized terms in
(57): the size-`L+1` terms with rank multiplier (N) or time multiplier (2t),
and the size-`L` term with rank multiplier (N(-N+s+2i-L-1)). -/
theorem mixed61_hook (α β : Times d) (q : Fin (d+1)) (e L l t n s : ℕ)
    (hβ : β ≤ α) (he : e ≤ (α-β) 0)
    (hL : L ≤ q.val + markedRank β) (hl₁ : 0 < l) (hl₂ : l ≤ L+1)
    (hne : q ≠ 0 ∨ 0 < β.degree)
    (ht : t ≤ 1) (hn : l+n ≤ L+2) (hs : l+s ≤ L+2)
    (htn : 0 < t → l+n ≤ L+1) :
    let γ := α - β - Finsupp.single 0 e
    let σ := α + Finsupp.single q 1
    Earlier ⟨l, γ⟩ ⟨0, σ⟩ ∧
      TermBudget ⟨l, γ⟩ ⟨0, σ⟩ (β.degree+1+e) 0 t n s := by
  dsimp
  obtain ⟨hr, hd⟩ := mixed61_grades α β q e hβ he
  refine ⟨mixed61_earlier α β q e l hβ he (Or.inr hne), ?_⟩
  constructor <;> simp (config := { failIfUnchanged := false }) only
    [Index.weight, Index.rank, Index.coefficientDegree_empty, Index.coefficientDegree_hook,
      hl₁, zero_add, hr, hd]
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro h
    by_cases ht' : 0 < t
    · have := htn ht'
      omega
    · omega

/-- For forcing index zero, the three monomials of (56) after division by rank
have exponents from ((sN-t)\partial_t+t). -/
theorem mixed61_zero (α : Times d) (e v t n s : ℕ) (he : e ≤ α 0)
    (hv : v ≤ 1) (ht : t ≤ 1) (hn : n ≤ 1) (hs : s ≤ 1) (htn : 0 < t → n = 0) :
    Earlier ⟨0, α - Finsupp.single 0 e⟩ ⟨0, α + Finsupp.single 0 1⟩ ∧
      TermBudget ⟨0, α - Finsupp.single 0 e⟩ ⟨0, α + Finsupp.single 0 1⟩
        (1+e) v t n s := by
  have hβ : (0 : Times d) ≤ α := fun _ => Nat.zero_le _
  have he' : e ≤ (α-0) 0 := by simpa using he
  obtain ⟨hr, hd⟩ := mixed61_grades α 0 0 e hβ he'
  simp only [tsub_zero, map_zero, Fin.val_zero, add_zero, zero_add] at hr hd
  refine ⟨?_, ?_⟩
  · simpa using mixed61_earlier α 0 0 e 0 hβ he' (Or.inl (by decide))
  · constructor <;> simp (config := { failIfUnchanged := false }) only
      [Index.weight, Index.rank, Index.coefficientDegree_empty, zero_add, hr, hd]
    · omega
    · omega
    · omega
    · omega
    · omega
    · intro h
      by_cases ht' : 0 < t
      · have := htn ht'
        omega
      · omega

/-- The zero-forcing denominator in (60)–(61) clears even when the child is
the unmarked, unshifted coefficient. -/
theorem mixed61_zero_pole_le (α : Times d) (e : ℕ) (he : e ≤ α 0) :
    1+e ≤ (Index.mk 0 (α + Finsupp.single 0 1)).weight - 1 := by
  have hα := Finsupp.le_degree (0 : Fin (d+1)) α
  have hR := degree_le_markedRank α
  simp only [Index.weight, Index.rank, map_add, markedRank_single, Finsupp.degree_single,
    Fin.val_zero, zero_add, one_mul]
  omega

/-- An unmarked empty child is the zeroth jet itself, so differentiating it
does not enlarge its denominator. -/
theorem TermBudget.clear_empty {target : Index d} {pole derivative t n s : ℕ}
    (h : TermBudget ⟨0, 0⟩ target pole derivative t n s)
    (hp : pole ≤ target.weight - 1) (hW : 0 < target.weight) :
    let p := target.weight - 1 - pole
    p + pole = target.weight - 1 ∧ p + t ≤ target.weight - 1 ∧
      (n = target.coefficientDegree → p + t ≤ target.rank - 1) := by
  dsimp
  have ht := h.time
  refine ⟨by omega, by omega, ?_⟩
  intro hn
  have hl := h.top (by simpa [markedRank] using hn)
  have hR := target.rank_pos_of_weight_pos hW
  simp only [Index.weight, map_zero, zero_add] at *
  omega

theorem markedRank_counted (l j : ℕ) (h : ℕ → ℕ) :
    markedRank (hankelCountedExponent l h j) =
      (l+1)*j + ∑ n ∈ Icc 2 (l+2), (n-1)*h n := by
  simp only [hankelCountedExponent, map_add, map_sum, markedRank_single, Fin.val_last]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := mem_Icc.mp hn
  have hlt : n-2 < l+1 := by omega
  simp only [hankelTimeCoordinate, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
  congr 1
  omega

/-- The adjacent letters and the top-time letter in (60)–(61) consume
at least their shift, measured in marked rank, and at least one shift per mark. -/
theorem mixed61_counted_shift (l i j : ℕ) (hj : j ∈ range (i+1))
    (a : HankelAdjacentLetter (l+2) → ℕ)
    (ha : a ∈ (univ : Finset (HankelAdjacentLetter (l+2))).piAntidiag (i-j)) :
    let β := hankelCountedExponent l (hankelAdjacentTimeCount (l+2) a) j
    let g := j*(l+1) + ∑ p : HankelAdjacentLetter (l+2), (p.1.val-2)*a p
    β.degree = i ∧ i ≤ g ∧ g ≤ markedRank β := by
  let h := hankelAdjacentTimeCount (l+2) a
  let u := ∑ p : HankelAdjacentLetter (l+2), (p.1.val-2)*a p
  have h₁ := (mem_piAntidiag.mp ha).1
  have hj' := mem_range.mp hj
  change (hankelCountedExponent l h j).degree = i ∧
    i ≤ j*(l+1)+u ∧ j*(l+1)+u ≤ markedRank (hankelCountedExponent l h j)
  refine ⟨?_, ?_, ?_⟩
  · rw [hankelCountedExponent_degree, sum_hankelAdjacentTimeCount, h₁]
    omega
  · have hu : i-j ≤ u := by
      rw [← h₁]
      apply Finset.sum_le_sum
      intro p _
      have hp := (mem_Icc.mp p.1.property).1
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hj'' : j ≤ j*(l+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · rw [markedRank_counted, Nat.mul_comm j (l+1), Nat.add_le_add_iff_left]
    by_cases hl : l = 0
    · subst l
      have : IsEmpty (HankelAdjacentLetter (0+2)) := ⟨fun p => by
        have hp := mem_Icc.mp p.1.property
        omega⟩
      have hu : u = 0 := Finset.sum_of_isEmpty _
      rw [hu]
      exact Nat.zero_le _
    · have he := hankelAdjacentTranslation_eq_timeCounts (l+2) (by omega) a
      change u = (∑ n ∈ Icc 2 (l+2-1), (n-1)*h n) + (l+2-2)*h (l+2) -
        ∑ n ∈ Icc 3 (l+2-1), hankelAdjacentNegativeAt (l+2) a n at he
      have hI : Icc 2 (l+2) = insert (l+2) (Icc 2 (l+2-1)) := by
        ext n
        simp only [mem_Icc, mem_insert]
        omega
      rw [hI, Finset.sum_insert (by simp only [mem_Icc]; omega)]
      have hend : (l+2-2)*h (l+2) ≤ (l+2-1)*h (l+2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- In (60)–(61) the forcing index can vanish only at depth zero with the
second time selected. All positive forcing indices satisfy the earlier-stage
condition for both hook sizes in (57). -/
theorem mixed61_counted_forcing (l i j : ℕ) (hj : j ∈ range (i+1))
    (a : HankelAdjacentLetter (l+2) → ℕ)
    (ha : a ∈ (univ : Finset (HankelAdjacentLetter (l+2))).piAntidiag (i-j))
    (q : Fin (l+1)) :
    let β := hankelCountedExponent l (hankelAdjacentTimeCount (l+2) a) j
    let L := q.val + j*(l+1) + ∑ p : HankelAdjacentLetter (l+2), (p.1.val-2)*a p
    L ≤ q.val + markedRank β ∧
      (L = 0 ↔ q = 0 ∧ i = 0) ∧ (0 < L → q ≠ 0 ∨ 0 < β.degree) := by
  dsimp
  obtain ⟨hβ, hle, hge⟩ := mixed61_counted_shift l i j hj a ha
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · intro hz
      exact ⟨Fin.ext (by simp only [Fin.val_zero]; omega), by omega⟩
    · rintro ⟨rfl, hi⟩
      have hzero : hankelCountedExponent l (hankelAdjacentTimeCount (l+2) a) j = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
      rw [hzero, map_zero] at hge
      simp only [Fin.val_zero, zero_add]
      omega
  · intro hL
    by_cases hq : q = 0
    · refine Or.inr ?_
      by_contra! h
      rw [hq, Fin.val_zero] at hL
      have hzero : hankelCountedExponent l (hankelAdjacentTimeCount (l+2) a) j = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
      rw [hzero, map_zero] at hge
      omega
    · exact Or.inl hq

end

end ExchangeableArrays.HankelHookInduction
