import BaileyKeating.Constraints

/-!
# Correspondence with Definition 4.1(4)

The paper presents constraints in lower/reflected-upper pairs and a middle
equation for odd `k`. Here we justify the uniform encoding in `Balanced`.
-/

namespace BaileyKeating

open Finset

/-- The upper half of the reduced diamond, in the paper's reflected order. -/
def upperHalf (m : ℕ) (y : Grid) : Grid := fun r j =>
  if r < m then y (mirror m r) j else 0

theorem rowSum_upper {m N : ℕ} {y : Grid} (h : ReducedPattern m N y)
    {t : ℕ} (ht : t ≤ m) :
    rowSum (upperHalf m y) t = rowSum y (2 * m - t) := by
  by_cases hz : t = 0
  · subst t
    rw [rowSum_zero]
    symm
    apply sum_eq_zero
    intro j _
    have hc : ¬ FreeCell m (2 * m - 0 - 1) j := by unfold FreeCell; omega
    simp only [h.padding _ _ hc, Nat.cast_zero]
  · have hr : t - 1 < m := by omega
    have hm : mirror m (t - 1) = 2 * m - t - 1 := by unfold mirror; omega
    unfold rowSum
    simp only [upperHalf, if_pos hr, hm]
    apply sum_subset (range_mono (by omega))
    intro j hj hjn
    have hj' := mem_range.mp hj
    have hjn' : (t + 1) / 2 ≤ j := by simpa only [mem_range, not_lt] using hjn
    have hc : ¬ FreeCell m (2 * m - t - 1) j := by unfold FreeCell; omega
    simp only [h.padding _ _ hc, Nat.cast_zero]

theorem weight_upper {m N : ℕ} {y : Grid} (h : ReducedPattern m N y)
    {j : ℕ} (hj : 1 ≤ j) (hb : 2 * j ≤ m) :
    weight (upperHalf m y) j = weight y (m + 1 - j) := by
  unfold weight
  rw [rowSum_upper h hb, rowSum_upper h (by omega), rowSum_upper h (by omega)]
  have e₁ : 2 * m - 2 * j = 2 * (m + 1 - j) - 2 := by omega
  have e₂ : 2 * m - (2 * j - 1) = 2 * (m + 1 - j) - 1 := by omega
  have e₃ : 2 * m - (2 * j - 2) = 2 * (m + 1 - j) := by omega
  rw [e₁, e₂, e₃]
  ring

theorem block_upper {m N : ℕ} {y : Grid} (h : ReducedPattern m N y)
    {a β : ℕ} (hb : 2 * (a + β) ≤ m) :
    block (upperHalf m y) a β = block y (m - (a + β)) β := by
  unfold block
  rw [← sum_range_reflect (fun t => weight y (m - (a + β) + t + 1)) β]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_range.mp ht
  rw [weight_upper h (by omega) (by omega)]
  congr 1
  omega

def Equation (x : Grid) (β i : ℕ) : Prop :=
  block x (2 * i * β) β = block x ((2 * i + 1) * β) β

/-- Reflection reverses a pair of adjacent weight blocks and swaps its sides. -/
theorem equation_upper {k β N i e : ℕ} {y : Grid}
    (h : ReducedPattern (2 * (k * β)) N y)
    (he : i + e + 1 = k) (hi : 2 * i + 2 ≤ k) :
    Equation (upperHalf (2 * (k * β)) y) β i ↔ Equation y β e := by
  have hb : 2 * (((2 * i + 1) * β) + β) ≤ 2 * (k * β) := by
    have hh := Nat.mul_le_mul_right β hi
    simp only [Nat.add_mul, Nat.mul_assoc] at *
    omega
  have ha : 2 * (2 * i * β + β) ≤ 2 * (k * β) := by
    simp only [Nat.add_mul] at hb
    omega
  have he' := congrArg (fun n : ℕ => n * β) he
  simp only [Nat.add_mul] at he'
  have e₁ : 2 * (k * β) - (2 * i * β + β) = (2 * e + 1) * β := by
    simp only [Nat.add_mul, Nat.mul_assoc] at *
    omega
  have e₂ : 2 * (k * β) - ((2 * i + 1) * β + β) = 2 * e * β := by
    simp only [Nat.add_mul, Nat.mul_assoc] at *
    omega
  unfold Equation
  rw [block_upper h ha, block_upper h hb, e₁, e₂]
  exact eq_comm

/-- The paired constraints (16), (17) when `k = 2n`. -/
def PrintedEven (n β : ℕ) (y : Grid) : Prop :=
  Balanced n β y ∧ Balanced n β (upperHalf (2 * ((2 * n) * β)) y)

/-- The paired constraints and central equation (18) when `k = 2n+1`. -/
def PrintedOdd (n β : ℕ) (y : Grid) : Prop :=
  Balanced n β y ∧ Balanced n β (upperHalf (2 * ((2 * n + 1) * β)) y) ∧
    block y (2 * n * β) β = block (upperHalf (2 * ((2 * n + 1) * β)) y) (2 * n * β) β

theorem balanced_even_iff {n β N : ℕ} {y : Grid}
    (h : ReducedPattern (2 * ((2 * n) * β)) N y) :
    Balanced (2 * n) β y ↔ PrintedEven n β y := by
  constructor
  · intro hy
    constructor
    · intro i hi
      exact hy i (by omega)
    · intro i hi
      exact (equation_upper h (e := 2 * n - 1 - i) (by omega) (by omega)).mpr
        (hy _ (by omega))
  · rintro ⟨hl, hu⟩ i hi
    by_cases hil : i < n
    · exact hl i hil
    · exact (equation_upper h (i := 2 * n - 1 - i) (e := i) (by omega) (by omega)).mp
        (hu _ (by omega))

theorem balanced_odd_iff {n β N : ℕ} {y : Grid}
    (h : ReducedPattern (2 * ((2 * n + 1) * β)) N y) :
    Balanced (2 * n + 1) β y ↔ PrintedOdd n β y := by
  have hm : 2 * (2 * n * β + β) ≤ 2 * ((2 * n + 1) * β) := by
    simp only [Nat.add_mul]
    omega
  have he : 2 * ((2 * n + 1) * β) - (2 * n * β + β) = (2 * n + 1) * β := by
    simp only [Nat.add_mul]
    omega
  have hc : block (upperHalf (2 * ((2 * n + 1) * β)) y) (2 * n * β) β =
      block y ((2 * n + 1) * β) β := by rw [block_upper h hm, he]
  constructor
  · intro hy
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact hy i (by omega)
    · intro i hi
      exact (equation_upper h (e := 2 * n - i) (by omega) (by omega)).mpr
        (hy _ (by omega))
    · rw [hc]
      exact hy n (by omega)
  · rintro ⟨hl, hu, hc'⟩ i hi
    by_cases hil : i < n
    · exact hl i hil
    · by_cases hie : i = n
      · subst i
        rw [hc] at hc'
        exact hc'
      · exact (equation_upper h (i := 2 * n - i) (e := i) (by omega) (by omega)).mp
          (hu _ (by omega))

/-- Definition 4.1(4) in its printed parity-dependent presentation. -/
theorem balanced_printed_iff {k β N : ℕ} {y : Grid}
    (h : ReducedPattern (2 * (k * β)) N y) :
    Balanced k β y ↔
      if k % 2 = 0 then PrintedEven (k / 2) β y else PrintedOdd (k / 2) β y := by
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]
    have he : k = 2 * (k / 2) := by omega
    have h' : ReducedPattern (2 * ((2 * (k / 2)) * β)) N y := by rw [← he]; exact h
    conv_lhs => rw [he]
    exact balanced_even_iff h'
  · rw [if_neg hk]
    have he : k = 2 * (k / 2) + 1 := by omega
    have h' : ReducedPattern (2 * ((2 * (k / 2) + 1) * β)) N y := by rw [← he]; exact h
    conv_lhs => rw [he]
    exact balanced_odd_iff h'

end BaileyKeating
