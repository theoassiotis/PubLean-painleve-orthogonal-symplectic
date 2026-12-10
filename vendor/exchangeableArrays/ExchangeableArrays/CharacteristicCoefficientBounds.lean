module

public import ExchangeableArrays.FiniteCharacteristic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Perm

/-! Bounds for the coefficients in (32). Each used even site consumes at least
two slots. With the odd sites fixed, only the unused budget can supply new labels. -/

public section

open Finset
open scoped BigOperators

namespace ExchangeableArrays

private theorem derivativeOrder_pos_iff {ι : Type*} [DecidableEq ι] {n : ℕ}
    (a : Fin n → ι) (i : ι) : 0 < derivativeOrder a i ↔ i ∈ univ.image a := by
  rw [derivativeOrder, card_pos, fiber_nonempty_iff_mem_image]

private theorem oddDerivativeSites_subset_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (a : Fin n → ι) : oddDerivativeSites a ⊆ univ.image a := by
  intro i hi
  have hOdd := (mem_filter.mp hi).2
  exact (derivativeOrder_pos_iff a i).mp (by omega)

private theorem card_evenSites_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (a : Fin n → ι) :
    ((univ.image a) \ oddDerivativeSites a).card ≤ (n - (oddDerivativeSites a).card) / 2 := by
  let S := oddDerivativeSites a
  let B := (univ.image a) \ S
  have hCount (T : Finset ι) : (∑ i, if i ∈ T then 1 else 0) = T.card := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  have hOrders : ∑ i, ((if i ∈ S then 1 else 0) + 2 * (if i ∈ B then 1 else 0)) ≤ n := by
    refine (sum_le_sum fun i _ => ?_).trans_eq (sum_derivativeOrder a)
    by_cases hi : i ∈ S
    · have hOdd := (mem_filter.mp hi).2
      have hiB : i ∉ B := fun h => (mem_sdiff.mp h).2 hi
      simp only [ite_eq_left hi, ite_eq_right hiB]
      omega
    · by_cases hiB : i ∈ B
      · have hiImage := (mem_sdiff.mp hiB).1
        have hpos := (derivativeOrder_pos_iff a i).mpr hiImage
        have hEven : derivativeOrder a i % 2 ≠ 1 := fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩)
        simp only [ite_eq_right hi, ite_eq_left hiB]
        omega
      · simp [hi, hiB]
  rw [sum_add_distrib, ← mul_sum, hCount, hCount] at hOrders
  change B.card ≤ (n - S.card) / 2
  omega

private theorem card_assignments_le {N n : ℕ} (S : Finset (Fin N)) (hN : 0 < N) :
    let k := (n - S.card) / 2
    (derivativeAssignmentsWithOddSites n S).card ≤
      (k + 1) * (S.card + k) ^ n * N ^ k := by
  intro k
  let F (B : Finset (Fin N)) := Fintype.piFinset fun _ : Fin n => S ∪ B
  let G (j : ℕ) := ((univ : Finset (Fin N)).powersetCard j).biUnion F
  have hSub : derivativeAssignmentsWithOddSites n S ⊆ (range (k + 1)).biUnion G := by
    intro a ha
    have hOdd := (mem_filter.mp ha).2
    let B := univ.image a \ S
    have hB : B.card ≤ k := by simpa [B, k, hOdd] using card_evenSites_le a
    apply mem_biUnion.mpr
    refine ⟨B.card, mem_range.mpr (Nat.lt_succ_of_le hB), mem_biUnion.mpr ?_⟩
    refine ⟨B, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    by_cases hi : a i ∈ S
    · exact mem_union_left _ hi
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem a (mem_univ i), hi⟩)
  have hG (j : ℕ) (hj : j ≤ k) : (G j).card ≤ (S.card + k) ^ n * N ^ k := by
    calc
      _ ≤ ∑ B ∈ (univ : Finset (Fin N)).powersetCard j, (F B).card := card_biUnion_le
      _ ≤ ∑ _B ∈ (univ : Finset (Fin N)).powersetCard j, (S.card + k) ^ n := by
        refine sum_le_sum fun B hB => ?_
        dsimp only [F]
        rw [Fintype.card_piFinset_const]
        exact Nat.pow_le_pow_left ((card_union_le _ _).trans
          (Nat.add_le_add_left ((mem_powersetCard.mp hB).2.trans_le hj) _)) _
      _ = N.choose j * (S.card + k) ^ n := by simp
      _ ≤ (S.card + k) ^ n * N ^ k := by
        rw [Nat.mul_comm (N.choose j)]
        exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow N j).trans
          (Nat.pow_le_pow_right hN hj))
  calc
    _ ≤ ((range (k + 1)).biUnion G).card := card_le_card hSub
    _ ≤ ∑ j ∈ range (k + 1), (G j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range (k + 1), (S.card + k) ^ n * N ^ k :=
      sum_le_sum fun j hj => hG j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp [Nat.mul_assoc]

/-- The coefficient of order `l` grows by at most `(n-l)/2` powers of the rank. -/
theorem abs_characteristicCoefficient_le (N n l : ℕ) (hN : 0 < N) (hl : l ≤ N) :
    let k := (n - l) / 2
    |characteristicCoefficient N n l| ≤
      ((k + 1 : ℕ) : ℝ) * (l + k : ℕ) ^ n * (N : ℝ) ^ k := by
  intro k
  let S := univ.filter fun i : Fin N => i.val < l
  have hS : S.card = l := Fin.card_filter_val_lt.trans (min_eq_right hl)
  have hBound := card_assignments_le (n := n) S hN
  dsimp only at hBound
  rw [hS] at hBound
  rw [characteristicCoefficient_eq_of_card N n l hS, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, Nat.abs_cast]
  exact_mod_cast hBound

private theorem oddDerivativeSites_of_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {a : Fin n → ι} (ha : Function.Injective a) :
    oddDerivativeSites a = univ.image a := by
  refine subset_antisymm (oddDerivativeSites_subset_image a) ?_
  intro i hi
  obtain ⟨j, -, rfl⟩ := mem_image.mp hi
  have hfilter : (univ.filter (fun k => a k = a j)) = {j} := by
    ext k
    rw [Finset.mem_filter, mem_singleton]
    exact ⟨fun h => ha h.2, fun h => ⟨mem_univ _, congrArg a h⟩⟩
  apply mem_filter.mpr
  exact ⟨mem_univ _, by simp [derivativeOrder, hfilter]⟩

private theorem card_assignments_eq_factorial {N n : ℕ} {S : Finset (Fin N)} (hS : S.card = n) :
    (derivativeAssignmentsWithOddSites n S).card = n.factorial := by
  let A := derivativeAssignmentsWithOddSites n S
  have hImage (a : A) : univ.image a.val = S := by
    have ha := (mem_filter.mp a.property).2
    have hle := card_evenSites_le a.val
    rw [ha, hS, Nat.sub_self, Nat.zero_div] at hle
    exact subset_antisymm (by simpa [tsub_eq_zero_iff_le, card_eq_zero, sdiff_eq_empty_iff_subset]
      using hle) (ha ▸ oddDerivativeSites_subset_image a.val)
  have hInj (a : A) : Function.Injective a.val := by
    have hc : (univ.image a.val).card = (univ : Finset (Fin n)).card := by
      rw [hImage, hS]; simp
    simpa [Set.InjOn, Function.Injective] using card_image_iff.mp hc
  let lift (a : A) (j : Fin n) : S :=
    ⟨a.val j, hImage a ▸ mem_image_of_mem a.val (mem_univ j)⟩
  let toEquiv (a : A) : Fin n ≃ S := Equiv.ofBijective (lift a) ⟨
    fun _ _ h => hInj a (congrArg Subtype.val h), fun i => by
      have hi : i.val ∈ univ.image a.val := by rw [hImage]; exact i.property
      obtain ⟨j, -, hj⟩ := mem_image.mp hi
      exact ⟨j, Subtype.ext hj⟩⟩
  let fromEquiv (e : Fin n ≃ S) : A := ⟨Subtype.val ∘ e, by
    apply mem_filter.mpr
    refine ⟨mem_univ _, (oddDerivativeSites_of_injective (Subtype.val_injective.comp e.injective)).trans ?_⟩
    ext i
    constructor
    · rintro hi
      obtain ⟨j, -, rfl⟩ := mem_image.mp hi
      exact (e j).property
    · intro hi
      exact mem_image.mpr ⟨e.symm ⟨i, hi⟩, mem_univ _, by simp⟩⟩
  let e : A ≃ (Fin n ≃ S) := ⟨toEquiv, fromEquiv, fun a => Subtype.ext rfl,
    fun u => Equiv.ext (fun _ => Subtype.ext rfl)⟩
  have eS : Fin n ≃ S := Fintype.equivOfCardEq (by simpa using hS.symm)
  calc
    A.card = Fintype.card A := by simp
    _ = Fintype.card (Fin n ≃ S) := Fintype.card_congr e
    _ = n.factorial := by rw [Fintype.card_equiv eS, Fintype.card_fin]

/-- At order `n` the assignments are precisely the bijections to the chosen sites. -/
theorem characteristicCoefficient_top (N n : ℕ) (hn : n ≤ N) :
    characteristicCoefficient N n n = (-1 : ℝ) ^ n * (n.factorial : ℝ) := by
  let S := univ.filter fun i : Fin N => i.val < n
  have hS : S.card = n := Fin.card_filter_val_lt.trans (min_eq_right hn)
  rw [characteristicCoefficient_eq_of_card N n n hS, card_assignments_eq_factorial hS,
    show (n + n) / 2 = n by omega]

/-- The lower-order coefficient is zero unless the two orders have the same parity. -/
theorem characteristicCoefficient_eq_zero_of_parity (N n l : ℕ) (h : l % 2 ≠ n % 2) :
    characteristicCoefficient N n l = 0 := by
  by_cases hl : l ≤ N
  · let S := univ.filter fun i : Fin N => i.val < l
    have hS : S.card = l := Fin.card_filter_val_lt.trans (min_eq_right hl)
    have hempty : derivativeAssignmentsWithOddSites n S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hOdd := (mem_filter.mp ha).2
      apply h
      have hParity := oddDerivativeSites_card_parity a
      rwa [hOdd, hS] at hParity
    simp [characteristicCoefficient_eq_of_card N n l hS, hempty]
  · simp [characteristicCoefficient, hl]

end ExchangeableArrays
