module

public import SineBetaBKT.FangSelbergTrace

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators

namespace SineBetaBKT.Fang

/-- Elementary symmetric polynomial on a specified finite set of indices. -/
def elementaryOn {α : Type*} (s : Finset α) (r : ℕ) (z : α → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard r, ∏ i ∈ t, z i

@[simp] lemma elementaryOn_zero {α : Type*} (s : Finset α) (z : α → ℝ) :
    elementaryOn s 0 z = 1 := by simp [elementaryOn]

@[simp] lemma elementaryOn_empty_succ {α : Type*} (r : ℕ) (z : α → ℝ) :
    elementaryOn ∅ (r+1) z = 0 := by
  have h : (∅ : Finset α).powersetCard (r+1) = ∅ := by simp
  simp [elementaryOn, h]

lemma elementaryOn_insert_succ {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α) (ha : a ∉ s) (r : ℕ) (z : α → ℝ) :
    elementaryOn (insert a s) (r+1) z =
      elementaryOn s (r+1) z + z a * elementaryOn s r z := by
  unfold elementaryOn
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.prod_insert
      exact fun hat => ha ((Finset.mem_powersetCard.mp ht).1 hat)
    · intro t ht u hu htu
      have hat : a ∉ t := fun hat => ha ((Finset.mem_powersetCard.mp ht).1 hat)
      have hau : a ∉ u := fun hau => ha ((Finset.mem_powersetCard.mp hu).1 hau)
      simpa [Finset.erase_insert hat, Finset.erase_insert hau] using
        congrArg (fun v : Finset α => v.erase a) htu
  · apply Finset.disjoint_left.mpr
    intro t ht hit
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hit
    exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))

/-- Omitting an index from the universe in an elementary symmetric polynomial. -/
def omittedElementary {n : ℕ} (r : ℕ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  elementaryOn (Finset.univ.erase i) r z

/-- Omitting two indices; the definition also applies to equal indices. -/
def twiceOmittedElementary {n : ℕ} (r : ℕ) (z : Fin n → ℝ) (i j : Fin n) : ℝ :=
  elementaryOn ((Finset.univ.erase i).erase j) r z

lemma elementaryOn_univ {n : ℕ} (r : ℕ) (z : Fin n → ℝ) :
    elementaryOn Finset.univ r z = elementary r z := rfl

lemma elementary_split_omit {n : ℕ} (r : ℕ) (z : Fin n → ℝ) (i : Fin n) :
    elementary (r+1) z = omittedElementary (r+1) z i +
      z i * omittedElementary r z i := by
  simpa [omittedElementary, elementaryOn_univ] using
    elementaryOn_insert_succ (Finset.univ.erase i) i (Finset.notMem_erase i Finset.univ) r z

/-- Counting each degree-`r` monomial once for every omitted index. -/
lemma sum_erase_elementaryOn {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) (z : α → ℝ) :
    (∑ i ∈ s, elementaryOn (s.erase i) r z) =
      ((s.card : ℝ) - r) * elementaryOn s r z := by
  induction s using Finset.induction_on generalizing r with
  | empty => cases r <;> simp
  | @insert a s ha ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have hrec : (∑ i ∈ s, elementaryOn ((insert a s).erase i) (r+1) z) =
          (∑ i ∈ s, elementaryOn (s.erase i) (r+1) z) +
          z a * ∑ i ∈ s, elementaryOn (s.erase i) r z := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.erase_insert_of_ne (show a ≠ i from fun h => ha (h.symm ▸ hi))]
        exact elementaryOn_insert_succ (s.erase i) a (fun h => ha (Finset.mem_of_mem_erase h)) r z
      rw [hrec, ih, ih, elementaryOn_insert_succ s a ha, Finset.card_insert_of_notMem ha]
      push_cast
      ring

/-- Counting each degree-`r+1` monomial once for each of its factors. -/
lemma sum_mul_erase_elementaryOn {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) (z : α → ℝ) :
    (∑ i ∈ s, z i * elementaryOn (s.erase i) r z) =
      ((r : ℝ)+1) * elementaryOn s (r+1) z := by
  induction s using Finset.induction_on generalizing r with
  | empty => simp
  | @insert a s ha ih =>
    cases r with
    | zero =>
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      simp only [elementaryOn_zero, mul_one, Nat.cast_zero, zero_add, one_mul]
      rw [elementaryOn_insert_succ s a ha 0 z, elementaryOn_zero]
      have hh := ih 0
      simp only [elementaryOn_zero, mul_one, Nat.cast_zero, zero_add, one_mul] at hh
      rw [hh]
      ring
    | succ r =>
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have hrec : (∑ i ∈ s, z i * elementaryOn ((insert a s).erase i) (r+1) z) =
          (∑ i ∈ s, z i * elementaryOn (s.erase i) (r+1) z) +
          z a * ∑ i ∈ s, z i * elementaryOn (s.erase i) r z := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.erase_insert_of_ne (show a ≠ i from fun h => ha (h.symm ▸ hi)),
          elementaryOn_insert_succ (s.erase i) a (fun h => ha (Finset.mem_of_mem_erase h))]
        ring
      rw [hrec, ih, ih, elementaryOn_insert_succ s a ha (r+1) z]
      push_cast
      ring

lemma sum_omittedElementary {n : ℕ} (r : ℕ) (z : Fin n → ℝ) :
    (∑ i, omittedElementary r z i) = ((n : ℝ)-r) * elementary r z := by
  simpa [omittedElementary, elementaryOn_univ] using
    sum_erase_elementaryOn (Finset.univ : Finset (Fin n)) r z

lemma sum_mul_omittedElementary {n : ℕ} (r : ℕ) (z : Fin n → ℝ) :
    (∑ i, z i * omittedElementary r z i) = ((r : ℝ)+1) * elementary (r+1) z := by
  simpa [omittedElementary, elementaryOn_univ] using
    sum_mul_erase_elementaryOn (Finset.univ : Finset (Fin n)) r z

/-- The square-weighted omitted polynomial is the only correction to
multiplication of an elementary symmetric polynomial by its first power sum. -/
lemma sum_sq_mul_omittedElementary {n : ℕ} (r : ℕ) (z : Fin n → ℝ) :
    (∑ i, z i ^ 2 * omittedElementary r z i) =
      elementary 1 z * elementary (r+1) z - ((r : ℝ)+2) * elementary (r+2) z := by
  have hsum : elementary 1 z * elementary (r+1) z =
      (∑ i, z i * omittedElementary (r+1) z i) +
      ∑ i, z i ^ 2 * omittedElementary r z i := by
    rw [elementary_one, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [elementary_split_omit r z i]
    ring
  rw [sum_mul_omittedElementary] at hsum
  push_cast at hsum
  linarith

/-- The centered diffusion polynomial in Fang's integration-by-parts formula. -/
lemma sum_centeredDiffusion_omittedElementary {n : ℕ} (r : ℕ) (z : Fin n → ℝ) :
    (∑ i, (1/4-z i ^ 2) * omittedElementary r z i) =
      ((n : ℝ)-r)/4 * elementary r z -
      elementary 1 z * elementary (r+1) z + ((r : ℝ)+2) * elementary (r+2) z := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_omittedElementary, sum_sq_mul_omittedElementary]
  ring

/-- The two omissions commute. -/
lemma twiceOmittedElementary_comm {n : ℕ} (r : ℕ) (z : Fin n → ℝ) (i j : Fin n) :
    twiceOmittedElementary r z i j = twiceOmittedElementary r z j i := by
  unfold twiceOmittedElementary
  rw [Finset.erase_right_comm]

lemma sum_sum_erase_elementaryOn {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) (z : α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, elementaryOn ((s.erase i).erase j) r z) =
      ((s.card : ℝ)-r-1) * ((s.card : ℝ)-r) * elementaryOn s r z := by
  simp_rw [sum_erase_elementaryOn]
  have hh : (∑ i ∈ s, ((↑(s.erase i).card : ℝ)-r) * elementaryOn (s.erase i) r z) =
      ((s.card : ℝ)-r-1) * ∑ i ∈ s, elementaryOn (s.erase i) r z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.one_le_card.mpr ⟨i, hi⟩)]
    push_cast
    ring
  rw [hh, sum_erase_elementaryOn]
  ring

lemma sum_sum_mul_erase_elementaryOn {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) (z : α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, z i * z j * elementaryOn ((s.erase i).erase j) r z) =
      ((r : ℝ)+1) * ((r : ℝ)+2) * elementaryOn s (r+2) z := by
  have hh : (∑ i ∈ s, ∑ j ∈ s.erase i, z i * z j * elementaryOn ((s.erase i).erase j) r z) =
      ((r : ℝ)+1) * ∑ i ∈ s, z i * elementaryOn (s.erase i) (r+1) z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_mul_erase_elementaryOn]
    ring
  rw [hh, sum_mul_erase_elementaryOn]
  push_cast
  ring

lemma sum_sum_add_mul_erase_elementaryOn {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) (z : α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, (z i+z j) * elementaryOn ((s.erase i).erase j) r z) =
      2 * ((r : ℝ)+1) * ((s.card : ℝ)-r-1) * elementaryOn s (r+1) z := by
  have hh : (∑ i ∈ s, ∑ j ∈ s.erase i, (z i+z j) * elementaryOn ((s.erase i).erase j) r z) =
      ((s.card : ℝ)-r-1) * (∑ i ∈ s, z i * elementaryOn (s.erase i) r z) +
      ((r : ℝ)+1) * ∑ i ∈ s, elementaryOn (s.erase i) (r+1) z := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_erase_elementaryOn,
      sum_mul_erase_elementaryOn,
      Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.one_le_card.mpr ⟨i, hi⟩)]
    push_cast
    ring
  rw [hh, sum_mul_erase_elementaryOn, sum_erase_elementaryOn]
  push_cast
  ring

/-- A symmetric sum over distinct ordered pairs is twice its increasing-pair sum. -/
lemma sum_erase_symmetric_eq_twice {α : Type*} [LinearOrder α]
    (s : Finset α) (f : α → α → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) =
      2 * ∑ i ∈ s, ∑ j ∈ s with i < j, f i j := by
  have hh : (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) =
      (∑ i ∈ s, ∑ j ∈ s with i < j, f i j) +
      ∑ i ∈ s, ∑ j ∈ s with j < i, f i j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.filter_ne' s i, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.ne', not_lt_of_gt hij]
    · subst j; simp
    · simp [hij, hij.ne, not_lt_of_gt hij]
  have hswap : (∑ i ∈ s, ∑ j ∈ s with j < i, f i j) =
      ∑ i ∈ s, ∑ j ∈ s with i < j, f i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hf j i]
  rw [hh, hswap]
  ring

lemma sum_pairs_twiceOmittedElementary {n : ℕ} (r : ℕ) (z : Fin n → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ with i < j, twiceOmittedElementary r z i j) =
      ((n : ℝ)-r-1) * ((n : ℝ)-r)/2 * elementary r z := by
  have hc := sum_sum_erase_elementaryOn (Finset.univ : Finset (Fin n)) r z
  have hs := sum_erase_symmetric_eq_twice (Finset.univ : Finset (Fin n))
    (twiceOmittedElementary r z) (twiceOmittedElementary_comm r z)
  simp only [Finset.card_univ, Fintype.card_fin,
    elementaryOn_univ] at hc
  simp only [twiceOmittedElementary] at hs ⊢
  linarith

lemma sum_pairs_mul_twiceOmittedElementary {n : ℕ} (r : ℕ) (z : Fin n → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ with i < j, z i * z j * twiceOmittedElementary r z i j) =
      ((r : ℝ)+1) * ((r : ℝ)+2)/2 * elementary (r+2) z := by
  have hc := sum_sum_mul_erase_elementaryOn (Finset.univ : Finset (Fin n)) r z
  have hs := sum_erase_symmetric_eq_twice (Finset.univ : Finset (Fin n))
    (fun i j => z i * z j * twiceOmittedElementary r z i j) (by
      intro i j
      rw [twiceOmittedElementary_comm r z i j]
      ring)
  simp only [elementaryOn_univ] at hc
  simp only [twiceOmittedElementary] at hs ⊢
  linarith

lemma sum_pairs_add_mul_twiceOmittedElementary {n : ℕ} (r : ℕ) (z : Fin n → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ with i < j, (z i+z j) * twiceOmittedElementary r z i j) =
      ((r : ℝ)+1) * ((n : ℝ)-r-1) * elementary (r+1) z := by
  have hc := sum_sum_add_mul_erase_elementaryOn (Finset.univ : Finset (Fin n)) r z
  have hs := sum_erase_symmetric_eq_twice (Finset.univ : Finset (Fin n))
    (fun i j => (z i+z j) * twiceOmittedElementary r z i j) (by
      intro i j
      rw [twiceOmittedElementary_comm r z i j]
      ring)
  simp only [Finset.card_univ, Fintype.card_fin,
    elementaryOn_univ] at hc
  simp only [twiceOmittedElementary] at hs ⊢
  linarith

/-- The polynomial obtained by symmetrizing the pair interaction, in degrees
at least two. The successor indexing avoids truncated subtraction. -/
lemma sum_pairs_centeredInteraction_succ_succ {n : ℕ} (r : ℕ) (z : Fin n → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ with i < j,
      (-(z i+z j) * twiceOmittedElementary (r+1) z i j -
        (1/4+z i*z j) * twiceOmittedElementary r z i j)) =
      -((r : ℝ)+2) * (2*n-r-3)/2 * elementary (r+2) z -
        ((n : ℝ)-r)*((n : ℝ)-r-1)/8 * elementary r z := by
  simp_rw [add_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [sum_pairs_add_mul_twiceOmittedElementary,
    sum_pairs_twiceOmittedElementary, sum_pairs_mul_twiceOmittedElementary]
  push_cast
  ring

/-- In degree one the second omitted term is zero by convention. -/
lemma sum_pairs_centeredInteraction_one {n : ℕ} (z : Fin n → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ with i < j,
      -(z i+z j) * twiceOmittedElementary 0 z i j) =
      -((n : ℝ)-1) * elementary 1 z := by
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  rw [sum_pairs_add_mul_twiceOmittedElementary]
  norm_num

lemma omittedElementary_split_twice {n : ℕ} (r : ℕ) (z : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    omittedElementary (r+1) z i = twiceOmittedElementary (r+1) z i j +
      z j * twiceOmittedElementary r z i j := by
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  simpa [omittedElementary, twiceOmittedElementary, Finset.insert_erase hj] using
    elementaryOn_insert_succ ((Finset.univ.erase i).erase j) j
      (Finset.notMem_erase j _) r z

/-- Symmetrizing the centered pair drift cancels its apparent denominator. -/
lemma centered_pair_numerator_succ {n : ℕ} (r : ℕ) (z : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    (1/4-z i^2)*omittedElementary (r+1) z i -
      (1/4-z j^2)*omittedElementary (r+1) z j =
    (z i-z j) * (-(z i+z j)*twiceOmittedElementary (r+1) z i j -
      (1/4+z i*z j)*twiceOmittedElementary r z i j) := by
  rw [omittedElementary_split_twice r z i j hij,
    omittedElementary_split_twice r z j i hij.symm,
    twiceOmittedElementary_comm (r+1) z j i, twiceOmittedElementary_comm r z j i]
  ring

lemma centered_pair_quotient_succ {n : ℕ} (r : ℕ) (z : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (hz : z i ≠ z j) :
    ((1/4-z i^2)*omittedElementary (r+1) z i -
      (1/4-z j^2)*omittedElementary (r+1) z j)/(z i-z j) =
    -(z i+z j)*twiceOmittedElementary (r+1) z i j -
      (1/4+z i*z j)*twiceOmittedElementary r z i j := by
  rw [centered_pair_numerator_succ r z i j hij]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)

lemma centered_pair_numerator_one {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) :
    (1/4-z i^2)*omittedElementary 0 z i -
      (1/4-z j^2)*omittedElementary 0 z j =
    (z i-z j) * (-(z i+z j)*twiceOmittedElementary 0 z i j) := by
  simp only [omittedElementary, twiceOmittedElementary, elementaryOn_zero]
  ring

lemma elementaryOn_update_of_notMem {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) (z : α → ℝ) (i : α) (x : ℝ) (hi : i ∉ s) :
    elementaryOn s r (Function.update z i x) = elementaryOn s r z := by
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.prod_congr rfl
  intro j hj
  exact Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ (Finset.mem_powersetCard.mp ht).1 hj)) x z

lemma omittedElementary_update_self {n : ℕ} (r : ℕ) (z : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    omittedElementary r (Function.update z i x) i = omittedElementary r z i :=
  elementaryOn_update_of_notMem _ _ _ _ _ (Finset.notMem_erase _ _)

/-- The coordinate derivative of an elementary symmetric polynomial is the
polynomial omitting that coordinate. -/
lemma hasDerivAt_elementary_update {n : ℕ} (r : ℕ) (z : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    HasDerivAt (fun t => elementary (r+1) (Function.update z i t))
      (omittedElementary r z i) x := by
  have heq : (fun t => elementary (r+1) (Function.update z i t)) =
      fun t => omittedElementary (r+1) z i + t * omittedElementary r z i := by
    funext t
    rw [elementary_split_omit, omittedElementary_update_self, omittedElementary_update_self]
    simp
  rw [heq]
  have hc : HasDerivAt (fun _ : ℝ => omittedElementary (r+1) z i) (0 : ℝ) x :=
    hasDerivAt_const x _
  have hm : HasDerivAt (fun t : ℝ => t * omittedElementary r z i)
      (omittedElementary r z i) x := by
    convert (hasDerivAt_id x).mul_const (omittedElementary r z i) using 1 <;> simp
  convert hc.add hm using 1; simp

lemma centered_pair_quotient_one {n : ℕ} (z : Fin n → ℝ) (i j : Fin n)
    (hz : z i ≠ z j) :
    ((1/4-z i^2)*omittedElementary 0 z i -
      (1/4-z j^2)*omittedElementary 0 z j)/(z i-z j) =
    -(z i+z j)*twiceOmittedElementary 0 z i j := by
  rw [centered_pair_numerator_one]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)

lemma hasDerivAt_omittedElementary_update_self {n : ℕ} (r : ℕ) (z : Fin n → ℝ)
    (i : Fin n) (x : ℝ) :
    HasDerivAt (fun t => omittedElementary r (Function.update z i t) i) 0 x := by
  simp_rw [omittedElementary_update_self]
  exact hasDerivAt_const x _

/-- The coordinate derivative of the centered polynomial flux. -/
lemma hasDerivAt_centeredFlux_update {n : ℕ} (r : ℕ) (z : Fin n → ℝ)
    (i : Fin n) (x : ℝ) :
    HasDerivAt (fun t => (1/4-t^2)*omittedElementary r (Function.update z i t) i)
      (-2*x*omittedElementary r z i) x := by
  simp_rw [omittedElementary_update_self]
  have hd : HasDerivAt (fun t : ℝ => 1/4-t^2) (-2*x) x := by
    convert (hasDerivAt_const x (1/4 : ℝ)).sub ((hasDerivAt_id x).pow 2) using 1
    · ext t; simp
    · simp
  exact hd.mul_const _

end SineBetaBKT.Fang
