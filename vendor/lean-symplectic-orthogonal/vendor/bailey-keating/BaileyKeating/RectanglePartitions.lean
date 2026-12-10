import BaileyKeating.Laplace
import BaileyKeating.WeylDenominator

/-!
# Partitions in a rectangle and Laplace selections

A partition in `n^k` is a weakly decreasing `k`-tuple with entries between
zero and `n`. Its selected zero-based degree indices are `n + i - lamᵢ`.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Finset
open BaileyKeating.Laplace

/-- The paper's `lam ⊆ n^k`, padded by zeros to exactly `k` parts. -/
abbrev RectanglePartition (k n : ℕ) := {lam : Fin k → Fin (n + 1) // Antitone lam}

variable {k n : ℕ}

/-- Bounds on an increasing selection from `k+n` degree indices. -/
theorem degreeEmbedding_bounds (e : Fin k ↪o Fin (k + n)) (i : Fin k) :
    i.val ≤ (e i).val ∧ (e i).val ≤ n + i.val := by
  have hlo := card_le_card_of_injOn e
    (s := Iio i) (t := Iio (e i))
    (fun _ hj => mem_Iio.mpr (e.strictMono (mem_Iio.mp hj))) e.injective.injOn
  have hhi := card_le_card_of_injOn e
    (s := Ioi i) (t := Ioi (e i))
    (fun _ hj => mem_Ioi.mpr (e.strictMono (mem_Ioi.mp hj))) e.injective.injOn
  simp only [Fin.card_Iio, Fin.card_Ioi] at hlo hhi
  have := i.isLt
  have := (e i).isLt
  omega

namespace RectanglePartition

variable (lam : RectanglePartition k n)

/-- Sorted degree indices in the `lam` alternant, with descending powers. -/
def degree : Fin k ↪o Fin (k + n) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨n + i.val - (lam.val i).val, by have := i.isLt; omega⟩)
    (by
      intro i j hij
      have ha := lam.property (le_of_lt hij)
      have hi := (lam.val i).isLt
      have hj := (lam.val j).isLt
      simp only [Fin.le_iff_val_le_val, Fin.lt_iff_val_lt_val] at *
      omega)

@[simp] theorem degree_val (i : Fin k) :
    (lam.degree i).val = n + i.val - (lam.val i).val := rfl

/-- The corresponding Laplace subset, with no multiplicity. -/
def selection : Selection k n :=
  ⟨univ.image lam.degree, by rw [card_image_of_injective _ lam.degree.injective, card_fin]⟩

@[simp] theorem selection_orderEmb :
    lam.selection.val.orderEmbOfFin lam.selection.property = lam.degree := by
  symm
  exact orderEmbOfFin_unique' _ (fun i => mem_image.mpr ⟨i, mem_univ _, rfl⟩)

/-- Number of boxes in the partition. -/
def size : ℕ := ∑ i, (lam.val i).val

end RectanglePartition

namespace Selection

variable (s : Selection k n)

/-- Recover a rectangular partition from a sorted Laplace selection. -/
def partition : RectanglePartition k n := by
  let e := s.val.orderEmbOfFin s.property
  refine ⟨fun i => ⟨n + i.val - (e i).val, ?_⟩, ?_⟩
  · have := (degreeEmbedding_bounds e i).1
    omega
  · intro i j hij
    have hgap : (e i).val + j.val ≤ (e j).val + i.val := by
      have hcard := card_le_card_of_injOn e
        (s := Ico i j) (t := Ico (e i) (e j))
        (fun _ h => by
          obtain ⟨h₁, h₂⟩ := mem_Ico.mp h
          exact mem_Ico.mpr ⟨e.monotone h₁, e.strictMono h₂⟩) e.injective.injOn
      simp only [Fin.card_Ico] at hcard
      have hmono := e.monotone hij
      simp only [Fin.le_iff_val_le_val] at hij hmono
      omega
    have hi := (degreeEmbedding_bounds e i).2
    have hj := (degreeEmbedding_bounds e j).2
    change n + j.val - (e j).val ≤ n + i.val - (e i).val
    omega

@[simp] theorem partition_val (i : Fin k) :
    ((partition s).val i).val = n + i.val - (s.val.orderEmbOfFin s.property i).val := rfl

@[simp] theorem partition_degree : (partition s).degree = s.val.orderEmbOfFin s.property := by
  ext i
  simp only [RectanglePartition.degree_val, partition_val]
  have h := (degreeEmbedding_bounds (s.val.orderEmbOfFin s.property) i).2
  omega

@[simp] theorem partition_selection : (partition s).selection = s := by
  apply Subtype.ext
  change univ.image (partition s).degree = s.val
  rw [partition_degree, image_orderEmbOfFin_univ]

end Selection

namespace RectanglePartition

@[simp] theorem selection_partition (lam : RectanglePartition k n) : (Selection.partition lam.selection) = lam := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  simp only [Selection.partition_val, selection_orderEmb, degree_val]
  have := (lam.val i).isLt
  omega

/-- Exact reindexing of the Laplace subsets by the paper's rectangular partitions. -/
def selectionEquiv (k n : ℕ) : RectanglePartition k n ≃ Selection k n where
  toFun := selection
  invFun := Selection.partition
  left_inv := selection_partition
  right_inv := Selection.partition_selection

/-- The conjugate part `lam′_(q+1)`, including zero parts beyond the rectangle. -/
def conjugate (lam : RectanglePartition k n) (q : ℕ) : ℕ :=
  (univ.filter (fun i => q < (lam.val i).val)).card

theorem conjugate_le (lam : RectanglePartition k n) (q : ℕ) : lam.conjugate q ≤ k := by
  exact (card_filter_le _ _).trans_eq (card_fin k)

theorem conjugate_antitone (lam : RectanglePartition k n) : Antitone lam.conjugate := by
  intro q r hqr
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact lt_of_le_of_lt hqr hi

/-- Conjugate parts count an initial segment of the weakly decreasing tuple. -/
theorem lt_conjugate_iff (lam : RectanglePartition k n) (q : ℕ) (i : Fin k) :
    i.val < lam.conjugate q ↔ q < (lam.val i).val := by
  by_cases hi : q < (lam.val i).val
  · have hsubset : Iic i ⊆ univ.filter (fun j => q < (lam.val j).val) := by
      intro j hj
      have hm := lam.property (mem_Iic.mp hj)
      simp only [mem_filter, mem_univ, true_and]
      exact lt_of_lt_of_le hi hm
    have hc := card_le_card hsubset
    simp only [Fin.card_Iic] at hc
    change i.val + 1 ≤ lam.conjugate q at hc
    exact iff_of_true (by omega) hi
  · have hsubset : univ.filter (fun j => q < (lam.val j).val) ⊆ Iio i := by
      intro j hj
      have hqj := (mem_filter.mp hj).2
      apply mem_Iio.mpr
      by_contra hji
      have hm := lam.property (le_of_not_gt hji)
      exact hi (lt_of_lt_of_le hqj hm)
    have hc := card_le_card hsubset
    simp only [Fin.card_Iio] at hc
    change lam.conjugate q ≤ i.val at hc
    exact iff_of_false (by omega) hi

/-- The printed complementary partition `(k-lam′_n, …, k-lam′_1)`. -/
def complement (lam : RectanglePartition k n) : RectanglePartition n k := by
  refine ⟨fun j => ⟨k - lam.conjugate (n - 1 - j.val), by omega⟩, ?_⟩
  intro i j hij
  have hq : n - 1 - j.val ≤ n - 1 - i.val := by
    have : i.val ≤ j.val := hij
    omega
  exact Nat.sub_le_sub_left (lam.conjugate_antitone hq) k

@[simp] theorem complement_val (lam : RectanglePartition k n) (j : Fin n) :
    (lam.complement.val j).val = k - lam.conjugate (n - 1 - j.val) := rfl

/-- The remaining sorted degree indices are exactly those of the printed complement. -/
theorem complement_degree (lam : RectanglePartition k n) (j : Fin n) :
    (lam.selection.valᶜ.orderEmbOfFin lam.selection.card_compl j).val =
      k + j.val - (lam.complement.val j).val := by
  let f : Fin n → Fin (k + n) :=
    fun j => ⟨k + j.val - (lam.complement.val j).val, by have := j.isLt; omega⟩
  have hf : StrictMono f := by
    intro i j hij
    exact lam.complement.degree.strictMono hij
  have hmem (j : Fin n) : f j ∈ lam.selection.valᶜ := by
    rw [mem_compl]
    intro hj
    obtain ⟨i, _, hi⟩ := mem_image.mp hj
    have he := congrArg (fun a : Fin (k + n) => a.val) hi
    change n + i.val - (lam.val i).val =
      k + j.val - (k - lam.conjugate (n - 1 - j.val)) at he
    have hc := lam.conjugate_le (n - 1 - j.val)
    have ha := (lam.val i).isLt
    have hjn := j.isLt
    by_cases hlt : i.val < lam.conjugate (n - 1 - j.val)
    · have hq := (lam.lt_conjugate_iff _ i).mp hlt
      omega
    · have hq := mt (lam.lt_conjugate_iff _ i).mpr hlt
      omega
  have he := orderEmbOfFin_unique lam.selection.card_compl hmem hf
  exact (congrArg (fun g : Fin n → Fin (k + n) => (g j).val) he).symm

/-- A selected degree lies before a complementary degree exactly on this initial segment. -/
theorem degree_lt_complement_iff (lam : RectanglePartition k n) (i : Fin k) (j : Fin n) :
    lam.degree i < lam.selection.valᶜ.orderEmbOfFin lam.selection.card_compl j ↔
      i.val < lam.conjugate (n - 1 - j.val) := by
  rw [Fin.lt_def, degree_val, complement_degree, complement_val]
  have hc := lam.conjugate_le (n - 1 - j.val)
  have ha := (lam.val i).isLt
  have hj := j.isLt
  by_cases hi : i.val < lam.conjugate (n - 1 - j.val)
  · have hq := (lam.lt_conjugate_iff _ i).mp hi
    omega
  · have hq := mt (lam.lt_conjugate_iff _ i).mpr hi
    omega

/-- The Laplace shuffle has precisely the sign printed in Bump–Gamburd (46). -/
theorem selection_shuffle_sign (lam : RectanglePartition k n) :
    Equiv.Perm.sign lam.selection.shuffle = (-1 : ℤˣ) ^ lam.complement.size := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, prod_Ioi_add]
  have hfirst : (∏ i : Fin k, ∏ j ∈ Ioi i,
      (if lam.selection.shuffle (i.castAdd n) < lam.selection.shuffle (j.castAdd n)
        then (1 : ℤˣ) else -1)) = 1 := by
    apply prod_eq_one
    intro i _
    apply prod_eq_one
    intro j hj
    rw [Laplace.Selection.shuffle_castAdd, Laplace.Selection.shuffle_castAdd]
    exact if_pos ((lam.selection.val.orderEmbOfFin lam.selection.property).strictMono
      (mem_Ioi.mp hj))
  have hsecond : (∏ i : Fin n, ∏ j ∈ Ioi i,
      (if lam.selection.shuffle (i.natAdd k) < lam.selection.shuffle (j.natAdd k)
        then (1 : ℤˣ) else -1)) = 1 := by
    apply prod_eq_one
    intro i _
    apply prod_eq_one
    intro j hj
    rw [Laplace.Selection.shuffle_natAdd, Laplace.Selection.shuffle_natAdd]
    exact if_pos ((lam.selection.valᶜ.orderEmbOfFin lam.selection.card_compl).strictMono
      (mem_Ioi.mp hj))
  rw [hfirst, hsecond, one_mul, one_mul]
  simp_rw [Laplace.Selection.shuffle_castAdd, Laplace.Selection.shuffle_natAdd,
    selection_orderEmb, degree_lt_complement_iff]
  rw [prod_comm]
  change (∏ j : Fin n, ∏ i : Fin k,
    if i.val < lam.conjugate (n - 1 - j.val) then (1 : ℤˣ) else -1) =
      (-1 : ℤˣ) ^ (∑ j, (lam.complement.val j).val)
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  rw [prod_ite, prod_const_one, one_mul, prod_const, complement_val]
  congr 1
  have heq : (univ.filter (fun i : Fin k => ¬i.val < lam.conjugate (n - 1 - j.val))) =
      (univ.filter (fun i : Fin k => n - 1 - j.val < (lam.val i).val))ᶜ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_compl, lt_conjugate_iff]
  rw [heq, card_compl, Fintype.card_fin]
  rfl

end RectanglePartition

end BaileyKeating.TypeC
