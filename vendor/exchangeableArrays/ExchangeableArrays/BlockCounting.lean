module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Counting labelled disjoint block families of prescribed cardinalities. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace ExchangeableArrays

/-- Families of blocks of the specified sizes covering the given label set. -/
def coveringBlocks {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (d : ι → ℕ) : Finset (ι → Finset α) :=
  (Fintype.piFinset (fun i => s.powersetCard (d i))).filter
    (fun K => Finset.univ.biUnion K = s)

theorem mem_coveringBlocks {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {s : Finset α} {d : ι → ℕ} {K : ι → Finset α} :
    K ∈ coveringBlocks s d ↔
      (∀ i, K i ⊆ s ∧ (K i).card = d i) ∧ Finset.univ.biUnion K = s := by
  simp only [coveringBlocks, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_powersetCard]

private def blockUnionMap {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {s : Finset α} {d : ι → ℕ} (K : coveringBlocks s d) : (Σ i, K.val i) → s :=
  fun x => ⟨x.2.val, (mem_coveringBlocks.mp K.property).1 x.1 |>.1 x.2.property⟩

private theorem blockUnionMap_bijective {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {s : Finset α} {d : ι → ℕ} (hcard : ∑ i, d i = s.card)
    (K : coveringBlocks s d) : Function.Bijective (blockUnionMap K) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro x
    have hx : x.val ∈ Finset.univ.biUnion K.val :=
      (mem_coveringBlocks.mp K.property).2.symm ▸ x.property
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨⟨i, ⟨x.val, hi⟩⟩, rfl⟩
  · simp only [Fintype.card_sigma, Fintype.card_coe]
    rw [← hcard]
    exact Finset.sum_congr rfl (fun i _ => (mem_coveringBlocks.mp K.property).1 i |>.2)

/-- A covering family with no excess total cardinality is pairwise disjoint. -/
theorem coveringBlocks_pairwiseDisjoint {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {s : Finset α} {d : ι → ℕ} (hcard : ∑ i, d i = s.card)
    {K : ι → Finset α} (hK : K ∈ coveringBlocks s d) :
    Pairwise (fun i j => Disjoint (K i) (K j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  have he := (blockUnionMap_bijective hcard ⟨K, hK⟩).injective
    (a₁ := ⟨i, ⟨x, hxi⟩⟩) (a₂ := ⟨j, ⟨x, hxj⟩⟩) rfl
  exact hij (congrArg Sigma.fst he)

private def blockSigmaEquiv {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {s : Finset α} {d : ι → ℕ} (hcard : ∑ i, d i = s.card)
    (K : coveringBlocks s d) : (Σ i, K.val i) ≃ s :=
  Equiv.ofBijective (blockUnionMap K) (blockUnionMap_bijective hcard K)

private def equivBlocks {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {s : Finset α} {d : ι → ℕ} (e : (Σ i, Fin (d i)) ≃ s) : ι → Finset α :=
  fun i => Finset.univ.map
    ⟨fun k => (e ⟨i, k⟩).val, fun k l h => by
      have he := e.injective (Subtype.ext h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2⟩

private theorem equivBlocks_mem {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {s : Finset α} {d : ι → ℕ} (e : (Σ i, Fin (d i)) ≃ s) :
    equivBlocks e ∈ coveringBlocks s d := by
  apply mem_coveringBlocks.mpr
  constructor
  · intro i
    constructor
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact (e ⟨i, k⟩).property
    · simp [equivBlocks]
  · apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
      exact (e ⟨i, k⟩).property
    · intro hx
      obtain ⟨⟨i, k⟩, he⟩ := e.surjective ⟨x, hx⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      apply Finset.mem_map.mpr
      exact ⟨k, Finset.mem_univ _, congrArg Subtype.val he⟩

/-- There exists a partition into labelled blocks of any prescribed sizes
whose sum is the size of the label set. -/
theorem coveringBlocks_nonempty {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (d : ι → ℕ) (hcard : ∑ i, d i = s.card) :
    (coveringBlocks s d).Nonempty := by
  have hc : Fintype.card (Σ i, Fin (d i)) = Fintype.card s := by
    simpa using hcard
  obtain ⟨e⟩ := Fintype.card_eq.mp hc
  exact ⟨equivBlocks e, equivBlocks_mem e⟩


private def orderedBlocksToEquiv {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {s : Finset α} {d : ι → ℕ} (hcard : ∑ i, d i = s.card)
    (x : Σ K : coveringBlocks s d, ∀ i, Fin (d i) ≃ K.val i) :
    (Σ i, Fin (d i)) ≃ s :=
  (Equiv.sigmaCongrRight x.2).trans (blockSigmaEquiv hcard x.1)

private theorem orderedBlocksToEquiv_bijective {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {s : Finset α} {d : ι → ℕ} (hcard : ∑ i, d i = s.card) :
    Function.Bijective (orderedBlocksToEquiv hcard) := by
  constructor
  · rintro ⟨K, a⟩ ⟨K', b⟩ he
    have hval (i : ι) (k : Fin (d i)) : (a i k).val = (b i k).val := by
      exact congrArg (fun e : (Σ i, Fin (d i)) ≃ s => (e ⟨i, k⟩).val) he
    have hK : K = K' := by
      apply Subtype.ext
      funext i
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := (a i).surjective ⟨x, hx⟩
        have hv : (b i k).val = x := (hval i k).symm.trans (congrArg Subtype.val hk)
        exact hv ▸ (b i k).property
      · intro hx
        obtain ⟨k, hk⟩ := (b i).surjective ⟨x, hx⟩
        have hv : (a i k).val = x := (hval i k).trans (congrArg Subtype.val hk)
        exact hv ▸ (a i k).property
    subst K'
    have hab : a = b := by
      funext i
      apply Equiv.ext
      intro k
      exact Subtype.ext (hval i k)
    subst b
    rfl
  · intro e
    let K : coveringBlocks s d := ⟨equivBlocks e, equivBlocks_mem e⟩
    let a (i : ι) : Fin (d i) ≃ K.val i :=
      Equiv.ofBijective (fun k => ⟨(e ⟨i, k⟩).val,
        Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun k l h => by
          have hv : (e ⟨i, k⟩).val = (e ⟨i, l⟩).val :=
            congrArg (fun x : K.val i => x.val) h
          exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective (Subtype.ext hv))).2,
          fun x => by
            obtain ⟨k, _, hk⟩ := Finset.mem_map.mp x.property
            exact ⟨k, Subtype.ext hk⟩⟩
    refine ⟨⟨K, a⟩, ?_⟩
    apply Equiv.ext
    rintro ⟨i, k⟩
    rfl

/-- The labelled partition count is the multinomial count, stated without
natural-number division so that the normalization is directly usable. -/
theorem card_coveringBlocks_mul_factorial {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (s : Finset α) (d : ι → ℕ) (hcard : ∑ i, d i = s.card) :
    (coveringBlocks s d).card * ∏ i, (d i).factorial = s.card.factorial := by
  let O := Σ K : coveringBlocks s d, ∀ i, Fin (d i) ≃ K.val i
  have hO : Fintype.card O = (coveringBlocks s d).card * ∏ i, (d i).factorial := by
    rw [Fintype.card_sigma]
    have henum (K : coveringBlocks s d) :
        Fintype.card (∀ i, Fin (d i) ≃ K.val i) = ∏ i, (d i).factorial := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro i _
      have hKi : Fintype.card (Fin (d i)) = Fintype.card (K.val i) := by
        simpa only [Fintype.card_fin, Fintype.card_coe] using
          ((mem_coveringBlocks.mp K.property).1 i).2.symm
      simpa only [Fintype.card_fin] using Fintype.card_equiv (Fintype.equivOfCardEq hKi)
    simp only [henum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.nsmul_eq_mul]
  have hEq : Fintype.card O = Fintype.card ((Σ i, Fin (d i)) ≃ s) :=
    Fintype.card_congr (Equiv.ofBijective (orderedBlocksToEquiv hcard)
      (orderedBlocksToEquiv_bijective hcard))
  have hc : Fintype.card (Σ i, Fin (d i)) = Fintype.card s := by simpa using hcard
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), hc, Fintype.card_coe] at hEq
  exact hO.symm.trans hEq

end ExchangeableArrays
