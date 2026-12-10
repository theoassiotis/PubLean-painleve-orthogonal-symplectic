module

public import SymplecticOrthogonal.JacobiOrderedLimit
import Mathlib.Data.Set.Card.Arithmetic

/-! Passing from disjoint-window count laws to overlapping lower-window counts. -/

open Filter MeasureTheory Set InverseWishart
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- Joint count probabilities for arbitrary events on a finite set of disjoint
positive windows with common bounds. -/
def JacobiDisjointWindowCountConvergence : Prop :=
  ∀ (a b : ℝ) (ν : ProbabilityMeasure Omega),
    0 < a → -1 < b → IsBesselLaw a ν →
    ∀ (m : ℕ) (s : Fin m → Set ℝ), (∀ i, MeasurableSet (s i)) →
      Pairwise (fun i j => Disjoint (s i) (s j)) →
      ∀ (δ R : ℝ), 0 < δ → δ ≤ R → (∀ i, s i ⊆ Ioc δ R) →
        ∀ S : Set (Fin m → ℕ),
          Tendsto (fun N : ℕ => (jacobiLaw N a b).real
              {x | (fun i => jacobiWindowCount (s i) (fun j => (N : ℝ) ^ 2 * x j)) ∈ S})
            atTop (𝓝 (ν.toMeasure.real
              {ω | (fun i => ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard) ∈ S}))

/-- The cardinality of a disjoint union of finite preimages is the sum of their cardinalities. -/
theorem ncard_preimage_biUnion {ι X Y : Type*} (I : Finset ι) (s : ι → Set Y)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (f : X → Y)
    (hf : ∀ i, (f ⁻¹' s i).Finite) :
    (f ⁻¹' (⋃ i ∈ I, s i)).ncard = ∑ i ∈ I, (f ⁻¹' s i).ncard := by
  classical
  have hset : f ⁻¹' (⋃ i ∈ I, s i) = ⋃ i ∈ (↑I : Set ι), f ⁻¹' s i := by
    ext x
    simp only [mem_preimage, mem_iUnion, Finset.mem_coe, exists_prop]
  have hpart : (↑I : Set ι).PairwiseDisjoint (fun i => f ⁻¹' s i) := by
    intro i _ j _ hij
    exact (hd hij).preimage f
  rw [hset, I.finite_toSet.ncard_biUnion (fun i _ => hf i) hpart,
    finsum_mem_eq_finite_toFinset_sum _ I.finite_toSet]
  simp

/-- A finite family of lower windows with a common left endpoint can be obtained
as unions of disjoint measurable cells in a single bounded window. -/
theorem exists_ioc_membership_partition {l : ℕ} (δ : ℝ) (t : Fin l → ℝ) :
    ∃ (R : ℝ) (m : ℕ) (s : Fin m → Set ℝ) (I : Fin l → Finset (Fin m)),
      δ ≤ R ∧ (∀ i, MeasurableSet (s i)) ∧ Pairwise (fun i j => Disjoint (s i) (s j)) ∧
      (∀ i, s i ⊆ Ioc δ R) ∧ ∀ j, (⋃ i ∈ I j, s i) = Ioc δ (t j) := by
  classical
  let R := δ + ∑ j, max (t j - δ) 0
  have hδR : δ ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have htR (j : Fin l) : t j ≤ R := by
    have hsingle : max (t j - δ) 0 ≤ ∑ i, max (t i - δ) 0 :=
      Finset.single_le_sum (f := fun i => max (t i - δ) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
    dsimp only [R]
    linarith only [le_max_left (t j - δ) 0, hsingle]
  let m := Fintype.card (Fin l → Bool)
  let e : (Fin l → Bool) ≃ Fin m := Fintype.equivFin _
  let signature (x : ℝ) (j : Fin l) : Bool := decide (x ∈ Ioc δ (t j))
  let s (i : Fin m) : Set ℝ := {x | x ∈ Ioc δ R ∧ signature x = e.symm i}
  let I (j : Fin l) : Finset (Fin m) := Finset.univ.filter fun i => e.symm i j = true
  have hsm (i : Fin m) : MeasurableSet (s i) := by
    have he : s i = Ioc δ R ∩ ⋂ j : Fin l, {x | signature x j = e.symm i j} := by
      ext x
      simp only [s, mem_ofPred_eq, mem_inter_iff, mem_iInter, funext_iff]
    rw [he]
    refine measurableSet_Ioc.inter (MeasurableSet.iInter fun j => ?_)
    cases hbit : e.symm i j with
    | false =>
      have hfalse : {x | signature x j = false} = (Ioc δ (t j))ᶜ := by
        ext x
        simp [signature]
      rw [hfalse]
      exact measurableSet_Ioc.compl
    | true =>
      have htrue : {x | signature x j = true} = Ioc δ (t j) := by
        ext x
        simp [signature]
      rw [htrue]
      exact measurableSet_Ioc
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (e.symm.injective (hx.2.symm.trans hy.2))
  have hss (i : Fin m) : s i ⊆ Ioc δ R := fun _ hx => hx.1
  have hcover (j : Fin l) : (⋃ i ∈ I j, s i) = Ioc δ (t j) := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, hi, hx⟩
      have hsig : signature x j = true := (congrFun hx.2 j).trans (Finset.mem_filter.mp hi).2
      exact of_decide_eq_true hsig
    · intro hx
      let i := e (signature x)
      have hi : e.symm i = signature x := e.symm_apply_apply _
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ⟨⟨hx.1, hx.2.trans (htR j)⟩, hi.symm⟩⟩
      rw [hi]
      exact decide_eq_true hx
  exact ⟨R, m, s, I, hδR, hsm, hd, hss, hcover⟩

/-- Partition the common interval by the membership masks of the overlapping
windows. Each original count is a sum over a subfamily of the disjoint cells. -/
theorem jacobiTruncatedCountConvergence_of_disjointWindowCounts
    (hcount : JacobiDisjointWindowCountConvergence) : JacobiTruncatedCountConvergence := by
  classical
  intro a b ν ha hb hν l δ t k hδ _
  obtain ⟨R, m, s, I, hδR, hsm, hd, hss, hcover⟩ := exists_ioc_membership_partition δ t
  let S : Set (Fin m → ℕ) := {c | ∀ j, k j ≤ ∑ i ∈ I j, c i}
  have hdisjoint := hcount a b ν ha hb hν m s hsm hd δ R hδ hδR hss S
  have hfinite (N : ℕ) :
      {x : Fin N → ℝ | (fun i => jacobiWindowCount (s i) (fun j => (N : ℝ) ^ 2 * x j)) ∈ S} =
      {x : Fin N → ℝ | ∀ j, k j ≤ jacobiWindowCount (Ioc δ (t j)) (fun i => (N : ℝ) ^ 2 * x i)} := by
    ext x
    change (∀ j, k j ≤ ∑ i ∈ I j, jacobiWindowCount (s i) (fun q => (N : ℝ) ^ 2 * x q)) ↔ _
    refine forall_congr' fun j => ?_
    simp only [jacobiWindowCount_eq_ncard]
    change k j ≤ ∑ i ∈ I j, ((fun q => (N : ℝ) ^ 2 * x q) ⁻¹' s i).ncard ↔
      k j ≤ ((fun q => (N : ℝ) ^ 2 * x q) ⁻¹' Ioc δ (t j)).ncard
    rw [← hcover j, ncard_preimage_biUnion (I j) s hd _ (fun _ => Set.toFinite _)]
  have hlimit :
      {ω | (fun i => ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard) ∈ S} =ᵐ[ν.toMeasure]
      {ω | ∀ j, k j ≤ ({i : ℕ | besselPoint ω i ∈ Ioc δ (t j)} : Set ℕ).ncard} := by
    filter_upwards [ae_tendsto_besselPoint_atTop (by linarith) hν] with ω hω
    have hfin (i : Fin m) : (besselPoint ω ⁻¹' s i).Finite :=
      (finite_sublevel_of_tendsto_atTop hω R).subset fun _ hx => (hss i hx).2
    apply propext
    change (∀ j, k j ≤ ∑ i ∈ I j, (besselPoint ω ⁻¹' s i).ncard) ↔ _
    refine forall_congr' fun j => ?_
    change k j ≤ _ ↔ k j ≤ (besselPoint ω ⁻¹' Ioc δ (t j)).ncard
    rw [← hcover j, ncard_preimage_biUnion (I j) s hd _ hfin]
  have hE := congrArg ENNReal.toReal (measure_congr hlimit)
  change ν.toMeasure.real _ = ν.toMeasure.real _ at hE
  simpa only [hfinite, hE] using hdisjoint

end SymplecticOrthogonal
