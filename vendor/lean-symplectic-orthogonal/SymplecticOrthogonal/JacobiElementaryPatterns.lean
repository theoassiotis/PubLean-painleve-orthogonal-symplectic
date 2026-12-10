module

public import SymplecticOrthogonal.Ensembles
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Equality patterns for the elementary-moment expansion in Proposition 3.2. -/

open Finset
open scoped Classical

public noncomputable section

namespace SymplecticOrthogonal

/-- Equality patterns on labelled slots of the elementary power expansion.
Slots inside each elementary factor must have distinct labels. -/
@[expose] def ElementaryPattern (l p : ℕ) :=
  {r : Setoid (Fin p × Fin l) // ∀ (i : Fin p) {j j' : Fin l}, r.r (i, j) (i, j') → j = j'}

instance {l p : ℕ} : Fintype (ElementaryPattern l p) := by
  letI : Finite (Setoid (Fin p × Fin l)) :=
    Finite.of_injective (fun r : Setoid (Fin p × Fin l) => r.r) fun r s h =>
      Setoid.ext fun a b => Iff.of_eq (congrFun (congrFun h a) b)
  unfold ElementaryPattern
  exact Fintype.ofFinite _

private instance (l p : ℕ) (r : ElementaryPattern l p) : Fintype (Quotient r.val) :=
  Fintype.ofFinite _

/-- The number of distinct labels in an equality pattern. -/
def elementaryPatternRank {l p : ℕ} (r : ElementaryPattern l p) : ℕ :=
  Fintype.card (Quotient r.val)

private def patternClasses {l p : ℕ} (r : ElementaryPattern l p) :
    Fin p × Fin l → Fin (elementaryPatternRank r) :=
  Fintype.equivFin _ ∘ Quotient.mk r.val

/-- The number of slots carrying a given label in the pattern. -/
def elementaryPatternMultiplicity {l p : ℕ} (r : ElementaryPattern l p)
    (i : Fin (elementaryPatternRank r)) : ℕ :=
  Fintype.card {j // patternClasses r j = i}

theorem elementaryPatternMultiplicity_pos {l p : ℕ} (r : ElementaryPattern l p)
    (i : Fin (elementaryPatternRank r)) : 0 < elementaryPatternMultiplicity r i := by
  have hs : Function.Surjective (patternClasses r) :=
    (Fintype.equivFin (Quotient r.val)).surjective.comp Quotient.mk_surjective
  obtain ⟨j, hj⟩ := hs i
  exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩

theorem elementaryPatternMultiplicity_le {l p : ℕ} (r : ElementaryPattern l p)
    (i : Fin (elementaryPatternRank r)) : elementaryPatternMultiplicity r i ≤ p := by
  let f : {j // patternClasses r j = i} → Fin p := fun j => j.val.1
  have hf : Function.Injective f := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ ha
    change a = a' at ha
    subst a'
    have he : patternClasses r (a, b) = patternClasses r (a, b') := hab.trans hab'.symm
    have hq : Quotient.mk r.val (a, b) = Quotient.mk r.val (a, b') :=
      (Fintype.equivFin (Quotient r.val)).injective he
    have hb := r.property a (Quotient.exact hq)
    subst b'
    rfl
  simpa only [elementaryPatternMultiplicity, Fintype.card_fin] using Fintype.card_le_of_injective f hf

private def patternOfSlots {l p N : ℕ} (f : Fin p → Fin l ↪ Fin N) : ElementaryPattern l p :=
  ⟨Setoid.ker (fun j => f j.1 j.2), fun a _ _ h => (f a).injective h⟩

private def patternEmbedding {l p N : ℕ} (f : Fin p → Fin l ↪ Fin N) :
    Fin (elementaryPatternRank (patternOfSlots f)) ↪ Fin N := by
  let q := (patternOfSlots f).val
  let e : Quotient q ↪ Fin N :=
    ⟨Quotient.lift (fun j => f j.1 j.2) (fun _ _ h => h), by
      intro x y
      induction x using Quotient.inductionOn with
      | h x =>
        induction y using Quotient.inductionOn with
        | h y => exact fun h => Quotient.sound h⟩
  exact (Fintype.equivFin (Quotient q)).symm.toEmbedding.trans e

private theorem patternEmbedding_apply {l p N : ℕ} (f : Fin p → Fin l ↪ Fin N)
    (j : Fin p × Fin l) : patternEmbedding f (patternClasses (patternOfSlots f) j) = f j.1 j.2 := by
  let q := (patternOfSlots f).val
  let e := Fintype.equivFin (Quotient q)
  change Quotient.lift (fun j => f j.1 j.2) (fun _ _ h => h)
    (e.symm (e (Quotient.mk q j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem patternAssignment_injective {l p N : ℕ} :
    Function.Injective (fun f : Fin p → Fin l ↪ Fin N =>
      (⟨patternOfSlots f, patternEmbedding f⟩ :
        Σ r : ElementaryPattern l p, Fin (elementaryPatternRank r) ↪ Fin N)) := by
  let recovery (s : Σ r : ElementaryPattern l p, Fin (elementaryPatternRank r) ↪ Fin N)
      (i : Fin p) (j : Fin l) := s.2 (patternClasses s.1 (i, j))
  intro f g h
  funext i
  apply Function.Embedding.ext
  intro j
  exact (patternEmbedding_apply f (i, j)).symm.trans
    ((congrArg (fun s => recovery s i j) h).trans (patternEmbedding_apply g (i, j)))

private theorem finiteElementary_le_sum_embeddings {N : ℕ} (l : ℕ)
    (z : Fin N → ℝ) (hz : ∀ j, 0 ≤ z j) :
    finiteElementary l z ≤ ∑ e : Fin l ↪ Fin N, ∏ j, z (e j) := by
  classical
  let L := (Finset.univ : Finset (Fin N)).powersetCard l
  let e (s : L) : Fin l ↪ Fin N :=
    (s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2).toEmbedding
  have hS (s : L) : Finset.univ.map (e s) = s.val :=
    Finset.map_orderEmbOfFin_univ _ _
  have he : Function.Injective e := by
    intro s t h
    apply Subtype.ext
    rw [← hS s, h, hS t]
  have hprod (s : L) : (∏ j ∈ s.val, z j) = ∏ j, z (e s j) := by
    rw [← hS s, Finset.prod_map]
  unfold finiteElementary
  rw [← Finset.sum_attach]
  simp_rw [hprod]
  rw [← Finset.sum_image (g := e) (f := fun q : Fin l ↪ Fin N => ∏ j, z (q j)) he.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ =>
    Finset.prod_nonneg fun j _ => hz (e j)

private theorem prod_patternEmbedding_eq {N l p : ℕ} (z : Fin N → ℝ)
    (f : Fin p → Fin l ↪ Fin N) :
    (∏ i, z (patternEmbedding f i) ^ elementaryPatternMultiplicity (patternOfSlots f) i) =
      ∏ j : Fin p × Fin l, z (f j.1 j.2) := by
  calc
    _ = ∏ i, ∏ _j : {j // patternClasses (patternOfSlots f) j = i}, z (patternEmbedding f i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_const, Finset.card_univ, elementaryPatternMultiplicity]
    _ = ∏ j : Fin p × Fin l, z (patternEmbedding f (patternClasses (patternOfSlots f) j)) :=
      Fintype.prod_fiberwise' _ _
    _ = _ := by simp_rw [patternEmbedding_apply]

/-- A power of an elementary symmetric function is bounded by the sum over
the finitely many equality patterns and injective assignments of their labels.
Each exponent in the pattern is at most the exponent of the elementary statistic. -/
theorem finiteElementary_pow_le_sum_patterns {N : ℕ} (l p : ℕ)
    (z : Fin N → ℝ) (hz : ∀ j, 0 ≤ z j) :
    finiteElementary l z ^ p ≤
      ∑ r : ElementaryPattern l p,
        ∑ e : Fin (elementaryPatternRank r) ↪ Fin N, ∏ i, z (e i) ^ elementaryPatternMultiplicity r i := by
  classical
  calc
    finiteElementary l z ^ p ≤ (∑ e : Fin l ↪ Fin N, ∏ j, z (e j)) ^ p :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hz _)
        (finiteElementary_le_sum_embeddings l z hz) p
    _ = ∑ f : Fin p → Fin l ↪ Fin N, ∏ j : Fin p × Fin l, z (f j.1 j.2) := by
      have hpow (u : ℝ) : u ^ p = ∏ _ : Fin p, u := by simp
      rw [hpow]
      calc
        _ = ∑ f : Fin p → Fin l ↪ Fin N, ∏ i : Fin p, ∏ j, z (f i j) := by
          simpa only [Fintype.piFinset_univ] using
            (Finset.prod_univ_sum (fun _ : Fin p => (univ : Finset (Fin l ↪ Fin N)))
              (fun _ e => ∏ j, z (e j)))
        _ = _ := by simp_rw [Fintype.prod_prod_type]
    _ ≤ _ := by
      let E := fun f : Fin p → Fin l ↪ Fin N =>
        (⟨patternOfSlots f, patternEmbedding f⟩ :
          Σ r : ElementaryPattern l p, Fin (elementaryPatternRank r) ↪ Fin N)
      let F (s : Σ r : ElementaryPattern l p, Fin (elementaryPatternRank r) ↪ Fin N) :=
        ∏ i, z (s.2 i) ^ elementaryPatternMultiplicity s.1 i
      change _ ≤ ∑ r, ∑ e, F ⟨r, e⟩
      rw [← Fintype.sum_sigma F]
      simp_rw [← prod_patternEmbedding_eq]
      change (∑ f, F (E f)) ≤ _
      rw [← Finset.sum_image (g := E) (f := F) (patternAssignment_injective.injOn)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ =>
        Finset.prod_nonneg fun i _ => pow_nonneg (hz (s.2 i)) _

/-- One distinguished elementary factor can carry an unbounded weight.
All other factors carry weights in `[0,1]` and their repeated labels can
be merged. -/
theorem finiteElementary_mul_pow_le_sum_patterns {N : ℕ} (l p : ℕ)
    (v w : Fin N → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∀ j, w j ≤ 1)
    (hwv : ∀ j, w j ≤ v j) :
    finiteElementary l v * finiteElementary l w ^ p ≤
      ∑ r : ElementaryPattern l (p + 1),
        ∑ e : Fin (elementaryPatternRank r) ↪ Fin N, ∏ i, v (e i) := by
  classical
  have hv₀ (i : Fin N) := (hw₀ i).trans (hwv i)
  let z (i : Fin (p + 1)) (j : Fin N) := if i = 0 then v j else w j
  have hz₀ (i : Fin (p + 1)) (j : Fin N) : 0 ≤ z i j := by
    unfold z
    split
    · exact hv₀ j
    · exact hw₀ j
  calc
    _ ≤ ∏ i : Fin (p + 1), ∑ e : Fin l ↪ Fin N, ∏ j, z i (e j) := by
      rw [Fin.prod_univ_succ]
      have hwI : 0 ≤ finiteElementary l w := Finset.sum_nonneg (fun _ _ =>
        Finset.prod_nonneg fun j _ => hw₀ j)
      have hvS : 0 ≤ ∑ e : Fin l ↪ Fin N, ∏ j, v (e j) :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hv₀ _
      simpa only [z, ite_true, Fin.succ_ne_zero, ite_false,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        mul_le_mul (finiteElementary_le_sum_embeddings l v hv₀)
          (pow_le_pow_left₀ hwI (finiteElementary_le_sum_embeddings l w hw₀) p)
          (pow_nonneg hwI _) hvS
    _ = ∑ f : Fin (p + 1) → Fin l ↪ Fin N, ∏ j : Fin (p + 1) × Fin l, z j.1 (f j.1 j.2) := by
      calc
        _ = ∑ f : Fin (p + 1) → Fin l ↪ Fin N, ∏ i : Fin (p + 1), ∏ j, z i (f i j) := by
          simpa only [Fintype.piFinset_univ] using
            Finset.prod_univ_sum (fun _ : Fin (p + 1) => (univ : Finset (Fin l ↪ Fin N)))
              (fun i e => ∏ j, z i (e j))
        _ = _ := by simp_rw [Fintype.prod_prod_type]
    _ ≤ _ := by
      let E := fun f : Fin (p + 1) → Fin l ↪ Fin N =>
        (⟨patternOfSlots f, patternEmbedding f⟩ :
          Σ r : ElementaryPattern l (p + 1), Fin (elementaryPatternRank r) ↪ Fin N)
      let F (s : Σ r : ElementaryPattern l (p + 1), Fin (elementaryPatternRank r) ↪ Fin N) :=
        ∏ i, v (s.2 i)
      change _ ≤ ∑ r, ∑ e, F ⟨r, e⟩
      rw [← Fintype.sum_sigma F]
      calc
        _ ≤ ∑ f, F (E f) := by
          apply Finset.sum_le_sum
          intro f _
          let r := patternOfSlots f
          let e := patternEmbedding f
          change (∏ j : Fin (p + 1) × Fin l, z j.1 (f j.1 j.2)) ≤ ∏ i, v (e i)
          have hsplit :
              (∏ j : Fin (p + 1) × Fin l, z j.1 (f j.1 j.2)) =
                ∏ i : Fin (elementaryPatternRank r),
                  ∏ j : {j // patternClasses r j = i}, z j.val.1 (e i) := by
            calc
              _ = ∏ j : Fin (p + 1) × Fin l, z j.1 (e (patternClasses r j)) :=
                prod_congr rfl fun j _ => congrArg (z j.1) (patternEmbedding_apply f j).symm
              _ = ∏ i : Fin (elementaryPatternRank r),
                  ∏ j : {j // patternClasses r j = i}, z j.val.1 (e (patternClasses r j.val)) :=
                (Fintype.prod_fiberwise (patternClasses r)
                  (fun j => z j.1 (e (patternClasses r j)))).symm
              _ = _ := prod_congr rfl fun i _ =>
                prod_congr rfl fun j _ => by rw [j.property]
          rw [hsplit]
          apply Finset.prod_le_prod₀
          · exact fun i _ => Finset.prod_nonneg fun j _ => hz₀ _ _
          · intro i _
            let J := {j // patternClasses r j = i}
            have hchoose : Nonempty J := by
              have hsurj : Function.Surjective (patternClasses r) :=
                (Fintype.equivFin (Quotient r.val)).surjective.comp Quotient.mk_surjective
              obtain ⟨j, hj⟩ := hsurj i
              exact ⟨⟨j, hj⟩⟩
            have hsame (j j' : J) (h : j.val.1 = j'.val.1) : j = j' := by
              have hc := j.property.trans j'.property.symm
              have hq := Quotient.exact ((Fintype.equivFin _).injective hc)
              obtain ⟨⟨a, b⟩, ha⟩ := j
              obtain ⟨⟨a', b'⟩, ha'⟩ := j'
              change a = a' at h
              subst a'
              exact Subtype.ext (Prod.ext rfl (r.property _ hq))
            have hb (j : J) (hj : ∀ j' : J, j ≠ j' → j'.val.1 ≠ 0) :
                (∏ j' : J, z j'.val.1 (e i)) ≤ v (e i) := by
              calc
                _ ≤ ∏ j' ∈ ({j} : Finset J), z j'.val.1 (e i) :=
                  Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
                    (fun j' _ => hz₀ _ _) (fun j' _ hj' => by
                      have hn : j ≠ j' := by simpa [eq_comm] using hj'
                      simpa [z, hj j' hn] using hw₁ (e i))
                _ ≤ _ := by
                  rw [Finset.prod_singleton]
                  unfold z
                  split
                  · rfl
                  · exact hwv _
            by_cases hex : ∃ j : J, j.val.1 = 0
            · obtain ⟨j, hj⟩ := hex
              exact hb j fun j' hne hj' => hne (hsame j j' (hj.trans hj'.symm))
            · obtain ⟨j⟩ := hchoose
              exact hb j fun j' _ hj' => hex ⟨j', hj'⟩
        _ ≤ _ := by
          rw [← Finset.sum_image (g := E) (f := F) (patternAssignment_injective.injOn)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ =>
            Finset.prod_nonneg fun _ _ => hv₀ _

end SymplecticOrthogonal
