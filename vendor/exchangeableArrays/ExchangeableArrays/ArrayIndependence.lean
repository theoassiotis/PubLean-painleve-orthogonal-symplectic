module

public import ExchangeableArrays.TailIndependence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Lemma 2.5 and Theorem 2.3. Use a prefix event versus a future event,
relocate the disjoint finite blocks, and transfer from the tail σ-algebra. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace ExchangeableArrays

private theorem indicator_inter_one {Ω : Type*} (A C : Set Ω) :
    (A ∩ C).indicator (fun _ => (1 : ℝ)) =
      A.indicator (fun _ => (1 : ℝ)) * C.indicator (fun _ => (1 : ℝ)) := by
  classical
  funext a
  by_cases ha : a ∈ A <;> by_cases hc : a ∈ C <;> simp [ha, hc]

theorem condExp_prefix_inter_tail_ae_eq_mul {k : ℕ} {V : Type*} [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    (b : ℕ) (E : Set (PrefixIndex k b → V)) (hE : MeasurableSet E)
    {C : Set (Array k V)} (hC : MeasurableSet[tailAt b] C) :
    μ⟦(prefixProjection b ⁻¹' E) ∩ C | tailSigma⟧ =ᵐ[μ]
      μ⟦prefixProjection b ⁻¹' E | tailSigma⟧ * μ⟦C | tailSigma⟧ := by
  let A := prefixProjection b ⁻¹' E
  let X := A.indicator (fun _ => (1 : ℝ))
  let Y := C.indicator (fun _ => (1 : ℝ))
  let g := μ[X | tailSigma]
  have hXi : MemLp X 2 μ :=
    memLp_indicator_const _ (measurable_prefixProjection _ hE).nullMeasurableSet _ (Or.inr (measure_ne_top _ _))
  have hYi : MemLp Y 2 μ :=
    memLp_indicator_const _ (tailAt_le b _ hC).nullMeasurableSet _ (Or.inr (measure_ne_top _ _))
  have hYm : StronglyMeasurable[tailAt b] Y := stronglyMeasurable_const.indicator hC
  have hgi : MemLp g 2 μ := hXi.condExp (by norm_num)
  change μ[(A ∩ C).indicator (fun _ => (1 : ℝ)) | tailSigma] =ᵐ[μ] g * μ[Y | tailSigma]
  rw [indicator_inter_one]
  change μ[X * Y | tailSigma] =ᵐ[μ] g * μ[Y | tailSigma]
  have hpull : μ[X * Y | tailAt b] =ᵐ[μ] g * Y :=
    (condExp_mul_of_stronglyMeasurable_right hYm (hXi.integrable_mul hYi)
      (hXi.integrable (by norm_num))).trans
        ((condExp_prefix_ae_eq_tailSigma μ hμ b E hE).mul (EventuallyEq.rfl))
  exact (condExp_condExp_of_le (iInf_le _ b) (tailAt_le b)).symm.trans
    ((condExp_congr_ae hpull).trans
      (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        (hgi.integrable_mul hYi) (hYi.integrable (by norm_num))))

private theorem setIntegral_indicator_eq_measureReal_inter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A S : Set Ω} (hA : MeasurableSet A) :
    (∫ a in S, A.indicator (fun _ => (1 : ℝ)) a ∂μ) = μ.real (A ∩ S) := by
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply hA]
  rfl

/-- Conditional probabilities over the tail are unchanged by a finite relabelling. -/
theorem condExp_relabeled_ae_eq_tailSigma {k : ℕ} {V : Type*} [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    {T : ℕ} {σ : Equiv.Perm ℕ} (hσ : FixesFrom T σ)
    {A : Set (Array k V)} (hA : MeasurableSet A) :
    μ⟦relabel σ.toEmbedding ⁻¹' A | tailSigma⟧ =ᵐ[μ] μ⟦A | tailSigma⟧ := by
  let r := relabel (k := k) (V := V) σ.toEmbedding
  have hr := measurable_relabel (k := k) (V := V) σ.toEmbedding
  have hpre : MeasurableSet (r ⁻¹' A) := hr hA
  refine (ae_eq_condExp_of_forall_setIntegral_eq tailSigma_le
    ((integrable_const (1 : ℝ)).indicator hpre)
    (fun _ _ _ => integrable_condExp.integrableOn) (fun S hS _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hsfix : r ⁻¹' S = S :=
    ((MeasurableSpace.measurableSet_iInf.mp (tailSigma_le_exchangeableSigma _ hS) T) :
      MeasurableSet[exchangeableAt T] S).2 σ hσ
  rw [setIntegral_condExp tailSigma_le ((integrable_const (1 : ℝ)).indicator hA) hS,
    setIntegral_indicator_eq_measureReal_inter hA, setIntegral_indicator_eq_measureReal_inter hpre]
  have heq : μ (r ⁻¹' (A ∩ S)) = μ (A ∩ S) :=
    (⟨hr, hμ _ _ hσ⟩ : MeasurePreserving r μ μ).measure_preimage
      (hA.inter (tailSigma_le _ hS)).nullMeasurableSet
  rw [preimage_inter, hsfix] at heq
  simp only [measureReal_def, heq]

/-- A coordinate whose labels lie beyond the cutoff is measurable in its future σ-algebra. -/
theorem measurable_coordinate_tailAt {k : ℕ} {V : Type*} [MeasurableSpace V]
    {b : ℕ} (J : Index k) (hb : ∀ i ∈ J.val, b ≤ i) :
    Measurable[tailAt b] (fun a : Array k V => a J) := by
  let L := J.val.image fun i => i - b
  have hcard : L.card = J.val.card := Finset.card_image_of_injOn fun i hi j hj hij => by
    have hbi : b ≤ i := hb i hi
    have hbj : b ≤ j := hb j hj
    omega
  let I : Index k := ⟨L, by simpa only [hcard] using J.property⟩
  have hIJ : I.map (shiftEmbedding b) = J := by
    apply Subtype.ext
    change L.map (shiftEmbedding b) = J.val
    rw [Finset.map_eq_image, Finset.image_image]
    calc
      _ = J.val.image id := Finset.image_congr fun i hi => Nat.sub_add_cancel (hb i hi)
      _ = _ := Finset.image_id
  have heval (a : Array k V) : relabel (shiftEmbedding b) a I = a J :=
    congrArg a hIJ
  rw [show (fun a : Array k V => a J) = (fun a : Array k V => a I) ∘ relabel (shiftEmbedding b)
    from funext fun a => (heval a).symm]
  exact (measurable_pi_apply I).comp (fun B hB => ⟨B, hB, rfl⟩)

private theorem exists_permutation_move_disjoint {s t : Finset ℕ} (hst : Disjoint s t) {b : ℕ}
    (hs : s ⊆ Finset.range b) :
    ∃ (T : ℕ) (σ : Equiv.Perm ℕ), FixesFrom T σ ∧ (∀ i ∈ s, σ i = i) ∧ ∀ i ∈ t, b ≤ σ i := by
  classical
  let f : (s ∪ t : Finset ℕ) → ℕ := Subtype.val
  let g (i : (s ∪ t : Finset ℕ)) : ℕ := if i.val ∈ s then i.val else i.val + b
  have hg : Function.Injective g := by
    intro i j h
    apply Subtype.ext
    by_cases hi : i.val ∈ s <;> by_cases hj : j.val ∈ s <;>
      simp only [g, hi, hj, ite_true, ite_false] at h
    · exact h
    · have := Finset.mem_range.mp (hs hi)
      omega
    · have := Finset.mem_range.mp (hs hj)
      omega
    · omega
  obtain ⟨T, σ, hσ, h⟩ := exists_finitePermutation_extending_pair f g Subtype.val_injective hg
  refine ⟨T, σ, hσ, ?_, ?_⟩
  · intro i hi
    simpa [f, g, hi] using h ⟨i, Finset.mem_union_left _ hi⟩
  · intro i hi
    have hs' : i ∉ s := fun hsi => (Finset.disjoint_left.mp hst) hsi hi
    have he : σ i = i + b := by
      simpa [f, g, hs'] using h ⟨i, Finset.mem_union_right _ hi⟩
    omega

/-- A coordinate is independent, given the tail, of any finite event formed
from coordinates on labels disjoint from its own. The permutation fixes the
first coordinate and moves the other finitely many labels beyond its cutoff. -/
theorem condExp_coordinate_inter_ae_eq_mul {ι : Type*} {k : ℕ} {V : Type*} [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    (I : Index k) (D : Set V) (hD : MeasurableSet D)
    (S : Finset ι) (J : ι → Index k) (E : ι → Set V)
    (hE : ∀ j ∈ S, MeasurableSet (E j)) (hIJ : ∀ j ∈ S, Disjoint I.val (J j).val) :
    μ⟦((fun a => a I) ⁻¹' D) ∩ (⋂ j ∈ S, (fun a => a (J j)) ⁻¹' E j) | tailSigma⟧ =ᵐ[μ]
      μ⟦(fun a => a I) ⁻¹' D | tailSigma⟧ *
        μ⟦⋂ j ∈ S, (fun a => a (J j)) ⁻¹' E j | tailSigma⟧ := by
  classical
  let b := I.val.sup id + 1
  have hb : I.val ⊆ Finset.range b := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  let U := S.biUnion (fun j => (J j).val)
  have hU : Disjoint I.val U := by
    apply Finset.disjoint_left.mpr
    intro i hi h'
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp h'
    exact (Finset.disjoint_left.mp (hIJ j hj)) hi hij
  obtain ⟨T, σ, hσ, hfix, hmove⟩ := exists_permutation_move_disjoint hU hb
  let r := relabel (k := k) (V := V) σ.toEmbedding
  let A : Set (Array k V) := (fun a => a I) ⁻¹' D
  let C : Set (Array k V) := ⋂ j ∈ S, (fun a => a (J j)) ⁻¹' E j
  have hA : MeasurableSet A := (measurable_pi_apply I) hD
  have hC : MeasurableSet C := MeasurableSet.biInter S.countable_toSet fun j hj =>
    (measurable_pi_apply (J j)) (hE j hj)
  have hAr : r ⁻¹' A = A := by
    ext a
    change relabel σ.toEmbedding a I ∈ D ↔ a I ∈ D
    have h := relabel_apply_congr a I (e := σ.toEmbedding) (f := Function.Embedding.refl ℕ)
      (fun i hi => hfix i hi)
    have hrefl : relabel (Function.Embedding.refl ℕ) a I = a I := by
      apply congrArg a
      apply Subtype.ext
      simp
    rw [h, hrefl]
  have hCr : MeasurableSet[tailAt b] (r ⁻¹' C) := by
    simp only [C, preimage_iInter, preimage_preimage]
    refine MeasurableSet.biInter S.countable_toSet fun j hj => ?_
    change MeasurableSet[tailAt b] ((fun a => a ((J j).map σ.toEmbedding)) ⁻¹' E j)
    apply measurable_coordinate_tailAt _ _ (hE j hj)
    intro i hi
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
    exact hmove i' (Finset.mem_biUnion.mpr ⟨j, hj, hi'⟩)
  let B : Set (PrefixIndex k b → V) := (fun x => x ⟨I, hb⟩) ⁻¹' D
  have hB : MeasurableSet B := (measurable_pi_apply _) hD
  have hAB : A = prefixProjection b ⁻¹' B := rfl
  change μ⟦A ∩ C | tailSigma⟧ =ᵐ[μ] μ⟦A | tailSigma⟧ * μ⟦C | tailSigma⟧
  calc
    _ =ᵐ[μ] μ⟦A ∩ (r ⁻¹' C) | tailSigma⟧ := by
      have h := (condExp_relabeled_ae_eq_tailSigma μ hμ hσ (hA.inter hC)).symm
      change μ⟦A ∩ C | tailSigma⟧ =ᵐ[μ] μ⟦r ⁻¹' (A ∩ C) | tailSigma⟧ at h
      rwa [preimage_inter, hAr] at h
    _ =ᵐ[μ] μ⟦A | tailSigma⟧ * μ⟦r ⁻¹' C | tailSigma⟧ := by
      rw [hAB]
      exact condExp_prefix_inter_tail_ae_eq_mul μ hμ b B hB hCr
    _ =ᵐ[μ] _ := EventuallyEq.rfl.mul (condExp_relabeled_ae_eq_tailSigma μ hμ hσ hC)

theorem iCondIndepFun_tailSigma {ι : Type*} {k : ℕ} {V : Type*}
    [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    (J : ι → Index k) (hJ : Pairwise (fun i j => Disjoint (J i).val (J j).val)) :
    iCondIndepFun tailSigma tailSigma_le (fun i a => a (J i)) μ := by
  classical
  apply (iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ _ (fun i => measurable_pi_apply (J i))).mpr
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro E _
    have hempty : (⋂ i ∈ (∅ : Finset ι), (fun a : Array k V => a (J i)) ⁻¹' E i) = univ := by
      ext a
      simp
    rw [hempty, Finset.prod_empty, Set.indicator_univ]
    exact (condExp_const (μ := μ) (m := tailSigma) tailSigma_le (1 : ℝ)).eventuallyEq
  | @insert i S hi ih =>
    intro E hE
    have hEi := hE i (Finset.mem_insert_self _ _)
    have hES (j : ι) (hj : j ∈ S) := hE j (Finset.mem_insert_of_mem hj)
    have hp := condExp_coordinate_inter_ae_eq_mul μ hμ (J i) (E i) hEi S J E hES
      (fun j hj => hJ (fun h => hi (h ▸ hj)))
    have hsets : (⋂ j ∈ insert i S, (fun a : Array k V => a (J j)) ⁻¹' E j) =
        (fun a => a (J i)) ⁻¹' E i ∩ ⋂ j ∈ S, (fun a => a (J j)) ⁻¹' E j := by
      ext a
      simp only [mem_iInter, Finset.mem_insert, mem_inter_iff]
      refine ⟨fun h => ⟨h i (Or.inl rfl), fun j hj => h j (Or.inr hj)⟩, ?_⟩
      rintro ⟨h₁, h₂⟩ j (rfl | hj)
      · exact h₁
      · exact h₂ j hj
    rw [hsets, Finset.prod_insert hi]
    exact hp.trans (EventuallyEq.rfl.mul (ih hES))

/-- Lemma 2.5 for the intervals in the paper. -/
theorem lemma2_5 : Lemma2_5.{u_1} := by
  rintro k V _ _ μ _ hμ c J _ hc hJ
  apply iCondIndepFun_tailSigma μ hμ J
  intro i j hij
  simp only [hJ]
  have hordered (i j : ℕ) (hij : i < j) : Disjoint (Finset.Ico (c i) (c (i + 1))) (Finset.Ico (c j) (c (j + 1))) := by
    apply Finset.disjoint_left.mpr
    intro n hi hj
    exact (not_lt_of_ge ((hc.monotone (Nat.succ_le_of_lt hij)).trans (Finset.mem_Ico.mp hj).1))
      (Finset.mem_Ico.mp hi).2
  obtain h | h := lt_or_gt_of_ne hij
  · exact hordered _ _ h
  · exact (hordered _ _ h).symm

theorem iCondIndepFun_exchangeableSigma {ι : Type*} {k : ℕ} {V : Type*}
    [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    (J : ι → Index k) (hJ : Pairwise (fun i j => Disjoint (J i).val (J j).val)) :
    iCondIndepFun exchangeableSigma exchangeableSigma_le (fun i a => a (J i)) μ := by
  classical
  have hfun (i : ι) : Measurable (fun a : Array k V => a (J i)) := measurable_pi_apply _
  have htail := (iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ _ hfun).mp
    (iCondIndepFun_tailSigma μ hμ J hJ)
  apply (iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ _ hfun).mpr
  intro S E hE
  let A (i : ι) : Set (Array k V) := (fun a : Array k V => a (J i)) ⁻¹' E i
  have hA (i : ι) (hi : i ∈ S) : MeasurableSet (A i) := hfun i (hE i hi)
  have hInter : MeasurableSet (⋂ i ∈ S, A i) := MeasurableSet.biInter S.countable_toSet hA
  have hIeq := condExp_tailSigma_ae_eq_exchangeableSigma μ hμ ((integrable_const (1 : ℝ)).indicator hInter)
  apply hIeq.symm.trans
  refine (htail S hE).trans ?_
  have hterm : ∀ᵐ a ∂μ, ∀ i : S,
      (μ⟦A i.val | tailSigma⟧) a = (μ⟦A i.val | exchangeableSigma⟧) a :=
    ae_all_iff.mpr fun i => condExp_tailSigma_ae_eq_exchangeableSigma μ hμ
      ((integrable_const (1 : ℝ)).indicator (hA i.val i.property))
  filter_upwards [hterm] with a ha
  simpa only [Finset.prod_apply] using
    (Finset.prod_congr rfl fun i hi => ha ⟨i, hi⟩)

/-- Theorem 2.3 with the paper's direct shifted-tail proof. -/
theorem theorem2_3 : Theorem2_3.{u_1} := by
  intro k _ V _ _ μ _ hμ J hJ
  exact iCondIndepFun_exchangeableSigma μ hμ J hJ

end ExchangeableArrays
