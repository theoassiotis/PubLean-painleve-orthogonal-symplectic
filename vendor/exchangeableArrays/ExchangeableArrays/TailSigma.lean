module

public import ExchangeableArrays.Section2Statements
public import ExchangeableArrays.ShiftLaws
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! Proposition 2.6. Approximate invariant events by cylinders, then take the
limsup of their shifted inverse images. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff

namespace ExchangeableArrays

theorem relabel_shift_zero {k : ℕ} {V : Type*} :
    relabel (k := k) (V := V) (shiftEmbedding 0) = id := by
  have he : shiftEmbedding 0 = Function.Embedding.refl ℕ := by ext i; simp [shiftEmbedding]
  funext a J
  apply congrArg a
  apply Subtype.ext
  simp [he]

theorem relabel_shift_succ {k n : ℕ} {V : Type*} (a : Array k V) :
    relabel (shiftEmbedding (n + 1)) a =
      relabel (shiftEmbedding n) (relabel (shiftEmbedding 1) a) := by
  rw [relabel_relabel]
  congr 2

private theorem exists_prefixCylinder_measure_symmDiff_lt {k : ℕ} {V : Type*}
    [MeasurableSpace V] (μ : Measure (Array k V)) [IsFiniteMeasure μ]
    {A : Set (Array k V)} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (B : Set (PrefixIndex k N → V)), MeasurableSet B ∧
      μ ((prefixProjection N ⁻¹' B) ∆ A) < ε := by
  let C := measurableCylinders (fun _ : Index k => V)
  have hring : IsSetRing C := ⟨empty_mem_measurableCylinders _,
    fun _ _ hs ht => union_mem_measurableCylinders hs ht,
    fun _ _ hs ht => sdiff_mem_measurableCylinders hs ht⟩
  have hcover : ∃ D : Set (Set (Array k V)), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨W, hW, hWA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    hring hcover (generateFrom_measurableCylinders (α := fun _ : Index k => V)).symm hA hε
  obtain ⟨N, B, hB, rfl⟩ := cylinder_eq_prefix hW
  exact ⟨N, B, hB, hWA⟩

/-- An exchangeable event is invariant under the one-step shift modulo null sets. -/
theorem ae_preimage_shift_eq_of_exchangeable {k : ℕ} {V : Type*} [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsFiniteMeasure μ] (hμ : IsExchangeable μ)
    {A : Set (Array k V)} (hA : MeasurableSet[exchangeableSigma] A) :
    relabel (shiftEmbedding 1) ⁻¹' A =ᵐ[μ] A := by
  let S := relabel (k := k) (V := V) (shiftEmbedding 1)
  rw [← measure_symmDiff_eq_zero_iff]
  by_contra hne
  let ε := μ ((S ⁻¹' A) ∆ A) / 2
  have hε : 0 < ε := ENNReal.half_pos hne
  have hAm : MeasurableSet A := exchangeableSigma_le _ hA
  obtain ⟨N, B, hB, hW⟩ := exists_prefixCylinder_measure_symmDiff_lt μ hAm hε
  let W := prefixProjection N ⁻¹' B
  have hWm : MeasurableSet W := measurable_prefixProjection _ hB
  have hAW : μ (A ∆ W) < ε := by simpa only [symmDiff_comm A W] using hW
  have hSAW : μ ((S ⁻¹' A) ∆ (S ⁻¹' W)) = μ (A ∆ W) := by
    rw [← preimage_symmDiff]
    exact (measurePreserving_shift μ hμ 1).measure_preimage (hAm.symmDiff hWm).nullMeasurableSet
  have hSWA : μ ((S ⁻¹' W) ∆ A) = μ (W ∆ A) := by
    have hinv : relabel (prefixCycle N).toEmbedding ⁻¹' A = A :=
      ((MeasurableSpace.measurableSet_iInf.mp hA (N + 1)) : MeasurableSet[exchangeableAt (N + 1)] A).2
        (prefixCycle N) (prefixCycle_fixesFrom N)
    change μ ((relabel (shiftEmbedding 1) ⁻¹' (prefixProjection N ⁻¹' B)) ∆ A) = _
    calc
      _ = μ (relabel (prefixCycle N).toEmbedding ⁻¹' (W ∆ A)) := by
        rw [preimage_symmDiff, hinv, preimage_shift_eq_prefixCycle]
      _ = _ := (⟨measurable_relabel _, hμ _ _ (prefixCycle_fixesFrom N)⟩ :
        MeasurePreserving (relabel (prefixCycle N).toEmbedding) μ μ).measure_preimage
          (hWm.symmDiff hAm).nullMeasurableSet
  have hlt := (measure_symmDiff_le (S ⁻¹' A) (S ⁻¹' W) A).trans_lt
    (ENNReal.add_lt_add (hSAW.trans_lt hAW) (hSWA.trans_lt hW))
  exact (lt_irrefl _) (hlt.trans_le (ENNReal.add_halves _).le)

/-- The exchangeable and tail σ-algebras agree modulo null events.
This is Proposition 2.6 with its original cylinder and limsup proof. -/
theorem proposition2_6 : Proposition2_6.{u_1} := by
  intro k V _ μ _ hμ A hA
  let T (n : ℕ) := relabel (k := k) (V := V) (shiftEmbedding n) ⁻¹' A
  let B := ⋂ n : ℕ, ⋃ m : ℕ, T (n + m)
  have hAm : MeasurableSet A := exchangeableSigma_le _ hA
  have hT (n : ℕ) : MeasurableSet[tailAt n] (T n) := ⟨A, hAm, rfl⟩
  have htail : MeasurableSet[tailSigma] B := by
    refine MeasurableSpace.measurableSet_iInf.mpr fun b => ?_
    have hB : B = ⋂ n : ℕ, ⋃ m : ℕ, T (b + n + m) := by
      ext a
      simp only [B, mem_iInter, mem_iUnion]
      refine ⟨fun h n => h (b + n), fun h n => ?_⟩
      obtain ⟨m, hm⟩ := h n
      exact ⟨b + m, by simpa [Nat.add_left_comm, Nat.add_assoc] using hm⟩
    rw [hB]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
      tailAt_antitone (by omega : b ≤ b + n + m) _ (hT _)
  have hshift := ae_preimage_shift_eq_of_exchangeable μ hμ hA
  have hTae (n : ℕ) : T n =ᵐ[μ] A := by
    induction n with
    | zero => simp [T, relabel_shift_zero]
    | succ n ih =>
      have hpre : (relabel (shiftEmbedding 1) ⁻¹' T n) =ᵐ[μ]
          (relabel (shiftEmbedding 1) ⁻¹' A) :=
        (measurePreserving_shift μ hμ 1).quasiMeasurePreserving.ae
          (p := fun a => T n a = A a) ih
      have hs : T (n + 1) = relabel (shiftEmbedding 1) ⁻¹' T n := by
        ext a
        exact iff_of_eq (congrArg (fun a => a ∈ A) (relabel_shift_succ a))
      rw [hs]
      exact hpre.trans hshift
  refine ⟨B, htail, ?_⟩
  have hall : ∀ᵐ a ∂μ, ∀ n, a ∈ T n ↔ a ∈ A := ae_all_iff.mpr fun n => (hTae n).mono fun _ h => iff_of_eq h
  filter_upwards [hall] with a ha
  apply propext
  simp [B, ha]

theorem condExp_tailSigma_ae_eq_exchangeableSigma {k : ℕ} {V : Type*} [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    {f : Array k V → ℝ} (hf : Integrable f μ) :
    μ[f | tailSigma] =ᵐ[μ] μ[f | exchangeableSigma] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq exchangeableSigma_le hf
    (fun _ _ _ => integrable_condExp.integrableOn) (fun A hA _ => ?_)
    (stronglyMeasurable_condExp.mono tailSigma_le_exchangeableSigma).aestronglyMeasurable
  obtain ⟨B, hB, hAB⟩ := proposition2_6 k V μ hμ A hA
  rw [setIntegral_congr_set hAB, setIntegral_congr_set (f := f) hAB]
  exact setIntegral_condExp tailSigma_le hf hB

end ExchangeableArrays
