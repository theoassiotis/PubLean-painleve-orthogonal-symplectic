module

public import ExchangeableArrays.FiniteRelabel
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Finite-cylinder transport for the shifted futures in Lemma 2.5. -/

@[expose] public section

open MeasureTheory Set

namespace ExchangeableArrays

theorem prefixProjection_relabel_congr {k N : ℕ} {V : Type*} (a : Array k V)
    {e f : ℕ ↪ ℕ} (h : ∀ i < N, e i = f i) :
    prefixProjection N (relabel e a) = prefixProjection N (relabel f a) :=
  funext fun J => relabel_apply_congr a J.val fun i hi => h i (Finset.mem_range.mp (J.property hi))

theorem cylinder_eq_prefix {k : ℕ} {V : Type*} [MeasurableSpace V]
    {A : Set (Array k V)} (hA : A ∈ measurableCylinders (fun _ : Index k => V)) :
    ∃ (N : ℕ) (B : Set (PrefixIndex k N → V)), MeasurableSet B ∧ A = prefixProjection N ⁻¹' B := by
  classical
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
  let labels := s.biUnion (fun J => J.val)
  let N := labels.sup id + 1
  have hbound (J : s) : J.val.val ⊆ Finset.range N := by
    intro i hi
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le
      (Finset.le_sup (f := id) ((Finset.mem_biUnion).mpr ⟨J.val, J.property, hi⟩))
  let p (x : PrefixIndex k N → V) (J : s) : V := x ⟨J.val, hbound J⟩
  have hp : Measurable p :=
    measurable_pi_iff.mpr fun J => measurable_pi_apply (⟨J.val, hbound J⟩ : PrefixIndex k N)
  refine ⟨N, p ⁻¹' S, hp hS, ?_⟩
  rfl

private theorem exists_shiftPermutation (b N M : ℕ) (hbN : b ≤ N) :
    ∃ (T : ℕ) (σ : Equiv.Perm ℕ), FixesFrom T σ ∧ (∀ i < b, σ i = i) ∧
      ∀ i < M, σ (i + b) = i + N := by
  let f : Fin (b + M) → ℕ := Fin.val
  let g (i : Fin (b + M)) : ℕ := if i.val < b then i.val else i.val + (N - b)
  have hg : Function.Injective g := by
    intro i j h
    apply Fin.ext
    dsimp [g] at h
    split_ifs at h <;> omega
  obtain ⟨T, σ, hσ, h⟩ := exists_finitePermutation_extending_pair f g Fin.val_injective hg
  refine ⟨T, σ, hσ, ?_, ?_⟩
  · intro i hi
    simpa [f, g, hi] using h ⟨i, by omega⟩
  · intro i hi
    have hi' : ¬ i + b < b := by omega
    simpa [f, g, hi', Nat.add_assoc, Nat.add_sub_of_le hbN] using h ⟨i + b, by omega⟩

/-- With the initial event fixed, shifting the future by any number of positions
preserves the restricted law. This is the finite-cylinder form of the joint-law
identity in the paper's proof of Lemma 2.5. -/
theorem map_shift_restrict_prefix_eq {k : ℕ} {V : Type*} [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsFiniteMeasure μ] (hμ : IsExchangeable μ)
    {b N : ℕ} (hbN : b ≤ N) (E : Set (PrefixIndex k b → V)) (hE : MeasurableSet E) :
    (μ.restrict (prefixProjection b ⁻¹' E)).map (relabel (shiftEmbedding b)) =
      (μ.restrict (prefixProjection b ⁻¹' E)).map (relabel (shiftEmbedding N)) := by
  let C := measurableCylinders (fun _ : Index k => V)
  refine Measure.ext_of_generateFrom_of_iUnion C (fun (_ : ℕ) => univ)
    (generateFrom_measurableCylinders (α := fun _ : Index k => V)).symm
    isPiSystem_measurableCylinders (iUnion_const _) (fun _ => univ_mem_measurableCylinders _)
    (fun _ => measure_ne_top _ _) ?_
  intro A hA
  have hAm : MeasurableSet A := MeasurableSet.of_mem_measurableCylinders hA
  obtain ⟨M, B, hB, rfl⟩ := cylinder_eq_prefix hA
  let P := prefixProjection b ⁻¹' E
  let A₀ := relabel (shiftEmbedding b) ⁻¹' (prefixProjection M ⁻¹' B)
  let A₁ := relabel (shiftEmbedding N) ⁻¹' (prefixProjection M ⁻¹' B)
  have h₀ : MeasurableSet A₀ := measurable_relabel _ hAm
  have h₁ : MeasurableSet A₁ := measurable_relabel _ hAm
  have hP : MeasurableSet P := measurable_prefixProjection _ hE
  have hmap_b := Measure.map_apply (μ := μ.restrict P) (measurable_relabel (shiftEmbedding b)) hAm
  have hmap_N := Measure.map_apply (μ := μ.restrict P) (measurable_relabel (shiftEmbedding N)) hAm
  rw [hmap_b, hmap_N, Measure.restrict_apply h₀, Measure.restrict_apply h₁]
  obtain ⟨T, σ, hσ, hfix, hshift⟩ := exists_shiftPermutation b N M hbN
  have hP' : relabel σ.toEmbedding ⁻¹' P = P := by
    ext a
    change prefixProjection b (relabel σ.toEmbedding a) ∈ E ↔ prefixProjection b a ∈ E
    have hproj : prefixProjection b (relabel σ.toEmbedding a) = prefixProjection b a := by
      funext J
      change relabel σ.toEmbedding a J.val = a J.val
      have he : relabel (Function.Embedding.refl ℕ) a J.val = a J.val := by
        apply congrArg a
        apply Subtype.ext
        simp
      rw [← he]
      exact relabel_apply_congr a J.val fun i hi => hfix i (Finset.mem_range.mp (J.property hi))
    rw [hproj]
  have hA' : relabel σ.toEmbedding ⁻¹' A₀ = A₁ := by
    ext a
    change prefixProjection M (relabel (shiftEmbedding b) (relabel σ.toEmbedding a)) ∈ B ↔
      prefixProjection M (relabel (shiftEmbedding N) a) ∈ B
    rw [relabel_relabel, prefixProjection_relabel_congr (N := M) a
      (f := shiftEmbedding N) (fun i hi => hshift i hi)]
  change μ (A₀ ∩ P) = μ (A₁ ∩ P)
  nth_rw 1 [← hμ T σ hσ]
  rw [Measure.map_apply (measurable_relabel _) (h₀.inter hP), preimage_inter, hA', hP']

theorem measurePreserving_shift {k : ℕ} {V : Type*} [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsFiniteMeasure μ] (hμ : IsExchangeable μ) (N : ℕ) :
    MeasurePreserving (relabel (shiftEmbedding N)) μ μ := by
  refine ⟨measurable_relabel _, ?_⟩
  have h := map_shift_restrict_prefix_eq μ hμ (Nat.zero_le N) univ MeasurableSet.univ
  have hzero : relabel (k := k) (V := V) (shiftEmbedding 0) = id := by
    funext a J
    apply congrArg a
    apply Subtype.ext
    have he : shiftEmbedding 0 = Function.Embedding.refl ℕ := by ext i; simp [shiftEmbedding]
    simp [he]
  simpa only [preimage_univ, Measure.restrict_univ, hzero, Measure.map_id] using h.symm

end ExchangeableArrays
