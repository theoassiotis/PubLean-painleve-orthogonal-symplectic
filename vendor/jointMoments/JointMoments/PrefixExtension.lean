module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Countable standard-Borel extension for the matrix corners in Proposition 2.11.
The construction follows the checked Ionescu–Tulcea argument in
`OrbitalBeta.Foundations.CoherentExtension`,
with arbitrary state spaces and prescribed finite prefix laws. -/

open Finset MeasureTheory ProbabilityTheory Preorder

namespace JointMoments

@[expose] public noncomputable section

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

private def splitPrefix (n : ℕ) :
    ((i : Iic (n + 1)) → X i) ≃ᵐ (((i : Iic n) → X i) × X (n + 1)) :=
  (MeasurableEquiv.IicProdIoc (Nat.le_succ n)).symm.trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piSingleton n).symm)

private theorem splitPrefix_apply (n : ℕ) (x : (i : Iic (n + 1)) → X i) :
    splitPrefix n x =
      (frestrictLe₂ (Nat.le_succ n) x, x ⟨n + 1, mem_Iic.mpr le_rfl⟩) := rfl

/-- Extend consistent finite initial-segment laws to the countable sequence space. -/
theorem exists_probability_with_prefix_laws
    [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
    (ν : ∀ n : ℕ, ProbabilityMeasure ((i : Iic n) → X i))
    (hν : ∀ n : ℕ, (ν (n + 1) : Measure ((i : Iic (n + 1)) → X i)).map
      (frestrictLe₂ (Nat.le_succ n)) = (ν n : Measure ((i : Iic n) → X i))) :
    ∃ P : ProbabilityMeasure ((n : ℕ) → X n), ∀ n : ℕ,
      (P : Measure ((n : ℕ) → X n)).map (frestrictLe n) = (ν n : Measure ((i : Iic n) → X i)) := by
  let J (n : ℕ) := (ν (n + 1) : Measure ((i : Iic (n + 1)) → X i)).map (splitPrefix n)
  letI (n : ℕ) : IsProbabilityMeasure (J n) := by unfold J; infer_instance
  let κ (n : ℕ) := (J n).condKernel
  letI (n : ℕ) : IsMarkovKernel (κ n) := by unfold κ; infer_instance
  have hfst (n : ℕ) : (J n).fst = (ν n : Measure ((i : Iic n) → X i)) := by
    unfold J
    rw [Measure.fst, Measure.map_map measurable_fst (splitPrefix n).measurable]
    simpa only [Function.comp_def, splitPrefix_apply] using hν n
  have hdis (n : ℕ) : (ν n : Measure ((i : Iic n) → X i)) ⊗ₘ κ n = J n := by
    rw [← hfst n]
    exact Measure.disintegrate _ _
  let μ : Measure ((n : ℕ) → X n) := Kernel.traj κ 0 ∘ₘ (ν 0 : Measure ((i : Iic 0) → X i))
  let hμ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hforward (n : ℕ) :
      μ.map (frestrictLe n) ⊗ₘ κ n = μ.map (fun x => (frestrictLe n x, x (n + 1))) := by
    unfold μ
    rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (by fun_prop),
      Kernel.traj_map_frestrictLe, Measure.comp_assoc, Measure.map_comp _ _ (by fun_prop)]
    congr with x₀ : 1
    rw [Kernel.comp_apply, ← Measure.compProd_eq_comp_prod, Kernel.map_apply _ (by fun_prop),
      Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le n)]
  refine ⟨⟨μ, hμ⟩, fun n => ?_⟩
  change μ.map (frestrictLe n) = (ν n : Measure ((i : Iic n) → X i))
  induction n with
  | zero =>
    unfold μ
    rw [Measure.map_comp _ _ (measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  | succ n ih =>
    apply (splitPrefix n).measurableEmbedding.map_injective
    rw [Measure.map_map (splitPrefix n).measurable (measurable_frestrictLe _)]
    have hsplit : (splitPrefix n) ∘ (frestrictLe (π := X) (n + 1)) =
        fun x => (frestrictLe n x, x (n + 1)) := by
      funext x
      rw [Function.comp_apply, splitPrefix_apply]
      rfl
    rw [hsplit, ← hforward n, ih, hdis n]

end

end JointMoments
