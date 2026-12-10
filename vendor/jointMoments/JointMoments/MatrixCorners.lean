module

public import JointMoments.PrefixExtension
public import OV.HermitianSpaces

/-! Realising the consistent finite Hermitian laws of Proposition 2.11.
The corners and restrictions come from Random Entire via the pinned Orbital
Beta compatibility package. The countable extension assembles the actual
matrix entries before the diagonal sequence is taken. -/

open Finset MeasureTheory Preorder
open OV.MatrixModel

namespace JointMoments

@[expose] public noncomputable section

private def cornerPrefix (n : ℕ) (A : Hermitian (n + 1)) (i : Iic n) :
    Hermitian (i.val + 1) :=
  restrict (Nat.succ_le_succ (mem_Iic.mp i.property)) A

private theorem measurable_cornerPrefix (n : ℕ) : Measurable (cornerPrefix n) :=
  Measurable.of_eval fun _ => (continuous_restrict _).measurable

private def assembleCornerSequence (r : ∀ n : ℕ, Hermitian (n + 1)) : InfiniteHermitian :=
  ⟨fun i j => (r (max i j)).val ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩, by
      apply Matrix.IsHermitian.ext
      intro i j
      have he (k l : ℕ) (h : k = l) (hik : i < k + 1) (hjk : j < k + 1)
          (hil : i < l + 1) (hjl : j < l + 1) :
          (r k).val ⟨j, hjk⟩ ⟨i, hik⟩ = (r l).val ⟨j, hjl⟩ ⟨i, hil⟩ := by
        subst l
        rfl
      change star ((r (max j i)).val ⟨j, _⟩ ⟨i, _⟩) = (r (max i j)).val ⟨i, _⟩ ⟨j, _⟩
      exact (congrArg star (he _ _ (max_comm j i) _ _ _ _)).trans ((r (max i j)).property.apply _ _)⟩

private theorem measurable_assembleCornerSequence : Measurable assembleCornerSequence := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
    (measurable_subtype_coe.comp (measurable_pi_apply (max i j))))

private theorem corner_assembleCornerSequence (r : ∀ n : ℕ, Hermitian (n + 1)) (n : ℕ)
    (hr : ∀ i : Iic n, r i.val = cornerPrefix n (r n) i) :
    corner (n + 1) (assembleCornerSequence r) = r n := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  let k : Iic n := ⟨max i.val j.val, mem_Iic.mpr (max_le (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ j.isLt))⟩
  have he := congrArg Subtype.val (hr k)
  change (r k.val).val _ _ = _
  rw [he]
  rfl

/-- Kolmogorov extension of adjacent consistent Hermitian corners. -/
theorem exists_hermitian_probability_with_corners
    (ν : ∀ n : ℕ, ProbabilityMeasure (Hermitian (n + 1)))
    (hν : ∀ n : ℕ, (ν (n + 1) : Measure (Hermitian (n + 2))).map
      (restrict (Nat.le_succ (n + 1))) = (ν n : Measure (Hermitian (n + 1)))) :
    ∃ P : ProbabilityMeasure InfiniteHermitian, ∀ n : ℕ,
      (P : Measure InfiniteHermitian).map (corner (n + 1)) = (ν n : Measure (Hermitian (n + 1))) := by
  let νprefix (n : ℕ) := (ν n).map (cornerPrefix n)
  have hprefix (n : ℕ) :
      (νprefix (n + 1)).toMeasure.map
        (frestrictLe₂ (π := fun k => Hermitian (k + 1)) (Nat.le_succ n)) = (νprefix n).toMeasure := by
    unfold νprefix
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_frestrictLe₂ (X := fun k => Hermitian (k + 1)) _)
        (measurable_cornerPrefix _), ← hν n,
      Measure.map_map (measurable_cornerPrefix _) (continuous_restrict _).measurable]
    rfl
  let emptyHermitian (n : ℕ) : Nonempty (Hermitian (n + 1)) := ⟨⟨0, by simp⟩⟩
  obtain ⟨P, hP⟩ := exists_probability_with_prefix_laws
    (X := fun k => Hermitian (k + 1)) νprefix hprefix
  have hEval (n : ℕ) :
      P.toMeasure.map (fun r => r n) = (ν n).toMeasure := by
    let i : Iic n := ⟨n, mem_Iic.mpr le_rfl⟩
    have he := congrArg (Measure.map (fun x => x i)) (hP n)
    unfold νprefix at he
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_pi_apply i) (measurable_cornerPrefix _),
      Measure.map_map (measurable_pi_apply i)
        (measurable_frestrictLe (X := fun k => Hermitian (k + 1)) n)] at he
    change P.toMeasure.map (fun r => r n) = (ν n).toMeasure.map id at he
    simpa only [Measure.map_id] using he
  refine ⟨P.map assembleCornerSequence, fun n => ?_⟩
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_corner _) measurable_assembleCornerSequence]
  have hprop : MeasurableSet {x : (i : Iic n) → Hermitian (i.val + 1) |
      ∀ i : Iic n, x i = cornerPrefix n (x ⟨n, mem_Iic.mpr le_rfl⟩) i} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_eq_fun (measurable_pi_apply i)
    exact (measurable_pi_apply i).comp ((measurable_cornerPrefix n).comp
      (measurable_pi_apply (⟨n, mem_Iic.mpr le_rfl⟩ : Iic n)))
  have hae : ∀ᵐ r ∂P.toMeasure, ∀ i : Iic n, r i.val = cornerPrefix n (r n) i := by
    apply (ae_map_iff (measurable_frestrictLe (X := fun k => Hermitian (k + 1)) n).aemeasurable hprop).mp
    rw [hP n]
    unfold νprefix
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (measurable_cornerPrefix n).aemeasurable hprop).mpr
    exact Filter.Eventually.of_forall fun _ _ => rfl
  rw [← hEval n]
  exact Measure.map_congr (hae.mono fun r hr => corner_assembleCornerSequence r n hr)

end

end JointMoments
