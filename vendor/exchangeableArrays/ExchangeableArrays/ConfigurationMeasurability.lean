import JointMoments.ConfigurationFromISDE
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Configuration series via increasing finite windows of the punctured line. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace ExchangeableArrays

noncomputable section

private def windowLower (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private theorem windowLower_pos (m : ℕ) : 0 < windowLower m := by
  unfold windowLower
  positivity

private def windowUpper (m : ℕ) : ℝ := (m : ℝ) + 1

private theorem mem_configuration_tail (C : JointMoments.Configuration) (m : ℕ) (x : ℝ) :
    x ∈ C.tail (windowLower m) (windowLower_pos m) ↔ x ∈ C.points ∧ windowLower m < |x| := by
  simp only [JointMoments.Configuration.tail, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private def tailPointEmbedding (C : JointMoments.Configuration) (m : ℕ) :
    ↥(C.tail (windowLower m) (windowLower_pos m)) ↪ C.points where
  toFun x := ⟨x.val, ((mem_configuration_tail C m x.val).mp x.property).1⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : C.points => z.val) h

private def pointWindow (C : JointMoments.Configuration) (m : ℕ) : Finset C.points :=
  ((C.tail (windowLower m) (windowLower_pos m)).attach.filter
    (fun x => |x.val| < windowUpper m)).map (tailPointEmbedding C m)

private theorem mem_pointWindow (C : JointMoments.Configuration) (m : ℕ) (x : C.points) :
    x ∈ pointWindow C m ↔ windowLower m < |x.val| ∧ |x.val| < windowUpper m := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hy' := ((mem_configuration_tail C m y.val).mp y.property).2
    exact ⟨hy', (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨ha, hb⟩
    let y : ↥(C.tail (windowLower m) (windowLower_pos m)) :=
      ⟨x.val, (mem_configuration_tail C m x.val).mpr ⟨x.property, ha⟩⟩
    exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb⟩, Subtype.ext rfl⟩

private theorem tendsto_pointWindow (C : JointMoments.Configuration) :
    Tendsto (pointWindow C) atTop atTop := by
  apply tendsto_atTop.mpr
  intro T
  have hx (x : C.points) : ∀ᶠ m : ℕ in atTop, x ∈ pointWindow C m := by
    have hp : 0 < |x.val| := abs_pos.mpr fun h => C.zero_not_mem (h ▸ x.property)
    have hL : Tendsto windowLower atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨k, hk⟩ := exists_nat_gt |x.val|
    filter_upwards [hL.eventually (gt_mem_nhds hp), eventually_ge_atTop k] with m hm hk'
    apply (mem_pointWindow C m x).mpr
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk'
    exact ⟨hm, by unfold windowUpper; linarith⟩
  classical
  induction T using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => empty_subset _
  | @insert x t hx' ih =>
    filter_upwards [hx x, ih] with m hm ht
    exact insert_subset hm ht

private theorem measurable_sum_pointWindow (f : ℝ → ℝ) (hf : Measurable f) (m : ℕ) :
    Measurable (fun C : JointMoments.Configuration => ∑ x ∈ pointWindow C m, f x.val) := by
  let S : Set ℝ := {x | windowLower m < |x| ∧ |x| < windowUpper m}
  have ha : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  have hS : MeasurableSet S := (measurableSet_lt measurable_const ha).inter
    (measurableSet_lt ha measurable_const)
  have hM := JointMoments.measurable_pointTestSum (windowLower m) (windowUpper m) (windowLower_pos m)
      (S.indicator f) (hf.indicator hS) (fun x hx => Set.indicator_of_notMem (s := S) hx f)
  convert hM using 1
  funext C
  unfold pointWindow JointMoments.Configuration.pointTestSum
  rw [Finset.sum_map, Finset.sum_filter]
  calc
    _ = ∑ x ∈ (C.tail (windowLower m) (windowLower_pos m)).attach, S.indicator f x.val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx := ((mem_configuration_tail C m x.val).mp x.property).2
      change (if |x.val| < windowUpper m then f x.val else 0) = S.indicator f x.val
      by_cases h : |x.val| < windowUpper m <;> simp [S, hx, h]
    _ = _ := Finset.sum_attach _ _

/-- Absolute summability over the unlabelled configuration is a measurable event. -/
theorem measurableSet_summable_configuration (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurableSet {C : JointMoments.Configuration | Summable (fun x : C.points => f x.val)} := by
  have he : {C : JointMoments.Configuration | Summable (fun x : C.points => f x.val)} =
      ⋃ k : ℕ, ⋂ m : ℕ, {C | ∑ x ∈ pointWindow C m, |f x.val| ≤ (k : ℝ)} := by
    ext C
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_ge (∑' x : C.points, |f x.val|)
      exact ⟨k, fun m => (h.abs.sum_le_tsum (pointWindow C m) (fun _ _ => abs_nonneg _)).trans hk⟩
    · rintro ⟨k, hk⟩
      apply Summable.of_abs
      refine summable_of_sum_le (c := (k : ℝ)) (fun x => abs_nonneg _) (fun T => ?_)
      obtain ⟨m, hm⟩ := ((tendsto_atTop.mp (tendsto_pointWindow C)) T).exists
      exact (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => abs_nonneg _)).trans (hk m)
  rw [he]
  have ha : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun m =>
    measurableSet_le (measurable_sum_pointWindow (fun x => |f x|) (ha.comp hf) m) measurable_const

/-- The totalized series on configurations is measurable. On the measurable
summability event it is the limit of finite window sums. -/
theorem measurable_tsum_configuration (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun C : JointMoments.Configuration => ∑' x : C.points, f x.val) := by
  let S : Set JointMoments.Configuration := {C | Summable (fun x : C.points => f x.val)}
  let F (m : ℕ) := S.indicator (fun C => ∑ x ∈ pointWindow C m, f x.val)
  have hF (m : ℕ) : Measurable (F m) :=
    (measurable_sum_pointWindow f hf m).indicator (measurableSet_summable_configuration f hf)
  apply measurable_of_tendsto_metrizable hF
  apply tendsto_pi_nhds.mpr
  intro C
  by_cases hC : C ∈ S
  · have h := (show Summable (fun x : C.points => f x.val) from hC).hasSum
    simpa only [F, Set.indicator_of_mem hC, Function.comp_def] using h.comp (tendsto_pointWindow C)
  · have h := tsum_eq_zero_of_not_summable (show ¬ Summable (fun x : C.points => f x.val) from hC)
    simp only [F, Set.indicator_of_notMem hC, h]
    exact tendsto_const_nhds

end

end ExchangeableArrays
