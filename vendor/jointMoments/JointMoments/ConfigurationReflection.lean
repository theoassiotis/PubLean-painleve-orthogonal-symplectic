import JointMoments.ExteriorConditionalLaw
import ISDE.HuaPickrellBesselAnalysis
import Mathlib.MeasureTheory.Group.Integral

/-! Reflection of the whole Hua–Pickrell configuration and of its
conditional exterior-void law. Lemma 2.14 uses this symmetry to cancel the
mean of each odd cutoff statistic in the second-moment calculation. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace JointMoments

noncomputable section

def Configuration.reflect (C : Configuration) : Configuration where
  points := Neg.neg ⁻¹' C.points
  zero_not_mem := by simpa using C.zero_not_mem
  finite_tail ε hε := by
    have h : {x ∈ Neg.neg ⁻¹' C.points | ε < |x|} =
        Neg.neg ⁻¹' {x ∈ C.points | ε < |x|} := by ext x; simp
    rw [h]
    exact (C.finite_tail ε hε).preimage (neg_injective.injOn)

theorem Configuration.measurable_reflect : Measurable Configuration.reflect := by
  apply measurable_generateFrom
  intro S hS
  obtain ⟨B, hB, ⟨ε, R, hε, hsub⟩, n, rfl⟩ := hS
  have hcard (C : Configuration) : (C.reflect.points ∩ B).ncard =
      (C.points ∩ Neg.neg ⁻¹' B).ncard := by
    have h : C.reflect.points ∩ B = Neg.neg ⁻¹' (C.points ∩ Neg.neg ⁻¹' B) := by
      ext x
      change ((-x ∈ C.points) ∧ x ∈ B) ↔ ((-x ∈ C.points) ∧ - -x ∈ B)
      rw [neg_neg]
    rw [h]
    apply Set.ncard_preimage_of_injective_subset_range neg_injective
    intro x _
    exact ⟨-x, neg_neg x⟩
  have hsub' : Neg.neg ⁻¹' B ⊆ {x | ε < |x| ∧ |x| < R} := by
    intro x hx
    have h : ε < |-x| ∧ |-x| < R := hsub hx
    simpa only [Set.mem_ofPred_eq, abs_neg] using h
  have he : reflect ⁻¹' {C : Configuration | (C.points ∩ B).ncard = n} =
      {C : Configuration | (C.points ∩ Neg.neg ⁻¹' B).ncard = n} := by
    ext C; exact congrArg (· = n) (hcard C) |>.to_iff
  rw [he]
  exact measurableSet_eq_fun
    (Configuration.measurable_annularCount (measurable_neg hB) hε hsub') measurable_const

private def reflectTailEquiv (C : Configuration) (ε : ℝ) (hε : 0 < ε) :
    (C.tail ε hε) ≃ (C.reflect.tail ε hε) where
  toFun x := ⟨-x.val, by
    have hx := (C.finite_tail ε hε).mem_toFinset.mp x.property
    apply (C.reflect.finite_tail ε hε).mem_toFinset.mpr
    change - -x.val ∈ C.points ∧ ε < |(-x.val)|
    simpa using hx⟩
  invFun x := ⟨-x.val, by
    have hx := (C.reflect.finite_tail ε hε).mem_toFinset.mp x.property
    apply (C.finite_tail ε hε).mem_toFinset.mpr
    change -x.val ∈ C.points ∧ ε < |x.val| at hx
    simpa using hx⟩
  left_inv x := Subtype.ext (neg_neg x.val)
  right_inv x := Subtype.ext (neg_neg x.val)

theorem Configuration.factorialStatistic_reflect (C : Configuration) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) (f : Row k → ℝ) :
    C.reflect.factorialStatistic k ε hε f =
      C.factorialStatistic k ε hε (fun z => f (fun i => -z i)) := by
  classical
  rw [factorialStatistic_eq_sum_embeddings, factorialStatistic_eq_sum_embeddings]
  let E := (Equiv.refl (Fin k)).embeddingCongr (reflectTailEquiv C ε hε)
  exact (E.sum_comp (fun e : Fin k ↪ C.reflect.tail ε hε => f (fun i => (e i).val))).symm

/-- The simultaneous reflection symmetry of Qiu's kernel transfers to the
paper's normalization, including its diagonal. -/
theorem huaPickrellKernel_neg_neg (s x y : ℝ) :
    huaPickrellKernel s (-x) (-y) = huaPickrellKernel s x y := by
  simp only [huaPickrellKernel_eq_isde, ISDE.huaPickrellBesselKernel_neg_neg]

private def negateRowEquiv (k : ℕ) : Row k ≃ᵐ Row k :=
  MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.neg ℝ)

private theorem negateRow_volume_preserving (k : ℕ) :
    MeasurePreserving (negateRowEquiv k) (volume : Measure (Row k)) volume := by
  exact volume_preserving_pi (fun _ => Measure.measurePreserving_neg (volume : Measure ℝ))

/-- Reflecting all points of a Hua–Pickrell configuration preserves each
annular correlation identity. -/
theorem IsHuaPickrellPointLaw.map_reflect {s : ℝ} {μ : ProbabilityMeasure Configuration}
    (hμ : IsHuaPickrellPointLaw s μ) : IsHuaPickrellPointLaw s (μ.map Configuration.reflect) := by
  intro k ε R hε f hk hf hf0 hfb hfs
  let e := negateRowEquiv k
  let D := fun z : Row k => (Matrix.of fun i j => huaPickrellKernel s (z i) (z j)).det
  have hD (z : Row k) : D (e z) = D z := by
    apply congrArg Matrix.det
    ext i j
    exact huaPickrellKernel_neg_neg s (z i) (z j)
  have hf' : Measurable (fun z => f (e z)) := hf.comp e.measurable
  have hfs' (z : Row k) (hz : ¬ ∀ i, ε < |z i| ∧ |z i| < R) : f (e z) = 0 := by
    apply hfs
    exact fun h => hz (fun i => by simpa only [show (e z) i = -z i from rfl, abs_neg] using h i)
  obtain ⟨hI, _, hEq⟩ := hμ k ε R hε _ hk hf' (fun z => hf0 _) (by obtain ⟨M, hM⟩ := hfb; exact ⟨M, fun z => hM _⟩) hfs'
  have hstat := Configuration.measurable_factorialStatistic k ε R hε f hf hfs
  have heq : (fun C : Configuration => C.reflect.factorialStatistic k ε hε f) =
      (fun C : Configuration => C.factorialStatistic k ε hε (fun z => f (e z))) :=
    funext fun C => C.factorialStatistic_reflect k ε hε f
  change Integrable _ (μ.toMeasure.map Configuration.reflect) ∧ Integrable (fun z => f z * D z) ∧ _
  refine ⟨?_, (hμ k ε R hε f hk hf hf0 hfb hfs).2.1, ?_⟩
  · apply (integrable_map_measure hstat.aestronglyMeasurable Configuration.measurable_reflect.aemeasurable).mpr
    change Integrable (fun C : Configuration => C.reflect.factorialStatistic k ε hε f) μ.toMeasure
    rwa [heq]
  · change (∫ C, C.factorialStatistic k ε hε f ∂μ.toMeasure.map Configuration.reflect) = ∫ z, f z * D z
    rw [integral_map Configuration.measurable_reflect.aemeasurable hstat.aestronglyMeasurable, heq, hEq]
    have hh := (negateRow_volume_preserving k).integral_comp' (fun z => f z * D z)
    change (∫ z, f (e z) * D (e z)) = ∫ z, f z * D z at hh
    simpa only [hD] using hh

/-- Uniqueness identifies the reflected law with the original point law. -/
theorem huaPickrellPointLaw_measurePreserving_reflect {s : ℝ} (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    MeasurePreserving Configuration.reflect μ.toMeasure μ.toMeasure := by
  obtain ⟨ν, _, hu, _, _⟩ := huaPickrellPointLawExists s hs
  have he : μ.map Configuration.reflect = μ := (hu _ hμ.map_reflect).trans (hu _ hμ).symm
  exact ⟨Configuration.measurable_reflect, congrArg ProbabilityMeasure.toMeasure he⟩

theorem Configuration.reflect_preimage_exteriorVoid (R : ℝ) :
    reflect ⁻¹' exteriorVoid R = exteriorVoid R := by
  ext C
  change (∀ x, -x ∈ C.points → |x| ≤ R) ↔ ∀ x, x ∈ C.points → |x| ≤ R
  constructor
  · intro h x hx
    simpa using h (-x) (by simpa using hx)
  · intro h x hx
    simpa using h (-x) hx

/-- Reflection preserves the normalized exterior-void restriction in (22). -/
theorem exteriorConditionalLaw_measurePreserving_reflect {s R : ℝ} (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R)) :
    MeasurePreserving Configuration.reflect (exteriorConditionalLaw μ R hpos).toMeasure
      (exteriorConditionalLaw μ R hpos).toMeasure := by
  have hpres := huaPickrellPointLaw_measurePreserving_reflect hs μ hμ
  refine ⟨Configuration.measurable_reflect, ?_⟩
  change (cond μ.toMeasure (Configuration.exteriorVoid R)).map Configuration.reflect = _
  ext S hS
  change ((cond μ.toMeasure (Configuration.exteriorVoid R)).map Configuration.reflect) S =
    cond μ.toMeasure (Configuration.exteriorVoid R) S
  have hA := Configuration.measurableSet_exteriorVoid hR
  have he : μ.toMeasure (Configuration.exteriorVoid R ∩ Configuration.reflect ⁻¹' S) =
      μ.toMeasure (Configuration.exteriorVoid R ∩ S) := by
    calc
      _ = μ.toMeasure (Configuration.reflect ⁻¹' (Configuration.exteriorVoid R ∩ S)) := by
        rw [Set.preimage_inter, Configuration.reflect_preimage_exteriorVoid]
      _ = _ := by rw [← Measure.map_apply Configuration.measurable_reflect (hA.inter hS), hpres.map_eq]
  rw [Measure.map_apply Configuration.measurable_reflect hS,
    cond_apply' (Configuration.measurable_reflect hS), cond_apply' hS, he]

theorem Configuration.pointTestSum_reflect_of_odd (C : Configuration) (ε : ℝ)
    (hε : 0 < ε) (f : ℝ → ℝ) (hf : Function.Odd f) :
    C.reflect.pointTestSum ε hε f = -C.pointTestSum ε hε f := by
  rw [pointTestSum_eq_factorial, Configuration.factorialStatistic_reflect]
  change C.factorialStatistic 1 ε hε (fun z => f (-(z 0))) = _
  rw [← pointTestSum_eq_factorial C ε hε (fun x => f (-x))]
  unfold Configuration.pointTestSum
  change (∑ x ∈ C.tail ε hε, f (-x)) = -∑ x ∈ C.tail ε hε, f x
  simp only [show ∀ x, f (-x) = -f x from hf, Finset.sum_neg_distrib]

/-- Reflection cancels the conditional expectation of each odd annular
statistic, as used for the diagonal-product term in (23). -/
theorem integral_pointTestSum_exteriorConditionalLaw_eq_zero {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw s μ) (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Measurable f) (hodd : Function.Odd f)
    (hfs : ∀ x, ¬ (ε < |x| ∧ |x| < R) → f x = 0) :
    (∫ C, C.pointTestSum ε hε f ∂(exteriorConditionalLaw μ R hpos).toMeasure) = 0 := by
  let ν := (exteriorConditionalLaw μ R hpos).toMeasure
  have hpres := exteriorConditionalLaw_measurePreserving_reflect hs hR μ hμ hpos
  have hm := measurable_pointTestSum ε R hε f hf hfs
  have he : (∫ C, C.pointTestSum ε hε f ∂ν) = ∫ C, C.reflect.pointTestSum ε hε f ∂ν := by
    rw [← integral_map Configuration.measurable_reflect.aemeasurable hm.aestronglyMeasurable]
    exact congrArg (fun m : Measure Configuration => ∫ C, C.pointTestSum ε hε f ∂m) hpres.map_eq.symm
  simp only [Configuration.pointTestSum_reflect_of_odd _ ε hε f hodd, integral_neg] at he
  linarith

end
end JointMoments
