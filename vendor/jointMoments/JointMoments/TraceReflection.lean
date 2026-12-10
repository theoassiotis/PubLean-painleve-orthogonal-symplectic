import JointMoments.ISDEMatrixDensity
import JointMoments.ConfigurationLimit
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Reflection symmetry of the finite and limiting traces in
arXiv:2005.13961v2, used for the real characteristic function in Proposition 1.6.
The finite proof uses the checked real matrix density; Theorem 2.2 transfers
the symmetry to the principal-value law without a moment assumption. -/

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
open OV.MatrixModel

namespace JointMoments

noncomputable section

local instance (priority := 2000) measurableHermitianForReflection (N : ℕ) :
    MeasurableSpace (Hermitian N) := Subtype.instMeasurableSpace

def realMatrixDensityMeasure (N : ℕ) (s : ℝ) : Measure (CauchyMoments.HermitianMatrix N) :=
  (CauchyMoments.hermitianEntryMeasure N).withDensity
    (fun H => ENNReal.ofReal
      ((Matrix.det (1 + (H : Matrix (Fin N) (Fin N) ℂ) ^ 2)).re ^
        (-(s + (N : ℝ))) /
        MatrixBougerol.HuaPickrellMatrix.matrixNormalizer (s : ℂ) N))

theorem map_neg_realMatrixDensityMeasure (N : ℕ) (s : ℝ) :
    (realMatrixDensityMeasure N s).map Neg.neg = realMatrixDensityMeasure N s := by
  let w : CauchyMoments.HermitianMatrix N → ℝ≥0∞ := fun H => ENNReal.ofReal
    ((Matrix.det (1 + (H : Matrix (Fin N) (Fin N) ℂ) ^ 2)).re ^
      (-(s + (N : ℝ))) / MatrixBougerol.HuaPickrellMatrix.matrixNormalizer (s : ℂ) N)
  have hw : Measurable w := by unfold w; fun_prop
  have he (H : CauchyMoments.HermitianMatrix N) : w (-H) = w H := by
    dsimp only [w]
    rw [(selfAdjoint (Matrix (Fin N) (Fin N) ℂ)).coe_neg]
    simp only [neg_sq]
  ext S hS
  change ((CauchyMoments.hermitianEntryMeasure N).withDensity w).map Neg.neg S =
    (CauchyMoments.hermitianEntryMeasure N).withDensity w S
  rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS),
    withDensity_apply _ hS]
  calc
    _ = ∫⁻ H in Neg.neg ⁻¹' S, w (-H) ∂CauchyMoments.hermitianEntryMeasure N := by
      simp_rw [he]
    _ = ∫⁻ H in S, w H ∂(CauchyMoments.hermitianEntryMeasure N).map Neg.neg := by
      rw [setLIntegral_map hS hw measurable_neg]
    _ = _ := by rw [Measure.map_neg_eq_self]

def selfAdjointNormalizedTrace (N : ℕ) (H : CauchyMoments.HermitianMatrix N) : ℝ :=
  (H.val.trace.re) / (N : ℝ)

theorem measurable_selfAdjointNormalizedTrace (N : ℕ) :
    Measurable (selfAdjointNormalizedTrace N) := by
  unfold selfAdjointNormalizedTrace Matrix.trace
  fun_prop

theorem map_realMatrixDensityMeasure_normalizedTrace (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (realMatrixDensityMeasure (n + 1) s).map (selfAdjointNormalizedTrace (n + 1)) =
      (huaPickrell (n + 1) s).map normalizedTrace := by
  rw [show realMatrixDensityMeasure (n + 1) s =
    (huaPickrellCorner s hs n).toMeasure.map (cauchyHermitianEquiv (n + 1)).symm from
      (map_huaPickrellCorner_eq_real_entryDensity s hs n).symm,
    Measure.map_map (measurable_selfAdjointNormalizedTrace _) (cauchyHermitianEquiv _).symm.measurable]
  have he : selfAdjointNormalizedTrace (n + 1) ∘ (cauchyHermitianEquiv (n + 1)).symm =
      (fun x : ℝ => x / ((n + 1 : ℕ) : ℝ)) ∘ (fun H : Hermitian (n + 1) => H.val.trace.re) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by unfold Matrix.trace; fun_prop),
    map_huaPickrellCorner_trace s hs n,
    Measure.map_map (by fun_prop) (by unfold traceSum; fun_prop)]
  rfl

/-- The normalized finite trace law is symmetric for the full source range. -/
theorem map_neg_normalizedTraceLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    ((huaPickrell (n + 1) s).map normalizedTrace).map Neg.neg =
      (huaPickrell (n + 1) s).map normalizedTrace := by
  rw [← map_realMatrixDensityMeasure_normalizedTrace s hs n,
    Measure.map_map measurable_neg (measurable_selfAdjointNormalizedTrace _)]
  have he : Neg.neg ∘ selfAdjointNormalizedTrace (n + 1) =
      selfAdjointNormalizedTrace (n + 1) ∘ Neg.neg := by
    funext H
    simp [selfAdjointNormalizedTrace, Matrix.trace_neg, neg_div]
  rw [he, ← Measure.map_map (measurable_selfAdjointNormalizedTrace _) measurable_neg,
    map_neg_realMatrixDensityMeasure]

theorem integral_reflect_normalizedTrace (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ)
    (f : BoundedContinuousFunction ℝ ℝ) :
    (∫ x, f (-normalizedTrace x) ∂huaPickrell (n + 1) s) =
      ∫ x, f (normalizedTrace x) ∂huaPickrell (n + 1) s := by
  have hm : Measurable (normalizedTrace (N := n + 1)) := by
    unfold normalizedTrace traceSum
    fun_prop
  have he := congrArg (fun m : Measure ℝ => ∫ x, f x ∂m)
    (map_neg_normalizedTraceLaw s hs n)
  rw [integral_map measurable_neg.aemeasurable f.continuous.measurable.aestronglyMeasurable] at he
  have hl := integral_map (μ := huaPickrell (n + 1) s) hm.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => f (-x)) _ from
      (f.continuous.comp continuous_neg).measurable.aestronglyMeasurable)
  have hr := integral_map (μ := huaPickrell (n + 1) s) hm.aemeasurable
    f.continuous.measurable.aestronglyMeasurable
  exact hl.symm.trans (he.trans hr)

/-- The source weak limit retains reflection symmetry, with no moment assumption. -/
theorem integral_reflect_principalValue (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ)
    (f : BoundedContinuousFunction ℝ ℝ) :
    (∫ C, f (-C.principalValue) ∂μ.toMeasure) =
      ∫ C, f C.principalValue ∂μ.toMeasure := by
  let g : BoundedContinuousFunction ℝ ℝ := f.compContinuous ⟨Neg.neg, continuous_neg⟩
  have hneg := theorem2_2.2 s μ hs hμ g
  have hpos := theorem2_2.2 s μ hs hμ f
  have he (n : ℕ) :
      (∫ x, g (normalizedTrace x) ∂huaPickrell (n + 1) s) =
        ∫ x, f (normalizedTrace x) ∂huaPickrell (n + 1) s :=
    integral_reflect_normalizedTrace s hs n f
  exact tendsto_nhds_unique (hneg.congr he) hpos

theorem map_neg_principalValueLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    (μ.toMeasure.map Configuration.principalValue).map Neg.neg =
      μ.toMeasure.map Configuration.principalValue := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_neg.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hl := integral_map (μ := μ.toMeasure) Configuration.measurable_principalValue.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => f (-x)) _ from
      (f.continuous.comp continuous_neg).measurable.aestronglyMeasurable)
  have hr := integral_map (μ := μ.toMeasure) Configuration.measurable_principalValue.aemeasurable
    f.continuous.measurable.aestronglyMeasurable
  exact hl.trans ((integral_reflect_principalValue s hs μ hμ f).trans hr.symm)

private theorem charFun_even_of_symmetric (ρ : Measure ℝ) (hρ : ρ.map Neg.neg = ρ) (t : ℝ) :
    charFun ρ (-t) = charFun ρ t := by
  calc
    _ = charFun (ρ.map Neg.neg) t := by
      rw [charFun_apply_real, charFun_apply_real,
        integral_map measurable_neg.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards [] with x
      congr 1
      push_cast
      ring
    _ = _ := by rw [hρ]

theorem principalCharacteristic_eq_principalValue_charFun
    (μ : ProbabilityMeasure Configuration) (t : ℝ) :
    principalCharacteristic μ t = charFun (μ.toMeasure.map Configuration.principalValue) (t / 2) := by
  rw [principalCharacteristic, charFun_apply_real,
    integral_map Configuration.measurable_principalValue.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with C
  congr 1
  push_cast
  ring

/-- Reflection of the actual limiting law makes its characteristic function even. -/
theorem principalCharacteristic_even (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) (t : ℝ) :
    principalCharacteristic μ (-t) = principalCharacteristic μ t := by
  rw [principalCharacteristic_eq_principalValue_charFun,
    principalCharacteristic_eq_principalValue_charFun, show -t / 2 = -(t / 2) by ring]
  exact charFun_even_of_symmetric _ (map_neg_principalValueLaw s hs μ hμ) _

/-- Its imaginary part vanishes throughout the real line. -/
theorem principalCharacteristic_im_eq_zero (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) (t : ℝ) :
    (principalCharacteristic μ t).im = 0 := by
  rw [principalCharacteristic_eq_principalValue_charFun]
  have he := charFun_neg (μ := μ.toMeasure.map Configuration.principalValue) (t / 2)
  rw [charFun_even_of_symmetric _ (map_neg_principalValueLaw s hs μ hμ)] at he
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  linarith

end
end JointMoments
