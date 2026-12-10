import ExchangeableArrays.ApplicationConventions
import ExchangeableArrays.HuaPickrellCoefficientLaw

/-! Integral transport for complex observables of the finite and boundary coefficients. -/

open CauchyMoments MeasureTheory
open scoped ENNReal

namespace ExchangeableArrays

noncomputable section

/-- The real-parameter normalized complex expectation is the Lebesgue integral
against the actual labelled probability measure. -/
theorem proposal_finiteExpectation_eq_integral_finiteLaw (N : ℕ) (s : ℝ)
    (hs : -(1/2 : ℝ) < s) (f : JointMoments.Row N → ℂ) :
    Proposal.finiteExpectation N (s : ℂ) f = ∫ x, f x ∂Proposal.finiteLaw N s := by
  have hsc : -(1/2 : ℝ) < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  have hsN : (-1/2 : ℝ) < s := by linarith
  have hz : Proposal.normalizer N (s : ℂ) =
      (generalizedCauchyEigenvalueNormalizer s N hsN : ℂ) := by
    rw [show Proposal.normalizer = complexCauchyNormalizer from rfl,
      ← integral_complexCauchyDensityWeight N (s : ℂ) hsc,
      generalizedCauchyEigenvalueNormalizer_eq_integral]
    simp_rw [complexCauchyDensityWeight_ofReal]
    rw [integral_complex_ofReal]
  rw [Proposal.finiteExpectation, proposal_weight_eq_complexDensity, hz,
    proposal_finiteLaw_eq_generalizedCauchy N s hsN]
  unfold generalizedCauchyEigenvalueMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_generalizedCauchyEigenvalueDensity s N hsN).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only []
  rw [ENNReal.toReal_ofReal (generalizedCauchyEigenvalueDensity_nonneg s N hsN x),
    generalizedCauchyEigenvalueDensity_eq_weight_div, complexCauchyDensityWeight_ofReal,
    Complex.real_smul, Complex.ofReal_div]
  ring

private theorem measurable_rowElementaryVector (N D : ℕ) :
    Measurable (fun (x : Fin N → ℝ) (j : Fin (D+1)) => rowElementary x j.val) := by
  apply Measurable.of_eval
  intro j
  unfold rowElementary
  fun_prop

/-- Transport the vector of elementary statistics from the corner law to
its exact labelled Hua–Pickrell law. -/
theorem map_elementaryOfCorner_finVector_finiteLaw (s : ℝ) (hs : -(1/2 : ℝ) < s)
    (n D : ℕ) :
    ((huaPickrellMatrixLaw s hs).toMeasure.map
      (fun (H : InfiniteHermitian) (j : Fin (D+1)) => elementaryOfCorner (n+1) j.val H)) =
      (Proposal.finiteLaw (n+1) s).map
        (fun (x : Fin (n+1) → ℝ) (j : Fin (D+1)) => rowElementary x j.val) := by
  let μ := (huaPickrellMatrixLaw s hs).toMeasure
  let ν := Proposal.finiteLaw (n+1) s
  let A (H : InfiniteHermitian) (j : Fin (D+1)) := elementaryOfCorner (n+1) j.val H
  let B (x : Fin (n+1) → ℝ) (j : Fin (D+1)) := rowElementary x j.val
  change μ.map A = ν.map B
  have hν : ν = huaPickrellLabeledLaw (n+1) s := by
    change Proposal.finiteLaw (n+1) s = _
    rw [proposal_finiteLaw_eq_generalizedCauchy (n+1) s (by linarith),
      huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure s hs (Nat.succ_pos n)]
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (huaPickrellMatrixLaw s hs).toMeasure)
  let : IsFiniteMeasure ν := by
    change IsFiniteMeasure (Proposal.finiteLaw (n+1) s)
    rw [proposal_finiteLaw_eq_generalizedCauchy (n+1) s (by linarith)]
    infer_instance
  let : IsFiniteMeasure (μ.map A) := Measure.isFiniteMeasure_map μ A
  let : IsFiniteMeasure (ν.map B) := Measure.isFiniteMeasure_map ν B
  have hA : Measurable A := Measurable.of_eval fun j => measurable_elementaryOfCorner _ _
  have hB : Measurable B := measurable_rowElementaryVector _ _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hA.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hB.aemeasurable f.continuous.aestronglyMeasurable, hν]
  exact integral_elementaryOfCorner_finVector_labeled s hs (n+1) D f f.continuous.measurable

/-- Measurable complex functions of the normalized Newton vector can be
integrated on the coherent matrix realization of the finite law. -/
theorem integral_factorialCoefficient_eq_finiteLaw (s : ℝ) (hs : -(1/2 : ℝ) < s) (n D : ℕ)
    (F : (Fin (D+1) → ℝ) → ℂ) (hF : Measurable F) :
    (∫ H, F (fun j => (j.val.factorial : ℝ) * coefficient (n+1) j.val H)
      ∂(huaPickrellMatrixLaw s hs).toMeasure) =
      ∫ x, F (fun j => normalizedRowY x j.val) ∂Proposal.finiteLaw (n+1) s := by
  let A : (Fin (D+1) → ℝ) → ℂ :=
    fun v => F (fun j => (-1 : ℝ)^j.val * (j.val.factorial : ℝ) / ((n+1 : ℕ) : ℝ)^j.val * v j)
  have hA : Measurable A := hF.comp (Measurable.of_eval (fun _ => measurable_const.mul (measurable_pi_apply _)))
  have hMap := congrArg (fun m : Measure (Fin (D+1) → ℝ) => ∫ y, A y ∂m)
    (map_elementaryOfCorner_finVector_finiteLaw s hs n D)
  have hM : Measurable (fun (H : InfiniteHermitian) (j : Fin (D+1)) =>
      elementaryOfCorner (n+1) j.val H) := by
    apply Measurable.of_eval
    intro j
    exact measurable_elementaryOfCorner _ _
  rw [integral_map hM.aemeasurable hA.aestronglyMeasurable,
    integral_map (measurable_rowElementaryVector (n+1) D).aemeasurable hA.aestronglyMeasurable] at hMap
  convert hMap using 2
  · funext H
    unfold A
    congr 1
    funext j
    rw [coefficient_eq_elementaryOfCorner]
    ring
  · rfl

end

end ExchangeableArrays
