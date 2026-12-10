import JointMoments.HuaPickrellConditionalVariance
import JointMoments.HuaPickrellRankOneProjection

/-! The operator part of Lemma 2.14 has no remaining Hua–Pickrell
projection premise. What remains is to identify the normalized restriction
as a determinantal law for the cut projection. -/

open MeasureTheory Set
open scoped ENNReal

namespace JointMoments
noncomputable section

/-- The actual Hua–Pickrell operator, a positive-probability void radius,
and the nonzero orthogonal cut projection used in (20)–(23). -/
theorem exists_huaPickrell_cutProjection {s : ℝ} (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    ∃ (R : ℝ) (P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)),
      0 < R ∧
      (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1 ∧
      0 < μ.toMeasure (Configuration.exteriorVoid R) ∧
      IsStarProjection P ∧
      (∀ f : Lp ℝ 2 (volume : Measure ℝ), P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y) ∧
      FinitePositiveTraceBound
        ((1 - huaPickrellInsideProjection R) * P * (1 - huaPickrellInsideProjection R))
        (∫ x in {x : ℝ | |x| < R}ᶜ, huaPickrellKernel s x x) ∧
      (∫ x in {x : ℝ | |x| < R}ᶜ, huaPickrellKernel s x x) < 1 ∧
      IsUnit (cutFactor P (huaPickrellInsideProjection R)) ∧
      IsStarProjection (cutProjection P (huaPickrellInsideProjection R)) ∧
      cutProjection P (huaPickrellInsideProjection R) ≠ 0 := by
  obtain ⟨R, hR, htrace, hVoid⟩ := exists_pos_exteriorVoid_and_trace_lt_one hs μ hμ
  obtain ⟨P, hP, hact⟩ := exists_huaPickrellKernelOperator s hs
  obtain ⟨hPP, hPs⟩ := isStarProjection_iff'.mp hP
  let Q := huaPickrellInsideProjection R
  have hQQ : Q * Q = Q := indicatorOnL2_mul_self _ _
  have hQs : star Q = Q := indicatorOnL2_star _ _
  obtain ⟨hD, hlt⟩ := huaPickrell_exterior_diagonal_integrable_lt_one hs hR htrace
  have hF := finitePositiveTraceBound_huaPickrell_exteriorOperator hs P hPP hPs hact hD
  have hn := norm_huaPickrell_exteriorOperator_lt_one hs hR htrace P hact
  have hA := isUnit_cutFactor P Q hn
  obtain ⟨hCutS, hCutP, _⟩ := cutProjection_spec P Q hPP hQQ hPs hQs hA
  have hne := cutProjection_ne_zero P Q hPP hQQ hn (huaPickrellKernelOperator_ne_zero hs P hact)
  exact ⟨R, P, hR, htrace, hVoid, hP, hact, hF, hlt, hA,
    isStarProjection_iff'.mpr ⟨hCutP, hCutS⟩, hne⟩

end
end JointMoments
