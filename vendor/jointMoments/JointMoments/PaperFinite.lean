module

public import JointMoments.HaarAssembly
public import JointMoments.FiniteIntegrability

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite Hua–Pickrell moment identity in Proposition 2.7 of
arXiv:2005.13961v2. -/

open MeasureTheory

namespace JointMoments

@[expose] public noncomputable section

private theorem jointIntegrand_eq_matrixJointObservable {N : ℕ} (s h : ℝ)
    (hh : -(1 / 2 : ℝ) < h) (hhs : h < s + 1 / 2) (U : UnitaryMatrix N)
    (hU : IsUnit (1 - (U : Matrix (Fin N) (Fin N) ℂ))) :
    jointIntegrand s h U = matrixJointObservable s h U := by
  have hsurj : Function.Surjective (negativeTranslate (N := N)) := by
    intro W
    refine ⟨(negativeIdentity N)⁻¹ * W, ?_⟩
    simp [negativeTranslate, ← mul_assoc]
  obtain ⟨V, rfl⟩ := hsurj U
  have hnonzero (i : Fin N) :
      Real.sin (principalAngle (unitaryEigenvalues (negativeTranslate V) i) / 2) ≠ 0 :=
    sin_principalAngle_half_ne_zero (unitaryEigenvalue_ne_one_of_regular _ hU i)
  rw [jointIntegrand_eq_cotangent s h _ ⟨hh, hhs⟩ hnonzero,
    unitaryModifiedCharacteristic_abs_eq_det_sub]
  unfold matrixJointObservable
  have he : unitaryTraceResolvent (negativeTranslate V) = negativeTranslateResolvent V := rfl
  rw [he, trace_negativeTranslateResolvent_re_eq_neg_cotangent_sum V hU, abs_neg]
  ring

private theorem integrable_traceWeightedDensity (N : ℕ) (s h : ℝ) (hN : 0 < N)
    (hs : -(1 / 2 : ℝ) < s) (hh : -(1 / 2 : ℝ) < h) (hhs : h < s + 1 / 2) :
    Integrable (traceWeightedDensity (N := N) s h) :=
  integrable_huaPickrellWeight_mul_abs_trace_rpow N s (2 * h) hN hs (by linarith) (by linarith)

private theorem winn_labeled_transport {N : ℕ} (s h : ℝ) (hN : 0 < N)
    (hs : -(1 / 2 : ℝ) < s) (hh : -(1 / 2 : ℝ) < h) (hhs : h < s + 1 / 2) :
    Integrable (jointIntegrand s h) (unitaryHaar N) ∧
      jointMoment N s h =
        (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N /
          (N.factorial : ℝ) * (∫ x : Row N, traceWeightedDensity s h x) :=
  jointMoment_labeled_of_angular_comparison s h (integrable_traceWeightedDensity N s h hN hs hh hhs)
    (jointIntegrand_eq_matrixJointObservable s h hh hhs)

/-- Equations (10)–(11) in the Hua–Pickrell probability range used in
Proposition 2.7. -/
theorem proposition2_5_huaPickrell_range (N : ℕ) (s h : ℝ) (hN : 0 < N)
    (hs : -(1 / 2 : ℝ) < s) (hh : -(1 / 2 : ℝ) < h) (hhs : h < s + 1 / 2) :
    let a := (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N
    Integrable (traceWeightedDensity (N := N) s h) ∧
      jointMoment N s h = a / (N.factorial : ℝ) * (∫ x : Row N, traceWeightedDensity s h x) ∧
      jointMoment N s h = a * (∫ x in descendingChamber N, traceWeightedDensity s h x) := by
  let hi := integrable_traceWeightedDensity N s h hN hs hh hhs
  let hl := (winn_labeled_transport s h hN hs hh hhs).2
  exact ⟨hi, hl, ordered_transport_of_labeled hi hl⟩

theorem lemma2_6 : Lemma2_6 := by
  intro N s hN hs
  have h₀ := proposition2_5_huaPickrell_range N s 0 hN hs (by norm_num) (by linarith)
  exact lemma2_6_at s hN hs h₀.2.2

theorem jointMoment_zero_eq_finiteGammaProduct (N : ℕ) (s : ℝ)
    (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s) :
    jointMoment N s 0 = finiteGammaProduct N s := by
  let c := (2 * Real.pi) ^ N * (2 : ℝ) ^ (-((N : ℝ) ^ 2) - 2 * s * (N : ℝ))
  have h₀ : c * finiteGammaProduct N s = c * jointMoment N s 0 := lemma2_6 N s hN hs
  exact (mul_left_cancel₀ (by positivity : c ≠ 0) h₀).symm

/-- Proposition 2.7 on its full finite parameter strip. -/
theorem proposition2_7 : Proposition2_7 := by
  intro N s h hN hs hh hhs
  have h₁₁ := proposition2_5_huaPickrell_range N s h hN hs hh hhs
  refine ⟨(winn_labeled_transport s h hN hs hh hhs).1, ?_, ?_⟩
  · exact (integrable_traceRpowMoment_iff s h hs).mpr h₁₁.1.restrict
  · exact trace_identity_of_ordered_transport s h hs h₁₁.2.2 (lemma2_6 N s hN hs)

end

end JointMoments
