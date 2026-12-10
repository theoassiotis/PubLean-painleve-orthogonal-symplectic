import JointMoments.PaperProposition1_4
import JointMoments.PaperTheorem1_2
import JointMoments.RationalTraceMonomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Equation (6) and the s > 1/2 case of Lemma 2.14, footnote 14,
of arXiv:2005.13961v2. The proof specializes (5) to h=1 and evaluates
the rank-one and rank-two integrals by the scalar Beta/Gamma recurrence. -/

open MeasureTheory CauchyMoments
open scoped BigOperators

namespace JointMoments
noncomputable section
set_option backward.isDefEq.respectTransparency false

private def scalarMoment (A : ℝ) (d : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ d * cauchyWeight A x

private theorem scalarMoment_zero_pos (A : ℝ) (hA : 1 / 2 < A) :
    0 < scalarMoment A 0 := by
  have hi := integral_cauchyWeight_eq_referenceNorm (A - 1) 1 (by linarith) (by decide)
  have hp := generalizedCauchyReferenceNorm_pos (A - 1) 1 (by linarith) (by decide)
  norm_num only [Nat.cast_one] at hi
  rw [show A - 1 + 1 = A by ring] at hi
  simpa only [scalarMoment, pow_zero, one_mul, hi] using hp

private theorem scalarMoment_two (A : ℝ) (hA : 3 / 2 < A) :
    scalarMoment A 2 = scalarMoment A 0 / (2 * A - 3) := by
  have hr := cauchyMonomial_integral_recurrence A 0 (by norm_num; linarith)
  norm_num only [Nat.cast_zero, zero_add, sub_zero, zero_add, one_mul] at hr
  unfold scalarMoment
  apply (eq_div_iff (by linarith : 2 * A - 3 ≠ 0)).mpr
  linarith

private theorem scalarMoment_four (A : ℝ) (hA : 5 / 2 < A) :
    scalarMoment A 4 = 3 * scalarMoment A 2 / (2 * A - 5) := by
  have hr := cauchyMonomial_integral_recurrence A 2 (by norm_num; linarith)
  change (2 * A - (2 : ℝ) - 3) * scalarMoment A (2 + 2) =
    ((2 : ℝ) + 1) * scalarMoment A 2 at hr
  norm_num at hr
  apply (eq_div_iff (by linarith : 2 * A - 5 ≠ 0)).mpr
  nlinarith [hr]

private theorem scalarMoment_one (A : ℝ) (hA : 1 < A) : scalarMoment A 1 = 0 := by
  exact integral_cauchyMonomial_odd A 0 (by norm_num; linarith)

-- The same chamber-to-labelled quotient used in the proof of rationality.
private theorem secondTrace_eq_labeled_ratio {N : ℕ} (hN : 0 < N) (s : ℝ)
    (hs : 1 / 2 < s) :
    traceEvenMoment N s 1 = (∫ x : Row N, traceSum x ^ 2 * huaPickrellWeight s x) /
      (∫ x : Row N, huaPickrellWeight s x) := by
  have hs' : -(1 / 2 : ℝ) < s := by linarith
  have hp (x : Row N) : |traceSum x| ^ (2 * (1 : ℝ)) = traceSum x ^ 2 := by
    norm_num [Real.rpow_two]
  have hI : Integrable (traceWeightedDensity (N := N) s 1) :=
    (proposition2_5_huaPickrell_range N s 1 hN hs' (by norm_num) (by linarith)).1
  have hLabel := integral_traceWeightedDensity_eq_factorial_mul_descending s 1 hI
  have hOrdered := traceRpowMoment_eq_ordered_integral (N := N) s 1 hs'
  simp only [traceRpowMoment, hp] at hOrdered
  change traceEvenMoment N s 1 = _ at hOrdered
  have hWeight (x : Row N) : traceSum x ^ 2 * huaPickrellWeight s x = traceWeightedDensity s 1 x := by
    unfold traceWeightedDensity
    rw [hp]
    exact mul_comm _ _
  simp_rw [hWeight]
  rw [integral_huaPickrellWeight s hN hs', hLabel, hOrdered]
  exact (mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero N)).symm

private theorem integral_one_monomial (A : ℝ) (d : ℕ) :
    (∫ x : Row 1, x 0 ^ d * cauchyWeight A (x 0)) = scalarMoment A d := by
  have he := integral_fintype_prod_volume_eq_prod
    (fun _ : Fin 1 => fun y : ℝ => y ^ d * cauchyWeight A y)
  simpa [scalarMoment] using he

private theorem vandermonde_one (x : Row 1) : eigenvalueVandermonde x = 1 := by
  norm_num [eigenvalueVandermonde, Fin.prod_univ_one, Finset.Ioi_eq_empty]

/-- The rank-one trace second moment used in (5) at h=1. -/
theorem traceEvenMoment_one_second (s : ℝ) (hs : 1 / 2 < s) :
    traceEvenMoment 1 s 1 = 1 / (2 * s - 1) := by
  rw [secondTrace_eq_labeled_ratio (by decide) s hs]
  have hw (x : Row 1) : huaPickrellWeight s x = cauchyWeight (s + 1) (x 0) := by
    simp only [huaPickrellWeight, vandermonde_one, one_pow, one_mul, Fin.prod_univ_one,
      Nat.cast_one, cauchyWeight]
    congr 1
    ring
  simp_rw [hw, traceSum, Fin.sum_univ_one]
  rw [integral_one_monomial]
  have hzero : (∫ x : Row 1, cauchyWeight (s + 1) (x 0)) = scalarMoment (s + 1) 0 := by
    simpa using integral_one_monomial (s + 1) 0
  rw [hzero, scalarMoment_two (s + 1) (by linarith)]
  have hp := (scalarMoment_zero_pos (s + 1) (by linarith)).ne'
  field_simp
  ring

private def pairMonomial (A : ℝ) (d e : ℕ) (x : Row 2) : ℝ :=
  (x 0 ^ d * cauchyWeight A (x 0)) * (x 1 ^ e * cauchyWeight A (x 1))

private theorem integral_pairMonomial (A : ℝ) (d e : ℕ) :
    (∫ x, pairMonomial A d e x) = scalarMoment A d * scalarMoment A e := by
  have he := integral_fintype_prod_volume_eq_prod
    (fun i : Fin 2 => fun y : ℝ => y ^ (![d, e] i) * cauchyWeight A y)
  simpa [pairMonomial, scalarMoment, Fin.prod_univ_two] using he

private theorem integrable_pairMonomial (A : ℝ) (d e : ℕ)
    (hd : (d : ℝ) < 2 * A - 1) (he : (e : ℝ) < 2 * A - 1) :
    Integrable (pairMonomial A d e) := by
  have hp := (integrable_cauchyMonomial A d hd).mul_prod
    (integrable_cauchyMonomial A e he)
  have hc := (volume_preserving_finTwoArrow ℝ).integrable_comp_of_integrable hp
  apply hc.congr
  exact Filter.Eventually.of_forall fun x => rfl

private theorem vandermonde_two (x : Row 2) : eigenvalueVandermonde x = x 1 - x 0 := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [eigenvalueVandermonde, Fin.prod_univ_two, h0, h1]

/-- The rank-two trace second moment used in (5) at h=1. -/
theorem traceEvenMoment_two_second (s : ℝ) (hs : 1 / 2 < s) :
    traceEvenMoment 2 s 1 = 4 * (s + 1) / ((2 * s - 1) * (2 * s + 1)) := by
  have hw (x : Row 2) : huaPickrellWeight s x =
      pairMonomial (s + 2) 2 0 x + pairMonomial (s + 2) 0 2 x -
        2 * pairMonomial (s + 2) 1 1 x := by
    simp only [huaPickrellWeight, vandermonde_two, Fin.prod_univ_two, pairMonomial,
      cauchyWeight, Nat.cast_ofNat, pow_zero, one_mul, pow_one]
    rw [show -(2 : ℝ) - s = -(s + 2) by ring]
    ring
  have hn (x : Row 2) : traceSum x ^ 2 * huaPickrellWeight s x =
      pairMonomial (s + 2) 4 0 x + pairMonomial (s + 2) 0 4 x -
        2 * pairMonomial (s + 2) 2 2 x := by
    simp only [traceSum, Fin.sum_univ_two, huaPickrellWeight, vandermonde_two,
      Fin.prod_univ_two, pairMonomial, cauchyWeight, Nat.cast_ofNat, pow_zero, one_mul]
    rw [show -(2 : ℝ) - s = -(s + 2) by ring]
    ring
  have hi (d e : ℕ) (hd : d ≤ 4) (he : e ≤ 4) :
      Integrable (pairMonomial (s + 2) d e) := by
    apply integrable_pairMonomial
    · have hd' : (d : ℝ) ≤ 4 := by exact_mod_cast hd
      linarith
    · have he' : (e : ℝ) ≤ 4 := by exact_mod_cast he
      linarith
  rw [secondTrace_eq_labeled_ratio (by decide) s hs]
  simp_rw [hn, hw]
  rw [integral_sub (f := fun x : Row 2 => pairMonomial (s + 2) 4 0 x + pairMonomial (s + 2) 0 4 x)
      (g := fun x => 2 * pairMonomial (s + 2) 2 2 x)
      ((hi 4 0 (by decide) (by decide)).add (hi 0 4 (by decide) (by decide)))
      ((hi 2 2 (by decide) (by decide)).const_mul 2),
    integral_add (hi 4 0 (by decide) (by decide)) (hi 0 4 (by decide) (by decide)), integral_const_mul,
    integral_sub (f := fun x : Row 2 => pairMonomial (s + 2) 2 0 x + pairMonomial (s + 2) 0 2 x)
      (g := fun x => 2 * pairMonomial (s + 2) 1 1 x)
      ((hi 2 0 (by decide) (by decide)).add (hi 0 2 (by decide) (by decide)))
      ((hi 1 1 (by decide) (by decide)).const_mul 2),
    integral_add (hi 2 0 (by decide) (by decide)) (hi 0 2 (by decide) (by decide)), integral_const_mul]
  simp_rw [integral_pairMonomial]
  rw [scalarMoment_one (s + 2) (by linarith), scalarMoment_four (s + 2) (by linarith),
    scalarMoment_two (s + 2) (by linarith)]
  have h0 := (scalarMoment_zero_pos (s + 2) (by linarith)).ne'
  generalize ha : scalarMoment (s + 2) 0 = a at h0 ⊢
  have hp' : 2 * s + 1 ≠ 0 := by linarith
  have hm' : 2 * s - 1 ≠ 0 := by linarith
  rw [show 2 * (s + 2) - 3 = 2 * s + 1 by ring,
    show 2 * (s + 2) - 5 = 2 * s - 1 by ring]
  field_simp [h0, hp', hm']
  ring

/-- Equation (6), obtained by the paper's h=1 specialization of (5). -/
theorem principalSecondMoment_eq (s : ℝ) (hs : 1 / 2 < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    Integrable (fun C => C.principalValue ^ 2) μ.toMeasure ∧
      (∫ C, C.principalValue ^ 2 ∂μ.toMeasure) = 1 / (4 * s ^ 2 - 1) := by
  obtain ⟨hi, he⟩ := proposition1_4_moment_formula s 1 μ (by decide) (by norm_num; exact hs) hμ
  norm_num only [Nat.mul_one] at hi he
  refine ⟨hi, ?_⟩
  change (∫ C, C.principalValue ^ 2 ∂μ.toMeasure) = _ at he
  have hsum : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  norm_num [hsum] at he
  rw [traceEvenMoment_one_second s hs, traceEvenMoment_two_second s hs] at he
  rw [he]
  have hm : 2 * s - 1 ≠ 0 := by linarith
  have hp : 2 * s + 1 ≠ 0 := by linarith
  have hd : 4 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_pos_of_pos (show 0 < s - 1 / 2 by linarith)]
  field_simp [hm, hp, hd]
  have hdn : s ^ 2 * 4 - 1 ≠ 0 := by nlinarith
  field_simp [hdn]
  ring

theorem principalSecondMoment_pos (s : ℝ) (hs : 1 / 2 < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    0 < ∫ C, C.principalValue ^ 2 ∂μ.toMeasure := by
  rw [(principalSecondMoment_eq s hs μ hμ).2]
  apply one_div_pos.mpr
  nlinarith [sq_pos_of_pos (show 0 < s - 1 / 2 by linarith)]

/-- Lemma 2.14 in the range explicitly treated by its footnote 14. -/
theorem principalValue_not_ae_zero_of_half_lt (s : ℝ) (hs : 1 / 2 < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    ¬ ∀ᵐ C ∂μ.toMeasure, C.principalValue = 0 := by
  intro hzero
  have he : (fun C : Configuration => C.principalValue ^ 2) =ᵐ[μ.toMeasure] 0 := by
    filter_upwards [hzero] with C hC
    simp [hC]
  have hz : (∫ C, C.principalValue ^ 2 ∂μ.toMeasure) = 0 := by
    rw [integral_congr_ae he]
    simp
  exact (ne_of_gt (principalSecondMoment_pos s hs μ hμ)) hz

/-- Positive absolute moments follow from this nonzero law and the proved
moment integrability on the admissible strip. -/
theorem principalRpowMoment_pos_of_half_lt (s h : ℝ) (hs : 1 / 2 < s)
    (hh : 0 < h) (hhs : h < s + 1 / 2)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    0 < principalRpowMoment μ h := by
  have hi := (normalizedTrace_moment_limit s h μ (by linarith) hh.le hhs hμ).1
  have hn (C : Configuration) : 0 ≤ |C.principalValue| ^ (2 * h) := Real.rpow_nonneg (abs_nonneg _) _
  have hne : principalRpowMoment μ h ≠ 0 := by
    intro hz
    have he : (fun C : Configuration => |C.principalValue| ^ (2 * h)) =ᵐ[μ.toMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg hn hi).mp hz
    apply principalValue_not_ae_zero_of_half_lt s hs μ hμ
    filter_upwards [he] with C hC
    apply abs_eq_zero.mp
    exact (Real.rpow_eq_zero (abs_nonneg _) (by linarith : 2 * h ≠ 0)).mp hC
  exact lt_of_le_of_ne (integral_nonneg hn) (Ne.symm hne)

/-- The strict positivity clause of Theorem 1.2 for s>1/2, obtained exactly
from equation (6) as indicated in footnote 14. -/
theorem limitingMoment_pos_of_half_lt (s h : ℝ) (hs : 1 / 2 < s)
    (hh : 0 ≤ h) (hhs : h < s + 1 / 2)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    0 < limitingMoment μ s h := by
  rcases eq_or_lt_of_le hh with rfl | hh'
  · exact limitingMoment_zero_pos s μ
  · unfold limitingMoment
    exact mul_pos (mul_pos (barnesConstant_pos s) (Real.rpow_pos_of_pos (by norm_num) _))
      (principalRpowMoment_pos_of_half_lt s h hs hh' hhs μ hμ)

end
end JointMoments
