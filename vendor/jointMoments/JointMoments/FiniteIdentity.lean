module

public import JointMoments.Finite
public import CauchyMoments.SymmetricChamberIntegration

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The chamber and density comparisons in Propositions 2.5 and 2.7
of arXiv:2005.13961v2. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace JointMoments

@[expose] public noncomputable section

def traceWeightedDensity {N : ℕ} (s h : ℝ) (x : Row N) : ℝ :=
  huaPickrellWeight s x * |traceSum x| ^ (2 * h)

theorem measurableSet_descendingChamber (N : ℕ) : MeasurableSet (descendingChamber N) := by
  change MeasurableSet {x : Row N | ∀ i j, i ≤ j → x j ≤ x i}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

theorem traceSum_comp_perm {N : ℕ} (x : Row N) (σ : Equiv.Perm (Fin N)) :
    traceSum (x ∘ σ) = traceSum x :=
  Equiv.sum_comp σ x

theorem huaPickrellWeight_nonneg {N : ℕ} (s : ℝ) (x : Row N) :
    0 ≤ huaPickrellWeight s x := by
  unfold huaPickrellWeight
  positivity

theorem measurable_huaPickrellWeight {N : ℕ} (s : ℝ) :
    Measurable (huaPickrellWeight (N := N) s) := by
  unfold huaPickrellWeight CauchyMoments.eigenvalueVandermonde
  fun_prop

theorem huaPickrellWeight_comp_perm {N : ℕ} (s : ℝ) (x : Row N) (σ : Equiv.Perm (Fin N)) :
    huaPickrellWeight s (x ∘ σ) = huaPickrellWeight s x := by
  unfold huaPickrellWeight
  rw [CauchyMoments.eigenvalueVandermonde_sq_comp_perm]
  congr 1
  exact Equiv.prod_comp σ fun i => (1 + (x i) ^ 2) ^ (-(N : ℝ) - s)

theorem traceWeightedDensity_comp_perm {N : ℕ} (s h : ℝ) (x : Row N)
    (σ : Equiv.Perm (Fin N)) : traceWeightedDensity s h (x ∘ σ) = traceWeightedDensity s h x := by
  simp only [traceWeightedDensity, huaPickrellWeight_comp_perm, traceSum_comp_perm]

theorem lintegral_traceWeightedDensity_eq_factorial_mul_descending {N : ℕ} (s h : ℝ) :
    (∫⁻ x : Row N, ENNReal.ofReal (traceWeightedDensity s h x)) =
      (N.factorial : ℝ≥0∞) *
        ∫⁻ x in descendingChamber N, ENNReal.ofReal (traceWeightedDensity s h x) := by
  let F := fun x : Row N => ENNReal.ofReal (traceWeightedDensity s h x)
  have hperm (σ : Equiv.Perm (Fin N)) (x : Row N) : F (x ∘ σ) = F x := by
    simp only [F, traceWeightedDensity_comp_perm]
  have hzero (x : Row N) (hx : ¬ Function.Injective x) : F x = 0 := by
    simp [F, traceWeightedDensity, huaPickrellWeight,
      CauchyMoments.eigenvalueVandermonde_eq_zero_of_not_injective x hx]
  let reverse := CauchyMoments.tuplePermutation (Fin.revPerm : Equiv.Perm (Fin N))
  have hreverse (x : Row N) : F (reverse x) = F x := by
    rw [show reverse x = x ∘ Fin.revPerm from CauchyMoments.tuplePermutation_apply _ _]
    exact hperm Fin.revPerm x
  have hpre : reverse ⁻¹' CauchyMoments.ascendingChamber N = {x | StrictAnti x} := by
    ext x
    change StrictMono (reverse x) ↔ StrictAnti x
    rw [show reverse x = x ∘ Fin.rev from CauchyMoments.tuplePermutation_apply _ _]
    constructor
    · intro h i j hij
      have h' := h (Fin.rev_lt_rev.mpr hij)
      simpa only [Function.comp_apply, Fin.rev_rev] using h'
    · intro h i j hij
      exact h (Fin.rev_lt_rev.mpr hij)
  have hchamber : (∫⁻ x in CauchyMoments.ascendingChamber N, F x) =
      ∫⁻ x in descendingChamber N, F x := by
    rw [← (CauchyMoments.measurePreserving_tuplePermutation Fin.revPerm).setLIntegral_comp_preimage_emb
      reverse.measurableEmbedding F (CauchyMoments.ascendingChamber N)]
    change (∫⁻ x in reverse ⁻¹' CauchyMoments.ascendingChamber N, F (reverse x)) = _
    simp only [hpre, hreverse]
    have hstrict : MeasurableSet {x : Row N | StrictAnti x} := by
      rw [← hpre]
      exact reverse.measurable (CauchyMoments.measurableSet_ascendingChamber N)
    rw [← lintegral_indicator hstrict, ← lintegral_indicator (measurableSet_descendingChamber N)]
    apply lintegral_congr
    intro x
    by_cases h : StrictAnti x
    · rw [Set.indicator_of_mem (show x ∈ {x : Row N | StrictAnti x} from h),
        Set.indicator_of_mem (show x ∈ descendingChamber N from h.antitone)]
    · rw [Set.indicator_of_notMem h]
      by_cases ha : Antitone x
      · rw [Set.indicator_of_mem (show x ∈ descendingChamber N from ha), hzero x]
        exact fun hi => h (ha.strictAnti_of_injective hi)
      · exact (Set.indicator_of_notMem ha F).symm
  rw [← hchamber]
  exact CauchyMoments.lintegral_symmetric_eq_factorial_mul_ascendingChamber F hperm hzero

/-- The permutation factor between the two versions of Winn's integral in
Proposition 2.5, equations (10) and (11). -/
theorem integral_traceWeightedDensity_eq_factorial_mul_descending {N : ℕ} (s h : ℝ)
    (hi : Integrable (traceWeightedDensity (N := N) s h)) :
    (∫ x : Row N, traceWeightedDensity s h x) =
      (N.factorial : ℝ) * ∫ x in descendingChamber N, traceWeightedDensity s h x := by
  have hnonneg (x : Row N) : 0 ≤ traceWeightedDensity s h x :=
    mul_nonneg (huaPickrellWeight_nonneg s x) (Real.rpow_nonneg (abs_nonneg _) _)
  have he := lintegral_traceWeightedDensity_eq_factorial_mul_descending (N := N) s h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnonneg),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall hnonneg)] at he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hnonneg), ENNReal.toReal_mul,
    ENNReal.toReal_natCast] using congrArg ENNReal.toReal he

theorem huaPickrellNormalizer_pos (N : ℕ) (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    0 < huaPickrellNormalizer N s := by
  unfold huaPickrellNormalizer
  have := finiteGammaProduct_pos N s hs
  positivity

theorem integrable_traceRpowMoment_iff {N : ℕ} (s h : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    Integrable (fun x => |traceSum x| ^ (2 * h)) (huaPickrell N s) ↔
      Integrable (traceWeightedDensity s h) (volume.restrict (descendingChamber N)) := by
  have hZ := huaPickrellNormalizer_pos N s hs
  unfold huaPickrell
  rw [integrable_withDensity_iff_integrable_smul'
    ((measurable_huaPickrellWeight s).div_const _).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (huaPickrellWeight_nonneg s _) hZ.le),
    smul_eq_mul, div_mul_eq_mul_div]
  change Integrable (fun x => traceWeightedDensity s h x / huaPickrellNormalizer N s) _ ↔ _
  constructor
  · intro hi
    simpa only [div_mul_cancel₀ _ hZ.ne'] using hi.mul_const (huaPickrellNormalizer N s)
  · intro hi
    exact hi.div_const _

/-- The density substitution in the proof of Proposition 2.7, before applying (12). -/
theorem traceRpowMoment_eq_ordered_integral {N : ℕ} (s h : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    traceRpowMoment N s h =
      (∫ x in descendingChamber N, traceWeightedDensity s h x) / huaPickrellNormalizer N s := by
  have hZ := huaPickrellNormalizer_pos N s hs
  unfold traceRpowMoment huaPickrell
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_huaPickrellWeight (N := N) s).div_const _).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (huaPickrellWeight_nonneg s _) hZ.le),
    smul_eq_mul, div_mul_eq_mul_div]
  exact integral_div _ _

end

end JointMoments
