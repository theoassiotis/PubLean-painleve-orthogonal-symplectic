module

public import JointMoments.FiniteNormalizer

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The common marginal in Proposition 2.11 and the finite Jensen estimate
in equation (17) of arXiv:2005.13961v2. -/

open CauchyMoments Filter MeasureTheory
open scoped BigOperators ENNReal

namespace JointMoments

@[expose] public noncomputable section

/-- The rank-one Pearson type IV law of a Hua–Pickrell diagonal entry. -/
def pearsonIV (s : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (cauchyWeight (s + 1) x / huaPickrellNormalizer 1 s)

theorem huaPickrellNormalizer_one (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    huaPickrellNormalizer 1 s =
      Real.sqrt Real.pi * Real.Gamma (s + 1 / 2) / Real.Gamma (s + 1) := by
  have hnorm := generalizedCauchyEigenvalueNormalizer_eq 1 s (by decide) hs
  have hs' : -1 / 2 < s := by linarith
  change generalizedCauchyEigenvalueNormalizer s 1 hs' = _ at hnorm
  rw [← one_mul (huaPickrellNormalizer 1 s)]
  rw [show (1 : ℝ) = ((1 : ℕ).factorial : ℝ) by norm_num, ← hnorm]
  simp only [generalizedCauchyEigenvalueNormalizer, Nat.factorial_one, Nat.cast_one, one_mul,
    Fin.prod_univ_one, generalizedCauchyFiniteNorm]
  change pseudoJacobiNorm (s + 1) 0 _ = _
  rw [pseudoJacobiNorm_zero, show s + 1 - 1 / 2 = s + 1 / 2 by ring]

theorem pearsonIV_eq_density (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    pearsonIV s = volume.withDensity (fun x => ENNReal.ofReal
      (Real.Gamma (s + 1) / (Real.sqrt Real.pi * Real.Gamma (s + 1 / 2)) *
        (1 + x ^ 2) ^ (-s - 1))) := by
  unfold pearsonIV
  rw [huaPickrellNormalizer_one s hs]
  congr 1
  funext x
  unfold cauchyWeight
  rw [show -(s + 1) = -s - 1 by ring, div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm]

theorem map_huaPickrell_one_eq_pearsonIV (s : ℝ) :
    (huaPickrell 1 s).map (fun x => x 0) = pearsonIV s := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : ∀ x : Row 1, e x = x 0 := fun _ => rfl
  have hch : descendingChamber 1 = Set.univ := by
    ext x
    simp only [descendingChamber, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i j _
    rw [Subsingleton.elim i j]
  have hW (x : Row 1) : huaPickrellWeight s x = cauchyWeight (s + 1) (e x) := by
    unfold huaPickrellWeight cauchyWeight eigenvalueVandermonde
    have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by
      ext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      simp
    simp only [Fin.prod_univ_one, hIoi, Finset.prod_empty, one_pow, one_mul, he, Nat.cast_one]
    rw [show -(1 : ℝ) - s = -(s + 1) by ring]
  ext U hU
  change (huaPickrell 1 s).map e U = pearsonIV s U
  rw [Measure.map_apply e.measurable hU, huaPickrell, hch, Measure.restrict_univ,
    withDensity_apply _ (e.measurable hU), pearsonIV, withDensity_apply _ hU]
  simp_rw [hW]
  have hp : MeasurePreserving e (volume : Measure (Row 1)) (volume : Measure ℝ) := by
    rw [volume_pi]
    exact measurePreserving_funUnique volume (Fin 1)
  with_unfolding_all
    exact hp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun x => ENNReal.ofReal (cauchyWeight (s + 1) x / huaPickrellNormalizer 1 s)) U

theorem integrable_absRpow_pearsonIV (s p : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (hp : 0 ≤ p) (hps : p < 2 * s + 1) :
    Integrable (fun x : ℝ => |x| ^ p) (pearsonIV s) := by
  have hZ := huaPickrellNormalizer_pos 1 s hs
  have hA : 1 / 2 < s + 1 - p / 2 := by linarith
  have hw : Measurable (cauchyWeight (s + 1)) := by unfold cauchyWeight; fun_prop
  have hρ := (hw.div_const (huaPickrellNormalizer 1 s)).ennreal_ofReal
  unfold pearsonIV
  rw [integrable_withDensity_iff_integrable_smul' hρ (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (cauchyWeight_pos (s + 1) _).le hZ.le), smul_eq_mul,
    div_mul_eq_mul_div]
  apply Integrable.div_const
  refine (integrable_cauchyWeight _ hA).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  have hx : |x| ^ (2 : ℝ) ≤ 1 + x ^ 2 := by rw [Real.rpow_two, sq_abs]; linarith
  have hpw : |x| ^ p ≤ (1 + x ^ 2) ^ (p / 2) := by
    calc
      _ = (|x| ^ (2 : ℝ)) ^ (p / 2) := by
        rw [← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx (div_nonneg hp (by norm_num))
  rw [Real.norm_of_nonneg (mul_nonneg (cauchyWeight_pos (s + 1) x).le (by positivity))]
  unfold cauchyWeight
  calc
    _ ≤ (1 + x ^ 2) ^ (-(s + 1)) * (1 + x ^ 2) ^ (p / 2) :=
      mul_le_mul_of_nonneg_left hpw (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by positivity : 0 < 1 + x ^ 2)]
      congr 1
      ring

private theorem abs_normalizedTrace_rpow_le {N : ℕ} (hN : 0 < N) (p : ℝ) (hp : 1 ≤ p)
    (x : Row N) :
    |normalizedTrace x| ^ p ≤ (∑ i : Fin N, |x i| ^ p) / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hweights : ∑ _ : Fin N, (N : ℝ)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ hN'.ne']
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin N => (N : ℝ)⁻¹) (fun i => |x i|)
    (fun _ _ => inv_nonneg.mpr hN'.le) hweights (fun _ _ => abs_nonneg _) hp
  simp only [← div_eq_inv_mul, ← Finset.sum_div] at hJ
  refine le_trans ?_ hJ
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
  unfold normalizedTrace traceSum
  rw [abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN'.le

/-- Equation (17). Jensen bounds the moment of a finite diagonal average by
the moment of its common marginal. -/
theorem absRpow_mean_le_common_marginal {N : ℕ} (hN : 0 < N)
    (p : ℝ) (hp : 1 ≤ p) (μ : Measure (Row N)) (ν : Measure ℝ)
    (hcone : ∀ i : Fin N, μ.map (fun x => x i) = ν)
    (hi : Integrable (fun x : ℝ => |x| ^ p) ν) :
    Integrable (fun x => |normalizedTrace x| ^ p) μ ∧
      (∫ x, |normalizedTrace x| ^ p ∂μ) ≤ ∫ y, |y| ^ p ∂ν := by
  have hcoord (i : Fin N) : Integrable (fun x : Row N => |x i| ^ p) μ := by
    have h := hcone i
    rw [← h] at hi
    exact hi.comp_measurable (measurable_pi_apply i)
  have hsum : Integrable (fun x : Row N => (∑ i : Fin N, |x i| ^ p) / (N : ℝ)) μ :=
    (integrable_finsetSum Finset.univ (fun i _ => hcoord i)).div_const _
  have hMeas : AEStronglyMeasurable (fun x : Row N => |normalizedTrace x| ^ p) μ := by
    unfold normalizedTrace traceSum
    fun_prop
  have hI : Integrable (fun x => |normalizedTrace x| ^ p) μ := by
    refine hsum.mono' hMeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact abs_normalizedTrace_rpow_le hN p hp x
  have hcoordInt (i : Fin N) : (∫ x : Row N, |x i| ^ p ∂μ) = ∫ y, |y| ^ p ∂ν := by
    rw [← hcone i, integral_map (measurable_pi_apply i).aemeasurable]
    fun_prop
  refine ⟨hI, le_trans (integral_mono hI hsum (abs_normalizedTrace_rpow_le hN p hp)) ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => hcoord i)]
  simp only [hcoordInt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne'))

end

end JointMoments
