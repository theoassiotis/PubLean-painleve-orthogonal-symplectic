module

public import SymplecticOrthogonal.Ensembles
import InverseWishart.ReciprocalDensity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite inverse elementary moments under the ordinary Laguerre law.
Each coordinate occurs at most once in an elementary factor, so the
integrability bound depends on the number of factors, counted with
multiplicity, as in Proposition 1.4. -/

open Finset MeasureTheory Set
open scoped BigOperators ENNReal

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

private theorem integrableOn_laguerre_polynomial (a : ℝ) (ha : -1 < a) (d : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ d * (x ^ a * Real.exp (-x))) (Ioi 0) := by
  induction d generalizing a with
  | zero =>
    have hi := Real.GammaIntegral_convergent (s := a + 1) (by linarith)
    simpa only [pow_zero, one_mul, add_sub_cancel_right, mul_comm] using hi
  | succ d ih =>
    have hi := (ih a ha).add (ih (a + 1) (by linarith))
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.add_apply]
    rw [Real.rpow_add (show 0 < x from hx), Real.rpow_one, pow_succ]
    ring

private theorem elementary_le_prod_add_one {N : ℕ} (k : ℕ) {y : Fin N → ℝ}
    (hy : ∀ j, 0 ≤ y j) :
    finiteElementary k y ≤ (2 : ℝ) ^ N * ∏ j, (1 + y j) := by
  classical
  let P := ∏ j, (1 + y j)
  have hP : 0 ≤ P := prod_nonneg fun j _ => by linarith [hy j]
  unfold finiteElementary
  calc
    _ ≤ ∑ _S ∈ (univ : Finset (Fin N)).powersetCard k, P := by
      apply sum_le_sum
      intro S _
      exact (prod_le_prod₀ (fun i _ => hy i) (fun i _ => by linarith [hy i])).trans
        (prod_le_prod_of_subset_of_one_le₀ (subset_univ S)
          (fun i _ => by linarith [hy i]) (fun i _ _ => by linarith [hy i]))
    _ ≤ (2 : ℝ) ^ N * P := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
      apply mul_le_mul_of_nonneg_right _ hP
      exact_mod_cast Nat.choose_le_two_pow N k

private theorem laguerre_vandermonde_sq_le {N : ℕ} {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    InverseWishart.vandermonde x ^ 2 ≤ (∏ j, (1 + x j)) ^ (2 * (InverseWishart.indexPairs N).card) := by
  classical
  let P := ∏ j, (1 + x j)
  have hi (j : Fin N) : x j ≤ P := by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    rw [show 1 + x j = ∏ i ∈ {j}, (1 + x i) by simp]
    exact prod_le_prod_of_subset_of_one_le₀ (subset_univ {j})
      (fun i _ => by linarith [hx i]) (fun i _ _ => by linarith [hx i])
  rw [InverseWishart.vandermonde, ← sq_abs, abs_prod]
  apply pow_le_pow_left₀ (prod_nonneg fun _ _ => abs_nonneg _) ?_ 2 |>.trans
    (show ((∏ _p ∈ InverseWishart.indexPairs N, P) ^ 2) ≤ _ by
      rw [prod_const, ← pow_mul, mul_comm])
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p _
  apply abs_le.mpr
  constructor <;> linarith [hi p.1, hi p.2, hx p.1, hx p.2]

private theorem measurableSet_laguerreChamber (N : ℕ) :
    MeasurableSet (InverseWishart.positiveChamber N) := by
  change MeasurableSet ({x : Fin N → ℝ | Antitone x} ∩ {x | ∀ i, 0 < x i})
  apply isClosed_antitone.measurableSet.inter
  rw [show {x : Fin N → ℝ | ∀ i, 0 < x i} =
    ⋂ i : Fin N, {x | 0 < x i} by ext x; simp]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- Finite Laguerre observables for Proposition 1.4 are integrable under the
sharp per-coordinate bound (H<a+1). -/
theorem integrable_laguerre_elementaryMoment {N m : ℕ} {a : ℝ} (h : Fin m → ℕ)
    (ha : (∑ j, (h j : ℝ)) < a + 1) :
    Integrable (elementaryMoment (N := N) h) (InverseWishart.laguerreEigenvalueLaw a N) := by
  classical
  let H := ∑ j, h j
  let d := 2 * (InverseWishart.indexPairs N).card
  let w (x : Fin N → ℝ) := InverseWishart.vandermonde x ^ 2 *
    ∏ j, InverseWishart.laguerreWeight a (x j)
  let μ := volume.restrict (InverseWishart.positiveChamber N)
  have hm : Measurable (elementaryMoment (N := N) h) := by
    unfold elementaryMoment finiteElementary
    fun_prop
  have hw : Measurable w := by
    have hv : Measurable (@InverseWishart.vandermonde N) := by
      unfold InverseWishart.vandermonde
      fun_prop
    exact (hv.pow_const 2).mul (Finset.measurable_prod _ fun j _ =>
      ((measurable_pi_apply j).pow_const a).mul
        (Real.continuous_exp.measurable.comp (measurable_pi_apply j).neg))
  have hH : -1 < a - (H : ℝ) := by
    push_cast [H]
    linarith
  let B := (Set.univ : Set (Fin N)).pi fun _ => Ioi (0 : ℝ)
  let g (x : ℝ) := (1 + x) ^ (H + d) * (x ^ (a - (H : ℝ)) * Real.exp (-x))
  have hg : Integrable (fun x : Fin N → ℝ => ∏ j, g (x j)) μ := by
    refine Integrable.mono_measure (ν := volume.restrict B) ?_
      (Measure.restrict_mono (show InverseWishart.positiveChamber N ⊆ B from
        fun _ hx j _ => hx.2 j)
        (le_refl volume))
    change Integrable _ (volume.restrict (univ.pi fun _ : Fin N => Ioi (0 : ℝ)))
    rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ => integrableOn_laguerre_polynomial _ hH _
  have hcomp : Integrable (fun x => w x * elementaryMoment h x) μ := by
    apply (hg.const_mul (((2 : ℝ) ^ N) ^ H)).mono' (hw.mul hm).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_laguerreChamber N)] with x hx
    have hpos : ∀ j, 0 < x j := hx.2
    let P := ∏ i, (1 + (x i)⁻¹)
    have he (k : ℕ) : 0 ≤ finiteElementary k (fun j => (x j)⁻¹) := by
      unfold finiteElementary
      exact sum_nonneg fun _ _ => prod_nonneg fun j _ => (inv_pos.mpr (hpos j)).le
    have heM : 0 ≤ elementaryMoment h x :=
      prod_nonneg fun j _ => pow_nonneg (he (j.val + 1)) _
    have heB : elementaryMoment h x ≤ (((2 : ℝ) ^ N) * P) ^ H := by
      unfold elementaryMoment H
      rw [← prod_pow_eq_pow_sum]
      exact prod_le_prod₀ (fun j _ => pow_nonneg (he (j.val + 1)) _)
        (fun j _ => pow_le_pow_left₀ (he (j.val + 1))
          (elementary_le_prod_add_one _ (fun i => (inv_pos.mpr (hpos i)).le)) _)
    have hwN (j : Fin N) : 0 ≤ InverseWishart.laguerreWeight a (x j) := by
      unfold InverseWishart.laguerreWeight
      exact mul_nonneg (Real.rpow_nonneg (hpos j).le _) (Real.exp_pos _).le
    have hwM : 0 ≤ w x := mul_nonneg (sq_nonneg _) (prod_nonneg fun j _ => hwN j)
    change ‖w x * elementaryMoment h x‖ ≤ ((2 : ℝ) ^ N) ^ H * ∏ j, g (x j)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwM heM)]
    calc
      _ ≤ ((∏ j, (1 + x j)) ^ d * ∏ j, InverseWishart.laguerreWeight a (x j)) *
          (((2 : ℝ) ^ N) * P) ^ H := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (laguerre_vandermonde_sq_le hpos)
            (prod_nonneg fun j _ => hwN j)) heB heM
          (mul_nonneg (pow_nonneg (prod_nonneg fun j _ => by linarith [hpos j]) d)
            (prod_nonneg fun j _ => hwN j))
      _ = ((2 : ℝ) ^ N) ^ H *
          (((∏ j, (1 + x j)) ^ d * ∏ j, InverseWishart.laguerreWeight a (x j)) * P ^ H) := by
        rw [mul_pow]
        ring
      _ = _ := by
        congr 1
        unfold P
        rw [← Finset.prod_pow, ← Finset.prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
        apply prod_congr rfl
        intro j _
        have hj := hpos j
        have hdiv : 1 + (x j)⁻¹ = (1 + x j) * (x j)⁻¹ := by
          rw [add_mul, one_mul, mul_inv_cancel₀ hj.ne', add_comm]
        have hpow : ((x j)⁻¹) ^ H = (x j) ^ (-(H : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg hj.le]
        rw [hdiv, mul_pow, hpow]
        unfold g InverseWishart.laguerreWeight
        rw [pow_add, sub_eq_add_neg, Real.rpow_add hj]
        change ((1 + x j) ^ d * ((x j) ^ a * Real.exp (-x j))) *
          ((1 + x j) ^ H * (x j) ^ (-(H : ℝ))) =
          (1 + x j) ^ H * (1 + x j) ^ d *
            (((x j) ^ a * (x j) ^ (-(H : ℝ))) * Real.exp (-x j))
        ring
  have hraw : Integrable (elementaryMoment (N := N) h)
      (μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
    have hfinite : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ∞ :=
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal hfinite]
    refine hcomp.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_laguerreChamber N)] with x hx
    rw [ENNReal.toReal_ofReal, smul_eq_mul]
    unfold w InverseWishart.laguerreWeight
    exact mul_nonneg (sq_nonneg _) (prod_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (hx.2 j).le _) (Real.exp_pos _).le)
  let raw := μ.withDensity (fun x => ENNReal.ofReal (w x))
  change Integrable _ ((raw univ)⁻¹ • raw)
  by_cases hz : raw univ = 0
  · have hzero : raw = 0 := (Measure.measure_univ_eq_zero).mp hz
    simp [hzero]
  exact hraw.smul_measure (ENNReal.inv_ne_top.mpr hz)

/-- The determinant power under the inverse-Laguerre spectral law after
dividing the native scale-two eigenvalues by two. -/
theorem integrable_inverseLaguerre_scaledDetPow {N : ℕ} {a : ℝ} (hN : 0 < N)
    (p : ℕ) (ha : (p : ℝ) < a + 1) :
    Integrable (fun y : Fin N → ℝ => (∏ j, y j / 2) ^ p)
      (InverseWishart.inverseLaguerreEigenvalueLaw a N) := by
  classical
  let i : Fin N := ⟨N - 1, by omega⟩
  let h : Fin N → ℕ := fun j => if j = i then p else 0
  have hh : ∑ j, (h j : ℝ) = p := by simp [h]
  have hI := integrable_laguerre_elementaryMoment (N := N) h (hh.symm ▸ ha)
  have hf : Measurable (fun y : Fin N → ℝ => (∏ j, y j / 2) ^ p) := by fun_prop
  rw [← InverseWishart.laguerreEigenvalueLaw_map_reciprocalReverse a hN,
    integrable_map_measure hf.aestronglyMeasurable
      (InverseWishart.measurable_reciprocalReverse N 2).aemeasurable]
  refine hI.congr (ae_of_all _ fun x => ?_)
  have hord {y : Fin N → ℝ} : finiteElementary N y = ∏ j, y j := by
    unfold finiteElementary
    have hs : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        powersetCard_self (Finset.univ : Finset (Fin N))
    rw [hs, sum_singleton]
  have hi : i.val + 1 = N := by dsimp [i]; omega
  unfold elementaryMoment
  rw [prod_eq_single i]
  · rw [show h i = p by simp [h], hi, hord]
    change (∏ j, (x j)⁻¹) ^ p =
      (∏ j, InverseWishart.reciprocalReverse 2 x j / 2) ^ p
    congr 1
    calc
      _ = ∏ j, (x (Fin.rev j))⁻¹ :=
        (Equiv.prod_comp Fin.revPerm (fun j => (x j)⁻¹)).symm
      _ = _ := by
        apply prod_congr rfl
        intro j _
        unfold InverseWishart.reciprocalReverse
        ring
  · intro j _ hji
    simp [h, hji]
  · simp

end

end SymplecticOrthogonal
