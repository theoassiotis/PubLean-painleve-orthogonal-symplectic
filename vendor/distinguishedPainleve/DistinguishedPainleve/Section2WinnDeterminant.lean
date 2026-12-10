import DistinguishedPainleve.WinnEntry
import JointMoments.FiniteCharacteristicHankel
import MatrixBougerol.HuaPickrellComplexPowers

open Finset Matrix MeasureTheory Set
open scoped BigOperators

namespace DistinguishedPainleve

noncomputable section

private def cauchyBasePlus (x : ℝ) : ℂ := 1 + Complex.I * (x : ℂ)
private def cauchyBaseMinus (x : ℝ) : ℂ := 1 - Complex.I * (x : ℂ)
private def cauchyPhase (t x : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))

private theorem cauchyBasePlus_ne_zero (x : ℝ) : cauchyBasePlus x ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [cauchyBasePlus, Complex.mul_re] at hr

private theorem cauchyBaseMinus_ne_zero (x : ℝ) : cauchyBaseMinus x ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [cauchyBaseMinus, Complex.mul_re] at hr

private theorem cauchyBase_powers (w : ℂ) (x : ℝ) :
    cauchyBasePlus x ^ (-w) * cauchyBaseMinus x ^ (-w) =
      ((1 + (x : ℂ) ^ 2) ^ w)⁻¹ := by
  rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (cauchyBasePlus_ne_zero x),
    Complex.cpow_def_of_ne_zero (cauchyBaseMinus_ne_zero x)]
  have hb : 1 + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.cpow_def_of_ne_zero (hb.symm ▸ Complex.ofReal_ne_zero.mpr (by positivity)),
    ← Complex.exp_add]
  have hlog : Complex.log (cauchyBasePlus x) + Complex.log (cauchyBaseMinus x) =
      Complex.log (1 + (x : ℂ) ^ 2) := by
    rw [show cauchyBasePlus x = 1 + (x : ℂ) * Complex.I by unfold cauchyBasePlus; ring,
      show cauchyBaseMinus x = 1 - (x : ℂ) * Complex.I by unfold cauchyBaseMinus; ring,
      MatrixBougerol.HuaPickrellMatrix.log_one_add_mul_I,
      MatrixBougerol.HuaPickrellMatrix.log_one_sub_mul_I,
      hb, ← Complex.ofReal_log (by positivity)]
    push_cast
    ring
  rw [← add_mul, hlog]

private theorem cauchyPower_det {N : ℕ} (x : JointMoments.Row N) (u h : ℝ → ℂ)
    (hu : ∀ y, u y ≠ 0) (s : ℂ) :
    Matrix.det (fun i j : Fin N => u (x i) ^ (-(s + 1 + (j.val : ℂ))) * h (x i)) =
      (∏ i : Fin N, u (x i) ^ (-(s + (N : ℂ))) * h (x i)) *
        (Matrix.projVandermonde 1 (fun i => u (x i))).det := by
  let V : Matrix (Fin N) (Fin N) ℂ := Matrix.projVandermonde 1 (fun i => u (x i))
  let w (i : Fin N) := u (x i) ^ (-(s + (N : ℂ))) * h (x i)
  change _ = (∏ i, w i) * V.det
  rw [← Matrix.det_mul_column w V]
  congr 1
  funext i j
  have hn : j.rev.val + j.val + 1 = N := by
    have := j.isLt
    rw [Fin.val_rev]
    omega
  have hc : (j.rev.val : ℂ) + (j.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hn
  change _ = w i * V i j
  rw [show w i * V i j = (u (x i) ^ (-(s + (N : ℂ))) * (u (x i)) ^ j.rev.val) *
      h (x i) by simp [V, w, Matrix.projVandermonde_apply, mul_right_comm]]
  rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (hu _)]
  congr 2
  linear_combination -hc

private theorem cauchyProjective_det_mul {N : ℕ} (x : JointMoments.Row N) :
    (Matrix.projVandermonde 1 (fun i => cauchyBasePlus (x i))).det *
      (Matrix.projVandermonde 1 (fun i => cauchyBaseMinus (x i))).det =
      (CauchyMoments.eigenvalueVandermonde x : ℂ) ^ 2 := by
  simp only [Matrix.det_projVandermonde, Pi.one_apply, one_mul]
  rw [← Finset.prod_mul_distrib]
  simp_rw [← Finset.prod_mul_distrib]
  simp only [CauchyMoments.eigenvalueVandermonde, Complex.ofReal_prod, Complex.ofReal_sub]
  simp_rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp only [cauchyBasePlus, cauchyBaseMinus]
  calc
    _ = -(Complex.I ^ 2) * ((x j : ℂ) - (x i : ℂ)) ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]

private def winnCauchyLeft {N : ℕ} (s : ℂ) (j : Fin N) (x : ℝ) : ℂ :=
  cauchyBasePlus x ^ (-(s + 1 + (j.val : ℂ)))

private def winnCauchyRight {N : ℕ} (s : ℂ) (t : ℝ) (j : Fin N) (x : ℝ) : ℂ :=
  cauchyBaseMinus x ^ (-(s + 1 + (j.val : ℂ))) * cauchyPhase t x

private theorem winnCauchy_det_mul {N : ℕ} (s : ℂ) (t : ℝ) (x : JointMoments.Row N) :
    Matrix.det (fun i j : Fin N => winnCauchyLeft s j (x i)) *
      Matrix.det (fun i j : Fin N => winnCauchyRight s t j (x i)) =
      (CauchyMoments.eigenvalueVandermonde x : ℂ) ^ 2 *
        ∏ j : Fin N, Complex.exp (Complex.I * (t : ℂ) * (x j : ℂ)) /
          (1 + (x j : ℂ) ^ 2) ^ (s + (N : ℂ)) := by
  have hL : Matrix.det (fun i j : Fin N => winnCauchyLeft s j (x i)) =
      (∏ i : Fin N, cauchyBasePlus (x i) ^ (-(s + (N : ℂ)))) *
        (Matrix.projVandermonde 1 (fun i => cauchyBasePlus (x i))).det := by
    simpa only [one_mul, mul_one, winnCauchyLeft] using
      cauchyPower_det x cauchyBasePlus (fun _ => 1) cauchyBasePlus_ne_zero s
  simp only [winnCauchyRight]
  rw [hL, cauchyPower_det x cauchyBaseMinus
    (cauchyPhase t) cauchyBaseMinus_ne_zero s, mul_mul_mul_comm, cauchyProjective_det_mul,
    mul_comm _ ((CauchyMoments.eigenvalueVandermonde x : ℂ) ^ 2),
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← mul_assoc, cauchyBase_powers, div_eq_mul_inv, cauchyPhase, mul_comm]

private def winnShape {N : ℕ} (s : ℂ) (i : Fin N) : ℂ :=
  s + 1 + (i.val : ℂ)

private theorem winnShape_re_pos {N : ℕ} {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re)
    (i : Fin N) : 0 < (winnShape s i).re := by
  simp only [winnShape, Complex.add_re, Complex.one_re, Complex.natCast_re]
  linarith [show 0 ≤ (i.val : ℝ) from i.val.cast_nonneg]

private theorem winnShapes_sum_re_gt_one {N : ℕ} {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re)
    (i j : Fin N) : 1 < (winnShape s i).re + (winnShape s j).re := by
  simp only [winnShape, Complex.add_re, Complex.one_re, Complex.natCast_re]
  linarith [show 0 ≤ (i.val : ℝ) from i.val.cast_nonneg,
    show 0 ≤ (j.val : ℝ) from j.val.cast_nonneg]

private theorem winnCauchy_factor {N : ℕ} (s : ℂ) (t x : ℝ) (i j : Fin N) :
    winnCauchyLeft s i x * winnCauchyRight s t j x =
    Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) /
      ((1 + Complex.I * (x : ℂ)) ^ (winnShape s i) *
        (1 - Complex.I * (x : ℂ)) ^ (winnShape s j)) := by
  simp only [winnCauchyLeft, winnCauchyRight, cauchyBasePlus, cauchyBaseMinus,
    cauchyPhase, winnShape, Complex.cpow_neg, div_eq_mul_inv, mul_inv]
  ring

private def winnCauchyMatrix (N : ℕ) (s : ℂ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ∫ x, winnCauchyLeft s i x * winnCauchyRight s t j x

private theorem winnCauchy_integral_eq_det (N : ℕ) (s : ℂ) (t : ℝ)
    (hs : -(1 / 2 : ℝ) < s.re) :
    (∫ x : JointMoments.Row N,
      (CauchyMoments.eigenvalueVandermonde x : ℂ) ^ 2 *
        ∏ j : Fin N, Complex.exp (Complex.I * (t : ℂ) * (x j : ℂ)) /
          (1 + (x j : ℂ) ^ 2) ^ (s + (N : ℂ))) =
      (N.factorial : ℂ) * (winnCauchyMatrix N s t).det := by
  have hint (i j : Fin N) : Integrable (fun x => winnCauchyLeft s i x * winnCauchyRight s t j x) := by
    simp_rw [winnCauchy_factor]
    exact winnCauchyEntry_integrable (winnShapes_sum_re_gt_one hs i j) t
  have h := JointMoments.complex_andreief volume (winnCauchyLeft s) (winnCauchyRight s t) hint
  rw [← volume_pi] at h
  simp_rw [winnCauchy_det_mul] at h
  change _ = (N.factorial : ℂ) * (winnCauchyMatrix N s t).det at h
  exact h

private def winnLaguerreLeft {N : ℕ} (s : ℂ) (t : ℝ) (j : Fin N) (y : ℝ) : ℂ :=
  ((y : ℂ) + 2 * (t : ℂ)) ^ (s + (j.val : ℂ))

private def winnLaguerreRight {N : ℕ} (s : ℂ) (j : Fin N) (y : ℝ) : ℂ :=
  (y : ℂ) ^ (s + (j.val : ℂ)) * Complex.exp (-(y : ℂ))

private theorem laguerrePower_det {N : ℕ} (y : Fin N → ℂ) (h : Fin N → ℂ)
    (hy : ∀ i, y i ≠ 0) (s : ℂ) :
    Matrix.det (fun i j : Fin N => y i ^ (s + (j.val : ℂ)) * h i) =
      (∏ i : Fin N, y i ^ s * h i) * (Matrix.vandermonde y).det := by
  rw [← Matrix.det_mul_column _ (Matrix.vandermonde y)]
  congr 1
  funext i j
  change _ = (y i ^ s * h i) * y i ^ j.val
  rw [Complex.cpow_add _ _ (hy _), Complex.cpow_natCast]
  ring

private theorem winnLaguerre_det_mul {N : ℕ} (s : ℂ) {t : ℝ} (ht : 0 < t)
    {y : JointMoments.Row N} (hy : y ∈ positiveRows N) :
    Matrix.det (fun i j : Fin N => winnLaguerreLeft s t j (y i)) *
      Matrix.det (fun i j : Fin N => winnLaguerreRight s j (y i)) =
      (CauchyMoments.eigenvalueVandermonde y : ℂ) ^ 2 *
        ∏ j : Fin N, ((y j : ℂ) + 2 * (t : ℂ)) ^ s *
          (y j : ℂ) ^ s * Complex.exp (-(y j : ℂ)) := by
  have hL0 (i : Fin N) : (y i : ℂ) + 2 * (t : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.mul_re] at hre
    linarith [hy i]
  have hR0 (i : Fin N) : (y i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy i).ne'
  have hL : Matrix.det (fun i j : Fin N => winnLaguerreLeft s t j (y i)) =
      (∏ i : Fin N, ((y i : ℂ) + 2 * (t : ℂ)) ^ s) *
        (Matrix.vandermonde (fun i : Fin N => (y i : ℂ) + 2 * (t : ℂ))).det := by
    simpa only [winnLaguerreLeft, mul_one] using
      laguerrePower_det (fun i => (y i : ℂ) + 2 * (t : ℂ)) (fun _ => 1) hL0 s
  have hV : (Matrix.vandermonde (fun i : Fin N => (y i : ℂ))).det =
      (CauchyMoments.eigenvalueVandermonde y : ℂ) := by
    simp only [Matrix.det_vandermonde, CauchyMoments.eigenvalueVandermonde,
      Complex.ofReal_prod, Complex.ofReal_sub]
  simp only [winnLaguerreRight]
  rw [hL, laguerrePower_det _ _ hR0 s, Matrix.det_vandermonde_add, hV, mul_mul_mul_comm,
    ← pow_two, mul_comm _ ((CauchyMoments.eigenvalueVandermonde y : ℂ) ^ 2),
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc]

private theorem winnLaguerre_factor {N : ℕ} (s : ℂ) (t y : ℝ) (i j : Fin N) :
    winnLaguerreLeft s t i y * winnLaguerreRight s j y =
      ((y : ℂ) + 2 * (t : ℂ)) ^ (winnShape s i - 1) *
      (y : ℂ) ^ (winnShape s j - 1) * Complex.exp (-(y : ℂ)) := by
  simp only [winnLaguerreLeft, winnLaguerreRight, winnShape, add_right_comm s 1,
    add_sub_cancel_right, mul_assoc]

private def winnLaguerreMatrix (N : ℕ) (s : ℂ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ∫ y in Ioi (0 : ℝ), winnLaguerreLeft s t i y * winnLaguerreRight s j y

private theorem winnLaguerre_integral_eq_det (N : ℕ) (s : ℂ) (t : ℝ)
    (hs : -(1 / 2 : ℝ) < s.re) (ht : 0 < t) :
    laguerreDeformationIntegral N s (2 * (t : ℂ)) =
      (N.factorial : ℂ) * (winnLaguerreMatrix N s t).det := by
  have hint (i j : Fin N) :
      IntegrableOn (fun y => winnLaguerreLeft s t i y * winnLaguerreRight s j y) (Ioi 0) := by
    simp_rw [winnLaguerre_factor]
    exact winnLaguerreEntry_integrableOn (winnShape s i) (winnShape_re_pos hs j) ht
  have h := JointMoments.complex_andreief (volume.restrict (Ioi (0 : ℝ)))
    (winnLaguerreLeft s t) (winnLaguerreRight s) hint
  change _ = (N.factorial : ℂ) * (winnLaguerreMatrix N s t).det at h
  have hrows : positiveRows N = (Set.univ : Set (Fin N)).pi (fun _ => Ioi (0 : ℝ)) := by
    ext y
    simp [positiveRows, Set.mem_pi]
  have hmeasure : volume.restrict (positiveRows N) =
      Measure.pi (fun _ : Fin N => volume.restrict (Ioi (0 : ℝ))) := by
    rw [hrows, volume_pi, Measure.restrict_pi_pi]
  rw [← h, ← hmeasure, laguerreDeformationIntegral]
  apply integral_congr_ae
  have hmeas : MeasurableSet (positiveRows N) := by
    rw [hrows]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) hmeas] with y hy
  exact (winnLaguerre_det_mul s ht hy).symm

private def winnEntryScale {N : ℕ} (s : ℂ) (i : Fin N) : ℂ :=
  (2 : ℂ) ^ (-(i.val : ℂ)) * (Complex.Gamma (winnShape s i))⁻¹

private def winnCommonScale (s : ℂ) (t : ℝ) : ℂ :=
  (Real.pi : ℂ) * (2 : ℂ) ^ (-2 * s) * Complex.exp (-(t : ℂ))

private theorem winnCauchyMatrix_eq_scaled {N : ℕ} (s : ℂ) (t : ℝ)
    (hs : -(1 / 2 : ℝ) < s.re) (ht : 0 < t) :
    winnCauchyMatrix N s t = Matrix.of (fun i j =>
      (winnCommonScale s t * winnEntryScale s i) *
        (winnEntryScale s j * winnLaguerreMatrix N s t i j)) := by
  ext i j
  change (∫ x, winnCauchyLeft s i x * winnCauchyRight s t j x) = _
  simp_rw [winnCauchy_factor]
  rw [winnEntry (winnShape s i) (winnShape s j) t (winnShape_re_pos hs i)
    (winnShape_re_pos hs j) (winnShapes_sum_re_gt_one hs i j) ht]
  simp_rw [← winnLaguerre_factor]
  change (_ * _ * winnLaguerreMatrix N s t i j) = _
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpow : (2 : ℂ) * (2 : ℂ) ^ (1 - winnShape s i - winnShape s j) =
      (2 : ℂ) ^ (-2 * s) * ((2 : ℂ) ^ (-(i.val : ℂ)) * (2 : ℂ) ^ (-(j.val : ℂ))) := by
    conv_lhs => arg 1; rw [← Complex.cpow_one (2 : ℂ)]
    simp only [← Complex.cpow_add _ _ h2]
    congr 1
    simp only [winnShape]
    ring
  simp only [winnCommonScale, winnEntryScale, Matrix.of_apply, div_eq_mul_inv, mul_inv]
  linear_combination
    ((Real.pi : ℂ) * (Complex.Gamma (winnShape s i))⁻¹ *
      (Complex.Gamma (winnShape s j))⁻¹ * Complex.exp (-(t : ℂ)) *
      winnLaguerreMatrix N s t i j) * hpow

private theorem winnProductScale {N : ℕ} (hN : 0 < N) (s : ℂ) (t : ℝ) :
    (∏ i : Fin N, (winnCommonScale s t * winnEntryScale s i) * winnEntryScale s i) =
      (Real.pi : ℂ) ^ N / (2 : ℂ) ^ (((N : ℂ) + 2 * s - 1) * (N : ℂ)) *
      (∏ j : Fin N, (Complex.Gamma (winnShape s j) ^ 2)⁻¹) *
      Complex.exp (-(N : ℂ) * (t : ℂ)) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  let exponent (i : Fin N) := -2 * s - 2 * (i.val : ℂ)
  have hentry (i : Fin N) :
      (winnCommonScale s t * winnEntryScale s i) * winnEntryScale s i =
        (Real.pi : ℂ) * (2 : ℂ) ^ exponent i *
          (Complex.Gamma (winnShape s i) ^ 2)⁻¹ * Complex.exp (-(t : ℂ)) := by
    have hpow : (2 : ℂ) ^ (-2 * s) * (2 : ℂ) ^ (-(i.val : ℂ)) *
        (2 : ℂ) ^ (-(i.val : ℂ)) = (2 : ℂ) ^ exponent i := by
      simp only [← Complex.cpow_add _ _ h2]
      congr 1
      dsimp [exponent]
      ring
    simp only [winnCommonScale, winnEntryScale, mul_inv, pow_two]
    linear_combination
      ((Real.pi : ℂ) * (Complex.Gamma (winnShape s i))⁻¹ *
        (Complex.Gamma (winnShape s i))⁻¹ * Complex.exp (-(t : ℂ))) * hpow
  have hsumNat : (∑ i : Fin N, i.val) * 2 = N * (N - 1) := by
    have h : (∑ i : Fin N, i.val) = ∑ i ∈ Finset.range N, i :=
      Fin.sum_univ_eq_sum_range id N
    rw [h]
    exact Finset.sum_range_id_mul_two N
  have hsum : (∑ i : Fin N, (i.val : ℂ)) * 2 = (N : ℂ) * ((N : ℂ) - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℂ)) hsumNat
    push_cast [Nat.cast_sub hN] at h
    exact h
  have hsumExponent :
      (∑ i : Fin N, exponent i) = -(((N : ℂ) + 2 * s - 1) * (N : ℂ)) := by
    simp only [exponent, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    linear_combination -hsum
  have hprodPow : (∏ i : Fin N, (2 : ℂ) ^ exponent i) =
      ((2 : ℂ) ^ (((N : ℂ) + 2 * s - 1) * (N : ℂ)))⁻¹ := by
    rw [← Complex.cpow_neg, ← hsumExponent]
    simp only [Complex.cpow_def_of_ne_zero h2]
    rw [← Complex.exp_sum, Finset.mul_sum]
  simp_rw [hentry]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprodPow, ← Complex.exp_nat_mul, div_eq_mul_inv, mul_neg, neg_mul]

private theorem winnDeterminantScale {N : ℕ} (hN : 0 < N) (s : ℂ) (t : ℝ)
    (hs : -(1 / 2 : ℝ) < s.re) (ht : 0 < t) :
    (winnCauchyMatrix N s t).det =
      (Real.pi : ℂ) ^ N / (2 : ℂ) ^ (((N : ℂ) + 2 * s - 1) * (N : ℂ)) *
      (∏ j : Fin N, (Complex.Gamma (winnShape s j) ^ 2)⁻¹) *
      Complex.exp (-(N : ℂ) * (t : ℂ)) * (winnLaguerreMatrix N s t).det := by
  have hD := Matrix.det_mul_column (fun i : Fin N => winnCommonScale s t * winnEntryScale s i)
    (Matrix.of (fun i j => winnEntryScale s j * winnLaguerreMatrix N s t i j))
  simp only [Matrix.of_apply] at hD
  rw [winnCauchyMatrix_eq_scaled s t hs ht, hD,
    Matrix.det_mul_row (winnEntryScale s) (winnLaguerreMatrix N s t),
    ← mul_assoc, ← Finset.prod_mul_distrib,
    winnProductScale hN s t]

/-- Proposition 2.2, retaining the two Andréief determinants, the Gamma factors
from (41), and the translation invariance of the Laguerre Vandermonde. -/
theorem proposition2_2 : Proposition2_2 := by
  intro N s t hN hs ht
  rw [winnCauchy_integral_eq_det N s t hs, winnDeterminantScale hN s t hs ht,
    winnLaguerre_integral_eq_det N s t hs ht]
  simp only [winnShape]
  ring

end

end DistinguishedPainleve
