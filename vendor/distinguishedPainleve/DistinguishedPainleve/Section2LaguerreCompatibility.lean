import DistinguishedPainleve.Section2LaguerreAuxiliaryA
import DistinguishedPainleve.Section2LaguerreAuxiliaryB
import DistinguishedPainleve.Section2LaguerreSigmaDerivative
import DistinguishedPainleve.Section2LaguerreDiagonal

open MeasureTheory Polynomial Set

namespace DistinguishedPainleve

noncomputable section

private theorem pairing_add_left_shift {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (P Q R : ℝ[X]) :
    deformedLaguerrePairing α tilt t (P + Q) R =
      deformedLaguerrePairing α tilt t P R + deformedLaguerrePairing α tilt t Q R := by
  unfold deformedLaguerrePairing
  simp only [Polynomial.eval_add, add_mul]
  exact integral_add (integrableOn_deformedLaguerrePairing hα ht P R)
    (integrableOn_deformedLaguerrePairing hα ht Q R)

private theorem pairing_smul_left_shift (α tilt t c : ℝ) (P Q : ℝ[X]) :
    deformedLaguerrePairing α tilt t (c • P) Q = c * deformedLaguerrePairing α tilt t P Q := by
  simp only [deformedLaguerrePairing, Polynomial.eval_smul, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem pairing_shift_X {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (P Q : ℝ[X]) :
    deformedLaguerrePairing α (tilt - 1) t (X * P) Q =
      deformedLaguerrePairing α tilt t P Q - t * deformedLaguerrePairing α (tilt - 1) t P Q := by
  unfold deformedLaguerrePairing
  rw [← integral_const_mul, ← integral_sub (integrableOn_deformedLaguerrePairing hα ht P Q)
    ((integrableOn_deformedLaguerrePairing (tilt := tilt - 1) hα ht P Q).const_mul t)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x + t := add_pos hx ht
  have hpow : (x + t) ^ tilt = (x + t) ^ (tilt - 1) * (x + t) := by
    calc
      _ = (x + t) ^ (tilt - 1 + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add hx', Real.rpow_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_X, deformedLaguerreWeight]
  rw [hpow]
  ring

/-- The first ladder compatibility relation (S₁) at each positive
rank, using the recurrence paired against the one-step lower tilt. -/
theorem deformedLaguerre_firstCompatibility {α tilt t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (n : ℕ) {z : ℝ} (hz : z ≠ 0) (hzt : z + t ≠ 0) :
    let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
    let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα' ht (n + 1)
    let R := deformedLaguerreR (tilt := tilt) hα' ht (n + 1)
    let r := deformedLaguerreLittleR (tilt := tilt) hα' ht
    laguerreLadderB ((n + 2 : ℕ) : ℝ) t (r (n + 1)) z +
      laguerreLadderB ((n + 1 : ℕ) : ℝ) t (r n) z =
        (z - a) * laguerreLadderA t R z - laguerrePotentialDeriv α tilt t z := by
  let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
  let P := deformedLaguerrePolynomial (tilt := tilt) hα' ht
  let h := deformedLaguerreNorm (tilt := tilt) hα' ht
  let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα' ht (n + 1)
  let R := deformedLaguerreR (tilt := tilt) hα' ht (n + 1)
  let r := deformedLaguerreLittleR (tilt := tilt) hα' ht
  let J := deformedLaguerrePairing α (tilt - 1) t
  have hne (m : ℕ) : h m ≠ 0 := (deformedLaguerreNorm_pos hα' ht m).ne'
  have hRec : X * P (n + 1) = P (n + 2) + a • P (n + 1) + (h (n + 1) / h n) • P n :=
    deformedLaguerrePolynomial_recurrence hα' ht n
  have hLeft : J (X * P (n + 1)) (P (n + 1)) = h (n + 1) - t * J (P (n + 1)) (P (n + 1)) :=
    pairing_shift_X hα' ht _ _
  have hRight : J (X * P (n + 1)) (P (n + 1)) =
      J (P (n + 2)) (P (n + 1)) + a * J (P (n + 1)) (P (n + 1)) +
        (h (n + 1) / h n) * J (P (n + 1)) (P n) := by
    change deformedLaguerrePairing α (tilt - 1) t (X * P (n + 1)) (P (n + 1)) = _
    rw [hRec, pairing_add_left_shift hα' ht, pairing_add_left_shift hα' ht,
      pairing_smul_left_shift, pairing_smul_left_shift]
    have hsym : deformedLaguerrePairing α (tilt - 1) t (P n) (P (n + 1)) =
        J (P (n + 1)) (P n) := by
      unfold J deformedLaguerrePairing
      simp only [mul_comm ((P n).eval _) ((P (n + 1)).eval _)]
    rw [hsym]
  have hResidues : r (n + 1) + r n = tilt - (t + a) * R := by
    have he := hRight.symm.trans hLeft
    change tilt * J (P (n + 2)) (P (n + 1)) / h (n + 1) +
        tilt * J (P (n + 1)) (P n) / h n =
      tilt - (t + a) * (tilt * J (P (n + 1)) (P (n + 1)) / h (n + 1))
    have hN := hne n
    have hN' := hne (n + 1)
    field_simp [hN, hN'] at he ⊢
    linear_combination tilt * he
  have hA : a = 2 * ((n + 1 : ℕ) : ℝ) + 1 + α + tilt - t * R :=
    deformedLaguerreRecurrenceAlpha_eq hα ht (n + 1)
  change laguerreLadderB ((n + 2 : ℕ) : ℝ) t (r (n + 1)) z +
      laguerreLadderB ((n + 1 : ℕ) : ℝ) t (r n) z =
        (z - a) * laguerreLadderA t R z - laguerrePotentialDeriv α tilt t z
  unfold laguerreLadderB laguerreLadderA laguerrePotentialDeriv
  push_cast at hA ⊢
  field_simp [hz, hzt]
  linear_combination (z + t) * hA - t * hResidues

/-- The monic recurrence at rank zero, with no predecessor term. -/
private theorem deformedLaguerrePolynomial_recurrence_zero {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) :
    let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
    X * P 0 = P 1 + deformedLaguerreRecurrenceAlpha (tilt := tilt) hα ht 0 • P 0 := by
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
  let h := deformedLaguerreNorm (tilt := tilt) hα ht
  let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα ht 0
  have hMono := deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα ht 0
  have hP₀ : P 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hMono.1 hMono.2
  have hA₀ : a = deformedLaguerrePairing α tilt t (P 0) X / h 0 := by
    change deformedLaguerrePairing α tilt t (X * P 0) (P 0) / h 0 = _
    rw [hP₀, mul_one]
    unfold deformedLaguerrePairing
    simp only [mul_comm (X.eval _) ((1 : ℝ[X]).eval _)]
  have hP₁ := deformedLaguerrePolynomial_gramSchmidt (tilt := tilt) hα ht 1
  change P 1 = X ^ 1 - ∑ j ∈ Finset.range 1,
    (deformedLaguerrePairing α tilt t (P j) (X ^ (1 : ℕ)) / h j) • P j at hP₁
  simp only [pow_one, Finset.sum_range_one, ← hA₀] at hP₁
  change X * P 0 = P 1 + a • P 0
  rw [hP₁, hP₀, mul_one, sub_add_cancel]

/-- The rank-zero compatibility relation, with (B_0=0). -/
theorem deformedLaguerre_firstCompatibility_zero {α tilt t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {z : ℝ} (hz : z ≠ 0) (hzt : z + t ≠ 0) :
    let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
    let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα' ht 0
    let R := deformedLaguerreR (tilt := tilt) hα' ht 0
    let r := deformedLaguerreLittleR (tilt := tilt) hα' ht 0
    laguerreLadderB 1 t r z = (z - a) * laguerreLadderA t R z - laguerrePotentialDeriv α tilt t z := by
  let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
  let P := deformedLaguerrePolynomial (tilt := tilt) hα' ht
  let h := deformedLaguerreNorm (tilt := tilt) hα' ht
  let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα' ht 0
  let R := deformedLaguerreR (tilt := tilt) hα' ht 0
  let r := deformedLaguerreLittleR (tilt := tilt) hα' ht 0
  let J := deformedLaguerrePairing α (tilt - 1) t
  have hne : h 0 ≠ 0 := (deformedLaguerreNorm_pos hα' ht 0).ne'
  have hRec : X * P 0 = P 1 + a • P 0 := deformedLaguerrePolynomial_recurrence_zero hα' ht
  have hLeft : J (X * P 0) (P 0) = h 0 - t * J (P 0) (P 0) :=
    pairing_shift_X hα' ht _ _
  have hRight : J (X * P 0) (P 0) = J (P 1) (P 0) + a * J (P 0) (P 0) := by
    change deformedLaguerrePairing α (tilt - 1) t (X * P 0) (P 0) = _
    rw [hRec, pairing_add_left_shift hα' ht, pairing_smul_left_shift]
  have hResidue : r = tilt - (t + a) * R := by
    have he := hRight.symm.trans hLeft
    change tilt * J (P 1) (P 0) / h 0 = tilt - (t + a) * (tilt * J (P 0) (P 0) / h 0)
    field_simp [hne]
    linear_combination tilt * he
  have hA : a = 1 + α + tilt - t * R := by
    simpa only [Nat.cast_zero, mul_zero, zero_add] using
      deformedLaguerreRecurrenceAlpha_eq (tilt := tilt) hα ht 0
  change laguerreLadderB 1 t r z = (z - a) * laguerreLadderA t R z - laguerrePotentialDeriv α tilt t z
  unfold laguerreLadderB laguerreLadderA laguerrePotentialDeriv
  field_simp [hz, hzt]
  linear_combination (z + t) * hA - t * hResidue

/-- The remaining second compatibility relation (S₂) for the actual
finite Laguerre polynomials and every spectral point away from the poles. -/
def ActualDeformedLaguerreSecondCompatibility : Prop :=
  ∀ (α tilt t : ℝ) (hα : 0 < α) (ht : 0 < t) (z : ℝ), z ≠ 0 → z + t ≠ 0 →
    let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
    let A := fun k : ℕ => laguerreLadderA t (deformedLaguerreR (tilt := tilt) hα' ht k) z
    let B : ℕ → ℝ := fun
      | 0 => 0
      | k + 1 => laguerreLadderB ((k + 1 : ℕ) : ℝ) t
          (deformedLaguerreLittleR (tilt := tilt) hα' ht k) z
    let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα' ht
    let β : ℕ → ℝ := fun
      | 0 => 0
      | k + 1 => deformedLaguerreBeta k α tilt t
    ∀ k : ℕ, 1 + (z - a k) * (B (k + 1) - B k) =
      β (k + 1) * A (k + 1) - β k * A (k - 1)

theorem actualDeformedLaguerreLadderSumRule_of_secondCompatibility
    (hSecond : ActualDeformedLaguerreSecondCompatibility) : ActualDeformedLaguerreLadderSumRule := by
  intro n α tilt t hα ht
  dsimp only
  intro z hz hzt
  let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
  let A := fun k : ℕ => laguerreLadderA t (deformedLaguerreR (tilt := tilt) hα' ht k) z
  let B : ℕ → ℝ := fun
    | 0 => 0
    | k + 1 => laguerreLadderB ((k + 1 : ℕ) : ℝ) t
        (deformedLaguerreLittleR (tilt := tilt) hα' ht k) z
  let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα' ht
  let β : ℕ → ℝ := fun
    | 0 => 0
    | k + 1 => deformedLaguerreBeta k α tilt t
  let V := laguerrePotentialDeriv α tilt t z
  have hFirst (k : ℕ) : B (k + 1) + B k = (z - a k) * A k - V := by
    cases k with
    | zero =>
      simpa only [B, A, a, V, Nat.cast_one, zero_add, add_zero] using
        deformedLaguerre_firstCompatibility_zero (tilt := tilt) hα ht hz hzt
    | succ k =>
      exact deformedLaguerre_firstCompatibility (tilt := tilt) hα ht k hz hzt
  have hSecond' (k : ℕ) : 1 + (z - a k) * (B (k + 1) - B k) =
      β (k + 1) * A (k + 1) - β k * A (k - 1) := hSecond α tilt t hα ht z hz hzt k
  have hsum := orthogonalLadder_sumRule A B a β z V rfl rfl hFirst hSecond' (n + 1)
  rw [← Fin.sum_univ_eq_sum_range A] at hsum
  change B (n + 1) ^ 2 + V * B (n + 1) +
    (∑ j : Fin (n + 1), laguerreLadderA t (deformedLaguerreR (tilt := tilt) hα' ht j.val) z) =
      β (n + 1) * A (n + 1) * A ((n + 1) - 1) at hsum
  rw [sum_laguerreLadderA] at hsum
  simpa only [B, A, V, β, Nat.add_sub_cancel_right, add_assoc] using hsum

/-- Theorem 1.2 follows from (S₂) for the actual deformed Laguerre weight. -/
theorem theorem1_2_of_secondCompatibility
    (hSecond : ActualDeformedLaguerreSecondCompatibility) : Theorem1_2 :=
  theorem1_2_of_actual_sumRule (actualDeformedLaguerreLadderSumRule_of_secondCompatibility hSecond)

private theorem pairing_symm (α tilt t : ℝ) (P Q : ℝ[X]) :
    deformedLaguerrePairing α tilt t P Q = deformedLaguerrePairing α tilt t Q P := by
  unfold deformedLaguerrePairing
  simp only [mul_comm (P.eval _) (Q.eval _)]

private theorem pairing_sub_smul_left {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (P Q U : ℝ[X]) (b : ℝ) :
    deformedLaguerrePairing α tilt t (P - b • Q) U =
      deformedLaguerrePairing α tilt t P U - b * deformedLaguerrePairing α tilt t Q U := by
  rw [sub_eq_add_neg, ← neg_smul, pairing_add_left_shift hα ht, pairing_smul_left_shift,
    neg_mul, ← sub_eq_add_neg]

private theorem pairing_sub_smul_right {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (P Q U : ℝ[X]) (b : ℝ) :
    deformedLaguerrePairing α tilt t P (Q - b • U) =
      deformedLaguerrePairing α tilt t P Q - b * deformedLaguerrePairing α tilt t P U := by
  rw [pairing_symm α tilt t P, pairing_sub_smul_left hα ht, pairing_symm α tilt t Q,
    pairing_symm α tilt t U]

/-- The pairing against the rational potential difference quotient, written
using the two shifted weights already used to define the ladder functions. -/
private def laguerreDifferencePairing (α tilt t z : ℝ) (P Q : ℝ[X]) : ℝ :=
  α * deformedLaguerrePairing (α - 1) tilt t P Q / z +
    tilt * deformedLaguerrePairing α (tilt - 1) t P Q / (z + t)

private theorem differencePairing_symm (α tilt t z : ℝ) (P Q : ℝ[X]) :
    laguerreDifferencePairing α tilt t z P Q = laguerreDifferencePairing α tilt t z Q P := by
  rw [laguerreDifferencePairing, laguerreDifferencePairing, pairing_symm (α - 1) tilt t P Q,
    pairing_symm α (tilt - 1) t P Q]

private theorem differencePairing_sub_smul_left {α tilt t z : ℝ} (hα : 0 < α) (ht : 0 < t)
    (P Q U : ℝ[X]) (b : ℝ) :
    laguerreDifferencePairing α tilt t z (P - b • Q) U =
      laguerreDifferencePairing α tilt t z P U - b * laguerreDifferencePairing α tilt t z Q U := by
  unfold laguerreDifferencePairing
  rw [pairing_sub_smul_left (by linarith [hα] : -1 < α - 1) ht,
    pairing_sub_smul_left (by linarith [hα] : -1 < α) ht]
  ring

private theorem differencePairing_sub_smul_right {α tilt t z : ℝ} (hα : 0 < α) (ht : 0 < t)
    (P Q U : ℝ[X]) (b : ℝ) :
    laguerreDifferencePairing α tilt t z P (Q - b • U) =
      laguerreDifferencePairing α tilt t z P Q - b * laguerreDifferencePairing α tilt t z P U := by
  rw [differencePairing_symm α tilt t z P, differencePairing_sub_smul_left hα ht,
    differencePairing_symm α tilt t z Q, differencePairing_symm α tilt t z U]

private theorem differencePairing_square_difference {α tilt t z : ℝ} (hα : 0 < α) (ht : 0 < t)
    (P Q : ℝ[X]) (b : ℝ) :
    laguerreDifferencePairing α tilt t z (P + b • Q) (P - b • Q) =
      laguerreDifferencePairing α tilt t z P P - b ^ 2 * laguerreDifferencePairing α tilt t z Q Q := by
  have hadd : P + b • Q = P - (-b) • Q := by rw [neg_smul, sub_neg_eq_add]
  rw [hadd, differencePairing_sub_smul_left hα ht, differencePairing_sub_smul_right hα ht,
    differencePairing_sub_smul_right hα ht, differencePairing_symm α tilt t z Q P]
  ring

/-- Multiplying the potential difference quotient by the spatial variable
minus the spectral variable exposes the potential difference. Spatial
integration by parts supplies the derivative of the two polynomials. -/
private theorem differencePairing_mul_X {α tilt t z : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hz : z ≠ 0) (hzt : z + t ≠ 0) (P Q : ℝ[X]) :
    laguerreDifferencePairing α tilt t z (X * P) Q =
      z * laguerreDifferencePairing α tilt t z P Q +
        (deformedLaguerrePairing α tilt t P.derivative Q +
          deformedLaguerrePairing α tilt t P Q.derivative) -
        laguerrePotentialDeriv α tilt t z * deformedLaguerrePairing α tilt t P Q := by
  have hbase : deformedLaguerrePairing (α - 1) tilt t (X * P) Q =
      deformedLaguerrePairing α tilt t P Q := by
    unfold deformedLaguerrePairing
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : x ≠ 0 := (show (0 : ℝ) < x from hx).ne'
    simp only [Polynomial.eval_mul, Polynomial.eval_X, deformedLaguerreWeight,
      Real.rpow_sub_one hx0]
    field_simp [hx0]
  unfold laguerreDifferencePairing laguerrePotentialDeriv
  rw [hbase, pairing_shift_X (by linarith [hα] : -1 < α) ht,
    deformedLaguerrePairing_spatial_deriv hα ht]
  field_simp [hz, hzt]
  ring

/-- Factor the adjacent polynomial squares and apply the potential
difference identity to the factor supplied by the three-term recurrence. -/
private theorem differencePairing_recurrence {α tilt t z : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hz : z ≠ 0) (hzt : z + t ≠ 0) (P Q R : ℝ[X]) (a b h : ℝ)
    (hrec : X * P = Q + a • P + b • R)
    (horth : deformedLaguerrePairing α tilt t P (Q - b • R) = 0)
    (hder : deformedLaguerrePairing α tilt t P.derivative (Q - b • R) +
      deformedLaguerrePairing α tilt t P (Q - b • R).derivative = h) :
    laguerreDifferencePairing α tilt t z Q Q - b ^ 2 * laguerreDifferencePairing α tilt t z R R =
      h + (z - a) * (laguerreDifferencePairing α tilt t z Q P -
        b * laguerreDifferencePairing α tilt t z R P) := by
  have hfactor : Q + b • R = X * P - a • P := by rw [hrec]; abel
  rw [← differencePairing_square_difference hα ht, hfactor, differencePairing_sub_smul_left hα ht,
    differencePairing_mul_X hα ht hz hzt, horth, mul_zero, sub_zero, hder,
    differencePairing_sub_smul_right hα ht, differencePairing_symm α tilt t z P Q,
    differencePairing_symm α tilt t z P R]
  ring

/-- The second ladder compatibility relation (S₂) for the actual
deformed Laguerre polynomials, including the rank-zero case. -/
theorem actualDeformedLaguerreSecondCompatibility : ActualDeformedLaguerreSecondCompatibility := by
  intro α tilt t hα ht z hz hzt
  let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
  let P := deformedLaguerrePolynomial (tilt := tilt) hα' ht
  let h := deformedLaguerreNorm (tilt := tilt) hα' ht
  let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα' ht
  let A := fun k : ℕ => laguerreLadderA t (deformedLaguerreR (tilt := tilt) hα' ht k) z
  let B : ℕ → ℝ := fun
    | 0 => 0
    | k + 1 => laguerreLadderB ((k + 1 : ℕ) : ℝ) t
        (deformedLaguerreLittleR (tilt := tilt) hα' ht k) z
  let β : ℕ → ℝ := fun
    | 0 => 0
    | k + 1 => deformedLaguerreBeta k α tilt t
  let J := laguerreDifferencePairing α tilt t z
  let I := deformedLaguerrePairing α tilt t
  change ∀ k : ℕ, 1 + (z - a k) * (B (k + 1) - B k) =
    β (k + 1) * A (k + 1) - β k * A (k - 1)
  have hnorm (k : ℕ) : h k ≠ 0 := (deformedLaguerreNorm_pos hα' ht k).ne'
  have hA (k : ℕ) : A k = J (P k) (P k) / h k :=
    (deformedLaguerreAuxiliaryA_eq hα ht k z).symm
  have hB (k : ℕ) : B (k + 1) = J (P (k + 1)) (P k) / h k :=
    (deformedLaguerreAuxiliaryB_eq hα ht k z).symm
  have hβ (k : ℕ) : β (k + 1) = h (k + 1) / h k :=
    deformedLaguerreBeta_eq_norm_ratio k hα' ht
  have horth (i j : ℕ) (hij : i ≠ j) : I (P i) (P j) = 0 :=
    deformedLaguerrePolynomial_orthogonal hα' ht hij
  have hderiv (k : ℕ) : I (P (k + 1)).derivative (P k) = ((k + 1 : ℕ) : ℝ) * h k :=
    deformedLaguerrePairing_derivative_successor hα' ht k
  have hlower (i j : ℕ) (hij : i ≤ j) : I (P j) (P i).derivative = 0 := by
    apply deformedLaguerrePolynomial_orthogonal_of_degree_lt hα' ht
    have hMonic := (deformedLaguerrePolynomial_monic_natDegree hα' ht (tilt := tilt) i).1
    have hD : (P i).degree = (i : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hMonic.ne_zero,
        (deformedLaguerrePolynomial_monic_natDegree hα' ht (tilt := tilt) i).2]
    exact (Polynomial.degree_derivative_lt hMonic.ne_zero).trans_le
      (hD ▸ (show (i : WithBot ℕ) ≤ (j : WithBot ℕ) by exact_mod_cast hij))
  intro k
  cases k with
  | zero =>
    have hRec : X * P 0 = P 1 + a 0 • P 0 + (0 : ℝ) • P 0 := by
      simpa only [zero_smul, add_zero] using deformedLaguerrePolynomial_recurrence_zero hα' ht
    have hOrth : I (P 0) (P 1 - (0 : ℝ) • P 0) = 0 := by
      simpa only [zero_smul, sub_zero] using horth 0 1 (by decide)
    have hDer : I (P 0).derivative (P 1 - (0 : ℝ) • P 0) +
        I (P 0) (P 1 - (0 : ℝ) • P 0).derivative = h 0 := by
      simp only [zero_smul, sub_zero]
      change deformedLaguerrePairing α tilt t (P 0).derivative (P 1) +
        deformedLaguerrePairing α tilt t (P 0) (P 1).derivative = _
      rw [pairing_symm α tilt t (P 0).derivative, pairing_symm α tilt t (P 0)]
      change I (P 1) (P 0).derivative + I (P 1).derivative (P 0) = _
      rw [hlower 0 1 (by decide), hderiv 0]
      norm_num
    have he := differencePairing_recurrence hα ht hz hzt (P 0) (P 1) (P 0) (a 0) 0 (h 0)
      hRec hOrth hDer
    change J (P 1) (P 1) - 0 ^ 2 * J (P 0) (P 0) =
      h 0 + (z - a 0) * (J (P 1) (P 0) - 0 * J (P 0) (P 0)) at he
    rw [hB 0, hβ 0, hA 1]
    change 1 + (z - a 0) * (J (P 1) (P 0) / h 0 - 0) =
      h 1 / h 0 * (J (P 1) (P 1) / h 1) - 0 * A 0
    convert congrArg (fun w : ℝ => w / h 0) he.symm using 1 <;>
      (field_simp [hnorm 0, hnorm 1]; ring)
  | succ k =>
    let b := h (k + 1) / h k
    let U := P (k + 2) - b • P k
    have hRec : X * P (k + 1) = P (k + 2) + a (k + 1) • P (k + 1) + b • P k :=
      deformedLaguerrePolynomial_recurrence hα' ht k
    have hOrth : I (P (k + 1)) U = 0 := by
      change deformedLaguerrePairing α tilt t (P (k + 1)) (P (k + 2) - b • P k) = 0
      rw [pairing_sub_smul_right hα' ht]
      change I (P (k + 1)) (P (k + 2)) - b * I (P (k + 1)) (P k) = _
      rw [horth _ _ (by omega), horth _ _ (by omega), mul_zero, sub_zero]
    have hDer : I (P (k + 1)).derivative U + I (P (k + 1)) U.derivative = h (k + 1) := by
      change deformedLaguerrePairing α tilt t (P (k + 1)).derivative (P (k + 2) - b • P k) +
        deformedLaguerrePairing α tilt t (P (k + 1)) (P (k + 2) - b • P k).derivative = _
      rw [Polynomial.derivative_sub, Polynomial.derivative_smul,
        pairing_sub_smul_right hα' ht, pairing_sub_smul_right hα' ht,
        pairing_symm α tilt t (P (k + 1)).derivative (P (k + 2)),
        pairing_symm α tilt t (P (k + 1)) (P (k + 2)).derivative]
      change (I (P (k + 2)) (P (k + 1)).derivative - b * I (P (k + 1)).derivative (P k)) +
        (I (P (k + 2)).derivative (P (k + 1)) - b * I (P (k + 1)) (P k).derivative) = _
      rw [hlower (k + 1) (k + 2) (by omega), hlower k (k + 1) (by omega),
        hderiv k, hderiv (k + 1)]
      dsimp only [b]
      push_cast
      field_simp [hnorm k]
      ring
    have he := differencePairing_recurrence hα ht hz hzt (P (k + 1)) (P (k + 2)) (P k)
      (a (k + 1)) b (h (k + 1)) hRec hOrth hDer
    change J (P (k + 2)) (P (k + 2)) - b ^ 2 * J (P k) (P k) =
      h (k + 1) + (z - a (k + 1)) * (J (P (k + 2)) (P (k + 1)) -
        b * J (P k) (P (k + 1))) at he
    rw [show k.succ - 1 = k by omega, hB (k + 1), hB k, hβ (k + 1), hβ k, hA (k + 2), hA k]
    have hsym : J (P k) (P (k + 1)) = J (P (k + 1)) (P k) :=
      differencePairing_symm α tilt t z _ _
    rw [hsym] at he
    dsimp only [b] at he
    convert congrArg (fun w : ℝ => w / h (k + 1)) he.symm using 1 <;>
      field_simp [hnorm k, hnorm (k + 1), hnorm (k + 2)]

/-- The finite-rank Painlevé V identity of Proposition 2.3. -/
theorem proposition2_3 : Proposition2_3 :=
  proposition2_3_of_actual_sumRule
    (actualDeformedLaguerreLadderSumRule_of_secondCompatibility actualDeformedLaguerreSecondCompatibility)

/-- The finite-rank characteristic-function equation of Proposition 2.1. -/
theorem proposition2_1 : Proposition2_1 :=
  proposition2_1_of_proposition2_3 proposition2_3

/-- The Painlevé III equation and boundary conditions for every real
parameter in the range of Theorem 1.2. -/
theorem theorem1_2 : Theorem1_2 :=
  theorem1_2_of_proposition2_3 proposition2_3

end

end DistinguishedPainleve
