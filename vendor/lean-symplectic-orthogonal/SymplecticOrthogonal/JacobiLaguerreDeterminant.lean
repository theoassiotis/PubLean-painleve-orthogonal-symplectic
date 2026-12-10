module

public import SymplecticOrthogonal.Painleve
public import SymplecticOrthogonal.LaguerreTodaGram
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Reversed Jacobi Hankel entries transform into deformed Laguerre moments
under the reciprocal change of variables. Translating the monomials is
unitriangular and therefore preserves the determinant. -/

open Filter Function Matrix MeasureTheory Set
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- Change variables by `x = t / (y + t)` in a single Jacobi entry. -/
theorem integral_jacobiReciprocal_eq_laguerre (c b : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ c * (1 - x) ^ b * Real.exp (-t / x)) =
      (t ^ (c + 1) * Real.exp (-t)) *
        ∫ y in Ioi (0 : ℝ), (y + t) ^ (-c - b - 2) * y ^ b * Real.exp (-y) := by
  let g (y : ℝ) := t / (y + t)
  have hderiv (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt g (-t / (y + t) ^ 2) (Ioi 0) y := by
    have hz := add_pos hy ht
    have h := (hasDerivAt_const y t).div ((hasDerivAt_id' y).add_const t) hz.ne'
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1
    simp only [zero_mul, mul_one, zero_sub]
  have hinj : InjOn g (Ioi (0 : ℝ)) := by
    intro y hy z hz he
    change t / (y + t) = t / (z + t) at he
    have he' := (div_eq_div_iff (add_pos hy ht).ne' (add_pos hz ht).ne').mp he
    exact (add_right_cancel ((mul_left_cancel₀ ht.ne' he'))).symm
  have hImage : g '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hz := add_pos hy ht
      exact ⟨div_pos ht hz, (div_lt_one hz).2 (by linarith [show 0 < y from hy])⟩
    · rintro ⟨hx, hx1⟩
      have hy : 0 < t / x - t := by
        apply sub_pos.mpr
        exact (lt_div_iff₀ hx).mpr (by nlinarith)
      refine ⟨t / x - t, hy, ?_⟩
      change t / (t / x - t + t) = x
      rw [sub_add_cancel]
      field_simp
  let F (x : ℝ) := x ^ c * (1 - x) ^ b * Real.exp (-t / x)
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj F
  rw [hImage] at h
  change (∫ x in Ioo (0 : ℝ) 1, F x) = _
  rw [h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hz := add_pos hy ht
  change abs (-t / (y + t) ^ 2) * F (t / (y + t)) =
    (t ^ (c + 1) * Real.exp (-t)) * ((y + t) ^ (-c - b - 2) * y ^ b * Real.exp (-y))
  have hd : 1 - t / (y + t) = y / (y + t) := by field_simp; ring
  have he : -t / (t / (y + t)) = -t + -y := by field_simp; ring
  have hp : (y + t) ^ (-c - b - 2) = ((y + t) ^ c * (y + t) ^ b * (y + t) ^ (2 : ℕ))⁻¹ := by
    rw [show -c - b - 2 = -(c + b + 2) by ring, Real.rpow_neg hz.le,
      Real.rpow_add hz, Real.rpow_add hz, Real.rpow_two]
  unfold F
  rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg ht.le (sq_nonneg _)), hd, he,
    Real.div_rpow ht.le hz.le, Real.div_rpow (le_of_lt hy) hz.le, Real.exp_add,
    Real.rpow_add ht, Real.rpow_one, hp, _root_.mul_inv_rev, _root_.mul_inv_rev]
  ring

/-- The matrix of the change of basis from ordinary monomials to translated monomials. -/
private def monomialTranslation (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => (i.val.choose j.val : ℝ) * t ^ (i.val - j.val)

private theorem monomialTranslation_det (N : ℕ) (t : ℝ) :
    (monomialTranslation N t).det = 1 := by
  have h : (monomialTranslation N t).IsLowerTriangular := by
    intro i j hij
    simp [monomialTranslation, Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [monomialTranslation]

private theorem monomialTranslation_sum {N : ℕ} (t y : ℝ) (i : Fin N) :
    (y + t) ^ i.val = ∑ j : Fin N, monomialTranslation N t i j * y ^ j.val := by
  change (y + t) ^ i.val =
    ∑ j : Fin N, ((i.val.choose j.val : ℝ) * t ^ (i.val - j.val)) * y ^ j.val
  rw [add_pow, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => (i.val.choose j : ℝ) * t ^ (i.val - j) * y ^ j)]
  have h₁ : (Finset.range (i.val + 1)) ⊆ Finset.range N := by
    intro j hj
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le i.isLt)
  let f (j : ℕ) := (i.val.choose j : ℝ) * t ^ (i.val - j) * y ^ j
  have h₂ : ∑ j ∈ Finset.range (i.val + 1), f j = ∑ j ∈ Finset.range N, f j :=
    Finset.sum_subset h₁ fun j _ hj =>
      by simp [f, Nat.choose_eq_zero_of_lt (by
        have hge := Nat.le_of_not_lt (fun hj' => hj (Finset.mem_range.mpr hj'))
        omega : i.val < j)]
  rw [← h₂]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  ring

/-- A common translation of both monomial bases leaves the positive moment
determinant unchanged. -/
theorem det_translatedMonomialGram (N : ℕ) (t : ℝ) (w : ℝ → ℝ)
    (hI : ∀ k : ℕ, IntegrableOn (fun y => y ^ k * w y) (Ioi (0 : ℝ))) :
    (Matrix.of (fun i j : Fin N =>
      ∫ y in Ioi (0 : ℝ), (y + t) ^ (i.val + j.val) * w y)).det =
      (positiveMonomialGram N w).det := by
  let P := monomialTranslation N t
  let G := positiveMonomialGram N w
  have hM : Matrix.of (fun i j : Fin N =>
      ∫ y in Ioi (0 : ℝ), (y + t) ^ (i.val + j.val) * w y) = P * G * P.transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    let f (k l : Fin N) (y : ℝ) := (P i k * P j l) * (y ^ (k.val + l.val) * w y)
    have hf (k l : Fin N) : IntegrableOn (f k l) (Ioi 0) := (hI _).const_mul _
    calc
      _ = ∫ y in Ioi (0 : ℝ), ∑ k, ∑ l, f k l y := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y _
        change (y + t) ^ (i.val + j.val) * w y = ∑ k, ∑ l, f k l y
        rw [pow_add, monomialTranslation_sum t y i, monomialTranslation_sum t y j]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        simp only [f, P, pow_add]
        ring
      _ = ∑ k, ∑ l, ∫ y in Ioi (0 : ℝ), f k l y := by
        rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hf k l)]
        congr with k
        rw [integral_finsetSum _ fun l _ => hf k l]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        simp only [f, integral_const_mul, G, positiveMonomialGram, Matrix.of_apply]
        ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, monomialTranslation_det, one_mul,
    mul_one]

/-- The deformed weight found after the Jacobi reciprocal substitution. -/
def jacobiLaguerreWeight (N : ℕ) (a b t y : ℝ) : ℝ :=
  (y + t) ^ (-a - b - 2 * (N : ℝ)) * y ^ b * Real.exp (-y)

private theorem jacobiHankelEntry_eq_shiftedLaguerre (N : ℕ) (a b : ℝ)
    (j : ℕ) {t : ℝ} (ht : 0 < t) :
    jacobiHankelEntry N a b j t =
      (t ^ (a + 2 * (N : ℝ) - 1 - (j : ℝ)) * Real.exp (-t)) *
        ∫ y in Ioi (0 : ℝ), (y + t) ^ j * jacobiLaguerreWeight N a b t y := by
  change (∫ x in Ioo (0 : ℝ) 1,
    x ^ (a + 2 * (N : ℝ) - 2 - (j : ℝ)) * (1 - x) ^ b * Real.exp (-t / x)) = _
  rw [integral_jacobiReciprocal_eq_laguerre _ _ ht]
  rw [show a + 2 * (N : ℝ) - 2 - (j : ℝ) + 1 =
      a + 2 * (N : ℝ) - 1 - (j : ℝ) by ring]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hz := add_pos hy ht
  simp only [jacobiLaguerreWeight, ← Real.rpow_natCast, mul_assoc]
  rw [← mul_assoc ((y + t) ^ (j : ℝ)) ((y + t) ^ (-a - b - 2 * (N : ℝ))),
    ← Real.rpow_add hz]
  congr 2
  ring

private theorem twice_sum_fin_val {N : ℕ} (hN : 0 < N) :
    2 * (∑ i : Fin N, (i.val : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
  have h := congrArg (fun u : ℕ => (u : ℝ)) (Finset.sum_range_id_mul_two N)
  push_cast [Nat.cast_sub hN] at h
  rw [Fin.sum_univ_eq_sum_range]
  linarith

private theorem jacobiHankel_factors {N : ℕ} (hN : 0 < N) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (∏ i : Fin N, t ^ (a + 2 * (N : ℝ) - 1 - (i.val : ℝ)) * Real.exp (-t)) *
      (∏ j : Fin N, t ^ (-(j.val : ℝ))) =
      t ^ ((N : ℝ) * (a + (N : ℝ))) * Real.exp (-(N : ℝ) * t) := by
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos ht, ← Real.rpow_sum_of_pos ht,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  rw [mul_right_comm, ← Real.rpow_add ht, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := twice_sum_fin_val hN
  have hs : (N : ℝ) * (a + 2 * (N : ℝ) - 1) - (∑ i : Fin N, (i.val : ℝ)) +
        -(∑ i : Fin N, (i.val : ℝ)) = (N : ℝ) * (a + (N : ℝ)) := by
    linear_combination h.symm
  rw [hs]
  congr 2
  ring

/-- The zero-shift Jacobi Hankel determinant is the Laguerre determinant
times the explicit positive reciprocal-substitution factor. -/
theorem jacobiHankel_eq_laguerreGram {N : ℕ} (hN : 0 < N) (a b : ℝ) {t : ℝ} (ht : 0 < t)
    (hI : ∀ k : ℕ, IntegrableOn (fun y => y ^ k * jacobiLaguerreWeight N a b t y)
      (Ioi (0 : ℝ))) :
    jacobiShiftedHankel N a b t (fun _ => 0) =
      (t ^ ((N : ℝ) * (a + (N : ℝ))) * Real.exp (-(N : ℝ) * t)) *
        (positiveMonomialGram N (jacobiLaguerreWeight N a b t)).det := by
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    ∫ y in Ioi (0 : ℝ), (y + t) ^ (i.val + j.val) * jacobiLaguerreWeight N a b t y
  let r (i : Fin N) := t ^ (a + 2 * (N : ℝ) - 1 - (i.val : ℝ)) * Real.exp (-t)
  let c (j : Fin N) := t ^ (-(j.val : ℝ))
  have hM : Matrix.of (fun i j : Fin N => jacobiHankelEntry N a b (i.val + j.val + 0) t) =
      Matrix.of (fun i j => r i * (Matrix.of (fun k l => c l * M k l)) i j) := by
    ext i j
    simp only [Matrix.of_apply, add_zero, jacobiHankelEntry_eq_shiftedLaguerre _ _ _ _ ht,
      r, c, M, Nat.cast_add]
    rw [show a + 2 * (N : ℝ) - 1 - ((i.val : ℝ) + (j.val : ℝ)) =
        a + 2 * (N : ℝ) - 1 - (i.val : ℝ) + -(j.val : ℝ) by ring,
      Real.rpow_add ht]
    ring
  unfold jacobiShiftedHankel
  rw [hM, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, jacobiHankel_factors hN a ht]
  congr 1
  exact det_translatedMonomialGram N t _ hI

end SymplecticOrthogonal
