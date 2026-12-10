module

public import ExchangeableArrays.HankelAppendixMatrices

/-! The exact rank and shape coefficients of the lower appendix matrices. -/

@[expose] public section

namespace ExchangeableArrays.HankelAppendix

/-- The shape-affine entries of `Q₀`, with coefficients read at shapes zero and one. -/
theorem Q0_apply_eq_shape_affine (l : ℕ) (s : ℂ) (i : Fin l) (j : Fin (l - 1)) :
    Q0 l s i j = Q0 l 0 i j + s * (Q0 l 1 i j - Q0 l 0 i j) := by
  simp only [Q0, div_eq_mul_inv]
  split_ifs <;> ring

/-- The lower matrix `Q₀` is affine in shape. -/
theorem Q0_eq_shape_affine (l : ℕ) (s : ℂ) :
    Q0 l s = Q0 l 0 + s • (Q0 l 1 - Q0 l 0) := by
  ext i j
  simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
    Q0_apply_eq_shape_affine l s i j

/-- The exact four coefficients of a `Q₂` entry in the rank and shape. -/
theorem Q2_apply_eq_rank_shape_bilinear (l : ℕ) (N s : ℂ) (i : Fin l) (j : Fin (l - 2)) :
    Q2 l N s i j = Q2 l 0 0 i j + N * (Q2 l 1 0 i j - Q2 l 0 0 i j) +
      s * (Q2 l 0 1 i j - Q2 l 0 0 i j) +
      (N * s) * (Q2 l 1 1 i j - Q2 l 1 0 i j - Q2 l 0 1 i j + Q2 l 0 0 i j) := by
  simp only [Q2, div_eq_mul_inv]
  split_ifs <;> ring

/-- The lower matrix `Q₂` is affine in each of rank and shape, with the explicit
mixed coefficient obtained by subtracting the two separate increments. -/
theorem Q2_eq_rank_shape_bilinear (l : ℕ) (N s : ℂ) :
    Q2 l N s = Q2 l 0 0 + N • (Q2 l 1 0 - Q2 l 0 0) + s • (Q2 l 0 1 - Q2 l 0 0) +
      (N * s) • (Q2 l 1 1 - Q2 l 1 0 - Q2 l 0 1 + Q2 l 0 0) := by
  ext i j
  simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
    Q2_apply_eq_rank_shape_bilinear l N s i j

end ExchangeableArrays.HankelAppendix
