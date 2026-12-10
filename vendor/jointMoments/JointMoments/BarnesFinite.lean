import JointMoments.BarnesShift

/-! The finite Barnes form of the Gamma normalizer in Theorem 2.4. -/
open scoped BigOperators
namespace JointMoments

/-- A finite Gamma product telescopes by the proved Barnes functional equation. -/
theorem gamma_prod_eq_barnesG {u : ℝ} (hu : -1 < u) (N : ℕ) :
    (∏ j ∈ Finset.range N, Real.Gamma (u + ((j + 1 : ℕ) : ℝ))) =
      barnesG (u + (N : ℝ) + 1) / barnesG (u + 1) := by
  induction N with
  | zero => simp [ne_of_gt (barnesG_pos (u + 1))]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have hp : 0 < u + (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have he : u + ((N + 1 : ℕ) : ℝ) + 1 = (u + (N : ℝ) + 1) + 1 := by push_cast; ring
    rw [he, barnesG_add_one hp]
    have he' : u + ((N + 1 : ℕ) : ℝ) = u + (N : ℝ) + 1 := by push_cast; ring
    rw [he']
    ring

/-- The exact Gamma normalizer agrees with the Barnes quotient printed in Theorem 2.4. -/
theorem finiteGammaProduct_eq_barnesG (N : ℕ) {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    finiteGammaProduct N s =
      (barnesG ((N : ℝ) + 2 * s + 1) * barnesG ((N : ℝ) + 1) * barnesG (s + 1) ^ 2) /
        (barnesG ((N : ℝ) + s + 1) ^ 2 * barnesG (2 * s + 1)) := by
  rw [finiteGammaProduct_eq, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow]
  have h1 := gamma_prod_eq_barnesG (show -1 < 2 * s by linarith) N
  have h2 := gamma_prod_eq_barnesG (show -1 < (0 : ℝ) by norm_num) N
  have h3 := gamma_prod_eq_barnesG (show -1 < s by linarith) N
  simp only [zero_add, barnesG_one, div_one] at h2
  rw [h1, h2, h3]
  have hp1 : barnesG (s + 1) ≠ 0 := (barnesG_pos _).ne'
  have hp2 : barnesG (2 * s + 1) ≠ 0 := (barnesG_pos _).ne'
  have hp3 : barnesG (s + (N : ℝ) + 1) ≠ 0 := (barnesG_pos _).ne'
  rw [show 2 * s + (N : ℝ) + 1 = (N : ℝ) + 2 * s + 1 by ring,
    show s + (N : ℝ) + 1 = (N : ℝ) + s + 1 by ring] at *
  field_simp

theorem barnesConstant_pos (s : ℝ) : 0 < barnesConstant s := by
  unfold barnesConstant
  exact div_pos (pow_pos (barnesG_pos _) 2) (barnesG_pos _)


end JointMoments
