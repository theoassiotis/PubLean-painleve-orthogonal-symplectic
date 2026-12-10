import JointMoments.HuaPickrellAngularCD
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Trigonometric

/-! The reversed-polynomial and inverse-sine algebra in Qiu's proof of
Lemma 3.9. The quotient here is an explicit polynomial expression. Its
identification with the finite orthonormal kernel is a separate step. -/

open Polynomial
open scoped BigOperators
namespace JointMoments
noncomputable section

/-- The OPUC reversed conjugate polynomial. -/
def opucReverse (P : ℂ[X]) : ℂ[X] := P.reverse.map (starRingEnd ℂ)

/-- The exact reversed-polynomial identity on the unit circle. -/
theorem opucReverse_eval_unitCircle (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    (opucReverse P).eval z = z ^ P.natDegree * star (P.eval z) := by
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz₀)
  have h := Polynomial.eval₂_reverse_mul_pow (starRingEnd ℂ) z⁻¹ P
  simp only [invOf_eq_inv, inv_inv] at h
  have he : P.eval₂ (starRingEnd ℂ) z⁻¹ = star (P.eval z) := by
    rw [Complex.inv_eq_conj hz]
    exact Polynomial.eval₂_at_apply (p := P) (starRingEnd ℂ) z
  rw [he, ← Polynomial.eval_map] at h
  change (opucReverse P).eval z * z⁻¹ ^ P.natDegree = star (P.eval z) at h
  calc
    _ = ((opucReverse P).eval z * z⁻¹ ^ P.natDegree) * z ^ P.natDegree := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz₀, one_pow, mul_one]
    _ = star (P.eval z) * z ^ P.natDegree := by rw [h]
    _ = _ := mul_comm _ _

/-- Reversal preserves the boundary modulus used in the CD numerator. -/
theorem norm_opucReverse_eval_unitCircle (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(opucReverse P).eval z‖ = ‖P.eval z‖ := by
  rw [opucReverse_eval_unitCircle P hz, norm_mul, norm_pow, hz, one_pow, one_mul, norm_star]

/-- The denominator in the OPUC Christoffel–Darboux quotient has the exact
inverse-sine normalization used by Qiu after the angular scaling. -/
theorem norm_opuc_denominator (θ τ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((τ : ℂ) * Complex.I))‖ =
      2 * |Real.sin ((θ - τ) / 2)| := by
  have he : Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((τ : ℂ) * Complex.I)) =
      Complex.exp (((θ - τ : ℝ) : ℂ) * Complex.I) := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, norm_sub_rev, mul_comm (((θ - τ : ℝ) : ℂ)) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  norm_num [Real.norm_eq_abs, abs_mul]

/-- The explicit weighted OPUC quotient; equality with the finite kernel
requires the remaining circle Christoffel–Darboux identity. -/
def weightedOPUCQuotient (s : ℝ) (P : ℂ[X]) (θ τ : ℝ) : ℂ :=
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let w := Complex.exp ((τ : ℂ) * Complex.I)
  let a := ‖1 + z‖ ^ s
  let b := ‖1 + w‖ ^ s
  (((a : ℂ) * (opucReverse P).eval z) * star ((b : ℂ) * (opucReverse P).eval w) -
    ((a : ℂ) * P.eval z) * star ((b : ℂ) * P.eval w)) / (1 - z * star w)

/-- Complete numerator/denominator algebra for the inverse-sine CD bound.
Only the actual weighted boundary values of the polynomial are used. -/
theorem norm_weightedOPUCQuotient_le (s C : ℝ) (P : ℂ[X]) (θ τ : ℝ) (hC : 0 ≤ C)
    (hθ : ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ *
      ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ s ≤ C)
    (hτ : ‖P.eval (Complex.exp ((τ : ℂ) * Complex.I))‖ *
      ‖1 + Complex.exp ((τ : ℂ) * Complex.I)‖ ^ s ≤ C) :
    ‖weightedOPUCQuotient s P θ τ‖ ≤ C ^ 2 / |Real.sin ((θ - τ) / 2)| := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let w := Complex.exp ((τ : ℂ) * Complex.I)
  let a := ‖1 + z‖ ^ s
  let b := ‖1 + w‖ ^ s
  have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (norm_nonneg _) _
  have hplainθ : ‖(a : ℂ) * P.eval z‖ ≤ C := by
    change ‖P.eval z‖ * a ≤ C at hθ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
      mul_comm a ‖P.eval z‖]
    exact hθ
  have hplainτ : ‖(b : ℂ) * P.eval w‖ ≤ C := by
    change ‖P.eval w‖ * b ≤ C at hτ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb,
      mul_comm b ‖P.eval w‖]
    exact hτ
  have hrevθ : ‖(a : ℂ) * (opucReverse P).eval z‖ ≤ C := by
    rw [norm_mul, norm_opucReverse_eval_unitCircle P (Complex.norm_exp_ofReal_mul_I θ)]
    simpa only [norm_mul] using hplainθ
  have hrevτ : ‖(b : ℂ) * (opucReverse P).eval w‖ ≤ C := by
    rw [norm_mul, norm_opucReverse_eval_unitCircle P (Complex.norm_exp_ofReal_mul_I τ)]
    simpa only [norm_mul] using hplainτ
  have hnum : ‖((a : ℂ) * (opucReverse P).eval z) * star ((b : ℂ) * (opucReverse P).eval w) -
      ((a : ℂ) * P.eval z) * star ((b : ℂ) * P.eval w)‖ ≤ C * C + C * C := by
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · rw [norm_mul, norm_star]
      exact mul_le_mul hrevθ hrevτ (norm_nonneg _) hC
    · rw [norm_mul, norm_star]
      exact mul_le_mul hplainθ hplainτ (norm_nonneg _) hC
  change ‖_ / (1 - z * star w)‖ ≤ _
  rw [norm_div]
  calc
    _ ≤ (C * C + C * C) / ‖1 - z * star w‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ = _ := by
      rw [norm_opuc_denominator]
      ring

/-- For the actual angular orthonormal sequence supplied by the pinned
Golinskii theorem, its explicit CD quotient has the inverse-sine bound. -/
theorem exists_huaPickrellAngularSequence_quotient_bound (s : ℝ) (hs : 0 ≤ s) :
    ∃ P : ℕ → ℂ[X], ISDE.HuaPickrellAngularOrthonormalSequence s P ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (θ τ : ℝ),
        θ ∈ Set.Ioo (-Real.pi) Real.pi → τ ∈ Set.Ioo (-Real.pi) Real.pi →
        ‖weightedOPUCQuotient s (P j) θ τ‖ ≤ C ^ 2 / |Real.sin ((θ - τ) / 2)| := by
  obtain ⟨P, hP, C, hC, hbound⟩ := exists_huaPickrellAngularSequence_weighted_bound s hs
  exact ⟨P, hP, C, hC, fun j θ τ hθ hτ => norm_weightedOPUCQuotient_le s C (P j) θ τ hC
    (hbound j θ hθ) (hbound j τ hτ)⟩

end
end JointMoments
