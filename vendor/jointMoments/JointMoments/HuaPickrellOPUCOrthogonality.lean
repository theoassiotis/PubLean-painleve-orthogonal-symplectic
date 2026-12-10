import JointMoments.HuaPickrellAngularQuotient
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The reversed-polynomial orthogonality used in the OPUC
Christoffel–Darboux identity in Qiu, Lemma 3.9. -/

open Filter MeasureTheory Set Polynomial
open scoped BigOperators
namespace JointMoments
noncomputable section

private def paddedOPUCReverse (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  X ^ (m - P.natDegree) * opucReverse P

private theorem paddedOPUCReverse_natDegree_le (m : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ m) :
    (paddedOPUCReverse m P).natDegree ≤ m := by
  unfold paddedOPUCReverse opucReverse
  calc
    _ ≤ (X ^ (m - P.natDegree) : ℂ[X]).natDegree + (P.reverse.map (starRingEnd ℂ)).natDegree :=
      natDegree_mul_le
    _ ≤ (m - P.natDegree) + P.natDegree :=
      add_le_add (by simp) (natDegree_map_le.trans P.reverse_natDegree_le)
    _ = m := Nat.sub_add_cancel hP

private theorem paddedOPUCReverse_eval (m : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ m)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (paddedOPUCReverse m P).eval z = z ^ m * star (P.eval z) := by
  unfold paddedOPUCReverse
  rw [eval_mul, eval_pow, eval_X, opucReverse_eval_unitCircle P hz, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel hP]

theorem exists_angularPolynomial_expansion (P : ℕ → ℂ[X])
    (hP : ∀ j, (P j).degree = (j : WithBot ℕ)) (n : ℕ)
    (Q : ℂ[X]) (hQ : Q.natDegree < n) :
    ∃ c : Fin n → ℂ, ∑ i : Fin n, c i • P i.val = Q := by
  let S : Polynomial.Sequence ℂ := ⟨P, hP⟩
  have hSpan := S.span_degreeLT (m := n) (fun j _ =>
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero j)))
  have hRange : Set.range (fun i : Fin n => P i.val) = S '' Set.Iio n := by
    ext q
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.isLt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  rw [hRange, hSpan, mem_degreeLT]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hQ)

theorem integrableOn_angularPair_nonneg (s : ℝ) (hs : 0 ≤ s) (P Q : ℂ[X]) :
    IntegrableOn (fun θ : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I)) *
      star (Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) *
      ((ISDE.huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ))
      (Ioo (-Real.pi) Real.pi) := by
  have hz : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
  have hw : Continuous (fun θ : ℝ => ISDE.huaPickrellAngularPolynomialWeight s θ) := by
    unfold ISDE.huaPickrellAngularPolynomialWeight
    exact (continuous_const.add hz).norm.rpow_const (fun _ => Or.inr (by positivity))
  have hc : Continuous (fun θ : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I)) *
      star (Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) *
      ((ISDE.huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ)) :=
    ((P.continuous.comp hz).mul (Q.continuous.comp hz).star).mul
      (Complex.continuous_ofReal.comp (hw.div_const _))
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- The actual degree-indexed circle system is orthogonal to every
polynomial of lower degree, with integrability supplied on the nonnegative range. -/
theorem integral_huaPickrellAngularPolynomial_lower_eq_zero (s : ℝ) (hs : 0 ≤ s)
    (P : ℕ → ℂ[X]) (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P)
    (n : ℕ) (Q : ℂ[X]) (hQ : Q.natDegree < n) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      (P n).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
      star (Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) *
      ((ISDE.huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ)) = 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_angularPolynomial_expansion P hP.1 n Q hQ
  have he (θ : ℝ) :
      (P n).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
      star (Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) *
      ((ISDE.huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ) =
      ∑ k : Fin n, star (c k) *
        ((P n).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
          star ((P k.val).eval (Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ISDE.huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ)) := by
    rw [← hc]
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, star_sum, star_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ =>
    (integrableOn_angularPair_nonneg s hs (P n) (P k.val)).const_mul _)]
  apply Finset.sum_eq_zero
  intro k _
  rw [integral_const_mul, hP.2 n k.val, ite_eq_right (by omega), mul_zero]

/-- Reversed `P_n` is orthogonal to `z P_j` for `j < n`, the missing
basis orthogonality in the finite circle Christoffel–Darboux argument. -/
theorem integral_opucReverse_mul_shift_lower_eq_zero (s : ℝ) (hs : 0 ≤ s)
    (P : ℕ → ℂ[X]) (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P)
    (n j : ℕ) (hj : j < n) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      (opucReverse (P n)).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
      star (Complex.exp ((θ : ℂ) * Complex.I) * (P j).eval (Complex.exp ((θ : ℂ) * Complex.I))) *
      ((ISDE.huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ)) = 0 := by
  let Q := paddedOPUCReverse (n - 1) (P j)
  have hjdeg : (P j).natDegree ≤ n - 1 := by
    rw [natDegree_eq_of_degree_eq_some (hP.1 j)]
    omega
  have hQ : Q.natDegree < n := (paddedOPUCReverse_natDegree_le (n - 1) (P j) hjdeg).trans_lt (by omega)
  have he (θ : ℝ) :
      (opucReverse (P n)).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
      star (Complex.exp ((θ : ℂ) * Complex.I) * (P j).eval (Complex.exp ((θ : ℂ) * Complex.I))) *
      ((ISDE.huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ) =
      star ((P n).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
        star (Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) *
        ((ISDE.huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ)) := by
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hz₀ : z ≠ 0 := Complex.exp_ne_zero _
    change (opucReverse (P n)).eval z * star (z * (P j).eval z) * _ =
      star ((P n).eval z * star (Q.eval z) * _)
    rw [opucReverse_eval_unitCircle (P n) hz,
      paddedOPUCReverse_eval (n - 1) (P j) hjdeg hz]
    rw [natDegree_eq_of_degree_eq_some (hP.1 n)]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.inv_eq_conj hz, show n = (n - 1) + 1 by omega, pow_succ]
    field_simp; simp; ring
  simp_rw [he]
  simp only [Complex.star_def]
  rw [integral_conj]
  simpa only [Complex.star_def, map_zero] using congrArg (starRingEnd ℂ)
    (integral_huaPickrellAngularPolynomial_lower_eq_zero s hs P hP n Q hQ)

end
end JointMoments
