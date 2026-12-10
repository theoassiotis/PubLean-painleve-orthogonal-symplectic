import JointMoments.Finite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Vandermonde

/-! The finite polynomial expansion used for the rationality assertion in
Proposition 1.4. Coefficients are rational and every coordinate exponent
is bounded by `2 * (N + h - 1)`. -/

open scoped BigOperators
open MvPolynomial

namespace JointMoments
noncomputable section

/-- The determinant expansion of the Vandermonde, over the rationals. -/
def vandermondePolynomial (N : ℕ) : MvPolynomial (Fin N) ℚ :=
  ∑ σ : Equiv.Perm (Fin N),
    C ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : Fin N, X (σ i) ^ i.val

/-- The trace power times the squared Vandermonde as one finite polynomial. -/
def traceVandermondePolynomial (N h : ℕ) : MvPolynomial (Fin N) ℚ :=
  (∑ i : Fin N, X i) ^ (2 * h) * vandermondePolynomial N ^ 2

theorem eval_vandermondePolynomial (N : ℕ) (x : Row N) :
    eval₂Hom (Rat.castHom ℝ) x (vandermondePolynomial N) =
      CauchyMoments.eigenvalueVandermonde x := by
  classical
  calc
    _ = (Matrix.vandermonde x).det := by
      rw [Matrix.det_apply']
      simp only [vandermondePolynomial, map_sum, map_mul, map_prod, map_pow,
        eval₂Hom_C, eval₂Hom_X', map_intCast, Matrix.vandermonde_apply]
    _ = _ := by rw [Matrix.det_vandermonde]; rfl

theorem eval_traceVandermondePolynomial (N h : ℕ) (x : Row N) :
    eval₂Hom (Rat.castHom ℝ) x (traceVandermondePolynomial N h) =
      traceSum x ^ (2 * h) * CauchyMoments.eigenvalueVandermonde x ^ 2 := by
  classical
  simp only [traceVandermondePolynomial, map_mul, map_pow, map_sum, eval₂Hom_X',
    eval_vandermondePolynomial, traceSum]

theorem degreeOf_vandermondePolynomial (N : ℕ) (k : Fin N) :
    (vandermondePolynomial N).degreeOf k ≤ N - 1 := by
  classical
  unfold vandermondePolynomial
  apply (degreeOf_sum_le k Finset.univ _).trans
  apply Finset.sup_le
  intro σ _
  apply (degreeOf_C_mul_le _ k _).trans
  have he : (∏ i : Fin N, (X (σ i) : MvPolynomial (Fin N) ℚ) ^ i.val) =
      ∏ i : Fin N, X i ^ (σ.symm i).val := by
    simpa only [Equiv.symm_apply_apply] using
      Equiv.prod_comp σ (fun i => (X i : MvPolynomial (Fin N) ℚ) ^ (σ.symm i).val)
  rw [he]
  apply (degreeOf_prod_le k Finset.univ _).trans
  have hsum : (∑ i : Fin N, (X i ^ (σ.symm i).val : MvPolynomial (Fin N) ℚ).degreeOf k) =
      (σ.symm k).val := by
    rw [Finset.sum_eq_single k]
    · exact degreeOf_X_self_pow k _
    · intro i _ hik
      exact degreeOf_X_pow_of_ne _ (Ne.symm hik)
    · simp
  rw [hsum]
  omega

theorem degreeOf_traceVandermondePolynomial (N h : ℕ) (hN : 0 < N) (k : Fin N) :
    (traceVandermondePolynomial N h).degreeOf k ≤ 2 * (N + h - 1) := by
  classical
  have htrace : (∑ i : Fin N, (X i : MvPolynomial (Fin N) ℚ)).degreeOf k ≤ 1 := by
    apply (degreeOf_sum_le k Finset.univ _).trans
    apply Finset.sup_le
    intro i _
    rw [degreeOf_X]
    split_ifs <;> omega
  unfold traceVandermondePolynomial
  calc
    _ ≤ ((∑ i : Fin N, (X i : MvPolynomial (Fin N) ℚ)) ^ (2 * h)).degreeOf k +
        (vandermondePolynomial N ^ 2).degreeOf k := degreeOf_mul_le _ _ _
    _ ≤ (2 * h) * 1 + 2 * (N - 1) := add_le_add
      ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ htrace))
      ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (degreeOf_vandermondePolynomial N k)))
    _ = _ := by omega

/-- A finite rational-coefficient monomial expansion of the actual trace
power and Vandermonde factor, with a bound on each individual exponent. -/
theorem trace_vandermonde_finite_expansion (N h : ℕ) (hN : 0 < N) :
    ∃ (S : Finset (Fin N →₀ ℕ)) (c : (Fin N →₀ ℕ) → ℚ),
      (∀ d ∈ S, ∀ i : Fin N, d i ≤ 2 * (N + h - 1)) ∧
      ∀ x : Row N, traceSum x ^ (2 * h) * CauchyMoments.eigenvalueVandermonde x ^ 2 =
        ∑ d ∈ S, (c d : ℝ) * ∏ i : Fin N, x i ^ d i := by
  classical
  let P := traceVandermondePolynomial N h
  refine ⟨P.support, P.coeff, ?_, ?_⟩
  · intro d hd i
    exact (le_degreeOf_of_mem_support i hd).trans (degreeOf_traceVandermondePolynomial N h hN i)
  · intro x
    rw [← eval_traceVandermondePolynomial N h x]
    exact eval₂_eq' (Rat.castHom ℝ) x P

/-- Multiplying the finite monomial expansion by the actual product weight
separates all coordinate factors, as required by the source rationality proof. -/
theorem trace_huaPickrellWeight_finite_expansion (N h : ℕ) (hN : 0 < N) :
    ∃ (S : Finset (Fin N →₀ ℕ)) (c : (Fin N →₀ ℕ) → ℚ),
      (∀ d ∈ S, ∀ i : Fin N, d i ≤ 2 * (N + h - 1)) ∧
      ∀ (s : ℝ) (x : Row N), traceSum x ^ (2 * h) * huaPickrellWeight s x =
        ∑ d ∈ S, (c d : ℝ) *
          ∏ i : Fin N, (x i ^ d i * (1 + (x i) ^ 2) ^ (-(N : ℝ) - s)) := by
  classical
  obtain ⟨S, c, hdegree, hexpand⟩ := trace_vandermonde_finite_expansion N h hN
  refine ⟨S, c, hdegree, fun s x => ?_⟩
  rw [huaPickrellWeight, ← mul_assoc, hexpand x, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc, Finset.prod_mul_distrib]

end
end JointMoments
