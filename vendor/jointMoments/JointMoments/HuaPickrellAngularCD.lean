import JointMoments.HuaPickrellProjection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The actual two-point angular/Cayley kernel bridge used before the
Christoffel–Darboux tail estimate in Qiu, Proposition 3.7.
The finite-span construction is adapted from the checked one-point proof in
`ISDE/Intertwiners/HuaPickrellCayleySmallSquare.lean` at the pinned revision.
Here the unitary change of basis is used at two distinct points. -/

open Filter MeasureTheory Set Polynomial Matrix
open scoped BigOperators

namespace JointMoments
open CauchyMoments
noncomputable section

private def angularCayleyPullback (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (P.coeff j) * (C Complex.I - X) ^ j * (C Complex.I + X) ^ (m - j)

private theorem natDegree_angularCayleyPullback_le (m : ℕ) (P : ℂ[X]) :
    (angularCayleyPullback m P).natDegree ≤ m := by
  unfold angularCayleyPullback
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h₁ : (C Complex.I - X).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (show (C Complex.I).natDegree ≤ 1 by rw [natDegree_C]; decide)
      natDegree_X_le
  have h₂ : (C Complex.I + X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (show (C Complex.I).natDegree ≤ 1 by rw [natDegree_C]; decide)
      natDegree_X_le
  calc
    _ ≤ (C (P.coeff j) * (C Complex.I - X) ^ j).natDegree +
        ((C Complex.I + X) ^ (m - j)).natDegree := natDegree_mul_le
    _ ≤ (((C Complex.I - X) ^ j).natDegree) +
        ((C Complex.I + X) ^ (m - j)).natDegree :=
      Nat.add_le_add (natDegree_C_mul_le (P.coeff j) ((C Complex.I - X) ^ j)) le_rfl
    _ ≤ j * 1 + (m - j) * 1 :=
      add_le_add (natDegree_pow_le_of_le _ h₁) (natDegree_pow_le_of_le _ h₂)
    _ = m := by omega

private theorem eval_angularCayleyPullback (m : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ m) (x : ℝ) :
    (angularCayleyPullback m P).eval (x : ℂ) =
      (Complex.I + (x : ℂ)) ^ m * P.eval (scalarCayley x) := by
  rw [P.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hP), Finset.mul_sum]
  unfold angularCayleyPullback
  simp only [eval_finsetSum, eval_mul, eval_C, eval_sub, eval_X, eval_add, eval_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold scalarCayley
  have hPow : (Complex.I + (x : ℂ)) ^ m =
      (Complex.I + (x : ℂ)) ^ (m - j) * (Complex.I + (x : ℂ)) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  rw [div_pow, hPow]
  field_simp [scalarCayley_denominator_ne_zero x]

private def rawCayleyPolynomial (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) (j : Fin N) : ℂ[X] :=
  (generalizedCauchyFinitePolynomial s N hs j).map Complex.ofRealHom

private theorem degree_rawCayleyPolynomial (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) (j : Fin N) :
    (rawCayleyPolynomial s N hs j).degree = (j.val : WithBot ℕ) := by
  unfold rawCayleyPolynomial
  rw [degree_map_eq_of_injective Complex.ofReal_injective, degree_eq_natDegree
    (monic_generalizedCauchyFinitePolynomial s N hs j).ne_zero,
    natDegree_generalizedCauchyFinitePolynomial]

private theorem exists_rawCayleyPolynomial_expansion (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    (P : ℂ[X]) (hP : P.natDegree < N) :
    ∃ c : Fin N → ℂ, ∑ i : Fin N, c i • rawCayleyPolynomial s N hs i = P := by
  let S : Polynomial.Sequence ℂ := ⟨fun j => if hj : j < N then
    rawCayleyPolynomial s N hs ⟨j, hj⟩ else X ^ j, by
      intro i
      by_cases hi : i < N
      · rw [dite_eq_left hi]
        exact degree_rawCayleyPolynomial s N hs ⟨i, hi⟩
      · rw [dite_eq_right hi, degree_X_pow]⟩
  have hSpan := S.span_degreeLT (m := N) (fun j _ =>
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero j)))
  have hRange : Set.range (rawCayleyPolynomial s N hs) = S '' Set.Iio N := by
    ext q
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j.val, j.isLt, ?_⟩
      change (if hj : j.val < N then rawCayleyPolynomial s N hs ⟨j.val, hj⟩ else X ^ j.val) = _
      rw [dite_eq_left j.isLt]
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < N := hj
      refine ⟨⟨j, hj'⟩, ?_⟩
      change _ = (if h : j < N then rawCayleyPolynomial s N hs ⟨j, h⟩ else X ^ j)
      rw [dite_eq_left hj']
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  rw [hRange, hSpan, mem_degreeLT]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hP)

private theorem kernel_eq_of_orthonormal_expansion {N : ℕ}
    (F G : Fin N → ℝ → ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (hFInt : ∀ i j, Integrable (fun x => F i x * star (F j x)))
    (hF : ∀ i j, (∫ x, F i x * star (F j x)) = if i = j then 1 else 0)
    (hG : ∀ i j, (∫ x, G i x * star (G j x)) = if i = j then 1 else 0)
    (hRepr : ∀ i x, G i x = ∑ j : Fin N, A i j * F j x) (x y : ℝ) :
    (∑ i : Fin N, G i x * star (G i y)) = ∑ i : Fin N, F i x * star (F i y) := by
  classical
  have hGram : A * Aᴴ = 1 := by
    ext i j
    let g (a b : Fin N) (z : ℝ) := (A i a * star (A j b)) * (F a z * star (F b z))
    have hg (a b : Fin N) : Integrable (g a b) := (hFInt a b).const_mul _
    have he (z : ℝ) : G i z * star (G j z) = ∑ a : Fin N, ∑ b : Fin N, g a b z := by
      rw [hRepr i z, hRepr j z, star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [g, star_mul]
      ring
    calc
      (A * Aᴴ) i j = ∑ a : Fin N, A i a * star (A j a) := by
        simp only [Matrix.mul_apply, conjTranspose_apply]
      _ = ∫ z, G i z * star (G j z) := by
        simp_rw [he]
        rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hg a b)]
        apply Finset.sum_congr rfl
        intro a _
        rw [integral_finsetSum _ (fun b _ => hg a b)]
        simp only [g, integral_const_mul, hF, mul_ite, mul_one, mul_zero]
        simp
      _ = (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
        rw [hG i j, Matrix.one_apply]
  have hInv : Aᴴ * A = 1 := mul_eq_one_comm.mp hGram
  let U (z : ℝ) : Matrix (Fin N) (Fin 1) ℂ := Matrix.of (fun i _ => F i z)
  let V (z : ℝ) : Matrix (Fin N) (Fin 1) ℂ := Matrix.of (fun i _ => G i z)
  have hV (z : ℝ) : V z = A * U z := by
    ext i j
    exact hRepr i z
  have hProd : (V y)ᴴ * V x = (U y)ᴴ * U x := by
    rw [hV, hV, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ A (U x), hInv, Matrix.one_mul]
  have hSum := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hProd
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U, V, mul_comm] using hSum

/-- The two-point angular polynomial kernel after its exact Cayley pullback. -/
def huaPickrellAngularCayleyKernel (s : ℝ) (n : ℕ) (P : ℕ → ℂ[X]) (x y : ℝ) : ℂ :=
  ∑ j : Fin (n + 1), ISDE.angularCayleyFeature s n (P j.val) x *
    star (ISDE.angularCayleyFeature s n (P j.val) y)

/-- The angular and pseudo-Jacobi orthonormal bases give the same actual
two-point projection kernel, retaining the complex phase off the diagonal. -/
theorem huaPickrellAngularCayleyKernel_eq_finiteKernel (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (P : ℕ → ℂ[X])
    (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P) (n : ℕ) (x y : ℝ) :
    huaPickrellAngularCayleyKernel s n P x y =
      (ISDE.huaPickrellFiniteKernel s (n + 1) hs x y : ℂ) := by
  classical
  have hDeg (i : Fin (n + 1)) : (P i.val).natDegree ≤ n := by
    rw [natDegree_eq_of_degree_eq_some (hP.1 i.val)]
    exact Nat.lt_succ_iff.mp i.isLt
  let F (j : Fin (n + 1)) (z : ℝ) := (ISDE.huaPickrellFiniteFeature s (n + 1) hs j z : ℂ)
  let G (j : Fin (n + 1)) (z : ℝ) := ISDE.angularCayleyFeature s n (P j.val) z
  choose c hc using fun i : Fin (n + 1) =>
    exists_rawCayleyPolynomial_expansion s (n + 1) hs (angularCayleyPullback n (P i.val))
      ((natDegree_angularCayleyPullback_le n (P i.val)).trans_lt (Nat.lt_succ_self n))
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun i j =>
    ((2 : ℝ) ^ s / Real.sqrt Real.pi : ℝ) * c i j *
      (Real.sqrt (generalizedCauchyFiniteNorm s (n + 1) hs j) : ℂ))
  have hRepr (i : Fin (n + 1)) (z : ℝ) : G i z = ∑ j : Fin (n + 1), A i j * F j z := by
    have hEval := congrArg (fun p : ℂ[X] => p.eval (z : ℂ)) (hc i)
    simp only [eval_finsetSum, eval_smul, smul_eq_mul,
      eval_angularCayleyPullback n (P i.val) (hDeg i)] at hEval
    unfold G ISDE.angularCayleyFeature
    rw [mul_assoc, ← hEval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hAj : A i j = ((2 : ℝ) ^ s / Real.sqrt Real.pi : ℝ) * c i j *
        (Real.sqrt (generalizedCauchyFiniteNorm s (n + 1) hs j) : ℂ) := rfl
    have hPol : (rawCayleyPolynomial s (n + 1) hs j).eval (z : ℂ) =
        Complex.ofReal ((generalizedCauchyFinitePolynomial s (n + 1) hs j).eval z) :=
      Polynomial.eval_map_apply Complex.ofRealHom z
    rw [hAj, hPol]
    simp only [F, ISDE.huaPickrellFiniteFeature, ISDE.angularCayleyFeatureScale,
      Complex.ofReal_mul, Complex.ofReal_inv]
    have hn : (Real.sqrt (generalizedCauchyFiniteNorm s (n + 1) hs j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (generalizedCauchyFiniteNorm_pos s (n + 1) hs j))
    field_simp
  have hFP (i j : Fin (n + 1)) (z : ℝ) : F i z * star (F j z) =
      ((ISDE.huaPickrellFiniteFeature s (n + 1) hs i z *
        ISDE.huaPickrellFiniteFeature s (n + 1) hs j z : ℝ) : ℂ) := by
    simp only [F, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  have hFInt (i j : Fin (n + 1)) : Integrable (fun z => F i z * star (F j z)) := by
    simp_rw [hFP]
    exact (ISDE.integrable_huaPickrellFiniteFeature_mul s (n + 1) hs i j).ofReal
  have hF (i j : Fin (n + 1)) : (∫ z, F i z * star (F j z)) = if i = j then 1 else 0 := by
    simp_rw [hFP]
    rw [integral_complex_ofReal, ISDE.integral_huaPickrellFiniteFeature_mul]
    split_ifs <;> norm_num
  have hG (i j : Fin (n + 1)) : (∫ z, G i z * star (G j z)) = if i = j then 1 else 0 := by
    have h := hP.2 i.val j.val
    rw [ISDE.cayleyAngularPair_integral] at h
    simpa only [Fin.val_inj] using h
  rw [huaPickrellAngularCayleyKernel]
  rw [kernel_eq_of_orthonormal_expansion F G A hFInt hF hG hRepr x y]
  simp only [ISDE.huaPickrellFiniteKernel, Complex.ofReal_sum, F, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_mul]


/-- The two-point angular sum retains one common Cayley phase factor.
This factorization is valid on the full real line. -/
theorem huaPickrellAngularCayleyKernel_factor (s : ℝ) (n : ℕ) (P : ℕ → ℂ[X]) (x y : ℝ) :
    huaPickrellAngularCayleyKernel s n P x y =
      ((ISDE.angularCayleyFeatureScale s n x : ℂ) * (Complex.I + (x : ℂ)) ^ n) *
      star ((ISDE.angularCayleyFeatureScale s n y : ℂ) * (Complex.I + (y : ℂ)) ^ n) *
      ∑ j : Fin (n + 1), (P j.val).eval (scalarCayley x) * star ((P j.val).eval (scalarCayley y)) := by
  unfold huaPickrellAngularCayleyKernel ISDE.angularCayleyFeature
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [star_mul]
  ring

/-- The actual angular kernel satisfies the exact full-range modified
Christoffel–Darboux quotient after its Cayley pullback. -/
theorem huaPickrellAngularCayleyKernel_eq_cd_full (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (P : ℕ → ℂ[X])
    (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P) (n : ℕ)
    (x y : ℝ) (hxy : x ≠ y) :
    let A := s + ((n + 1 : ℕ) : ℝ)
    let U := ISDE.pseudoJacobiTop A n (by dsimp [A]; push_cast; linarith)
    let V := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    huaPickrellAngularCayleyKernel s n P x y =
      (((Real.sqrt (cauchyWeight A x) * Real.sqrt (cauchyWeight A y)) *
        (pseudoJacobiNorm A n (by dsimp [A]; push_cast; linarith))⁻¹ *
        ((U.eval x * V.eval y - V.eval x * U.eval y) / (x - y)) : ℝ) : ℂ) := by
  rw [huaPickrellAngularCayleyKernel_eq_finiteKernel s hs P hP n x y,
    ISDE.huaPickrellFiniteKernel_succ_eq_cd_full s n hs x y hxy]

/-- The two-point angular/Cayley kernel has an absolutely integrable
composition, as an actual finite projection kernel. -/
theorem integrable_huaPickrellAngularCayleyKernel_comp (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (P : ℕ → ℂ[X])
    (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P) (n : ℕ) (x y : ℝ) :
    Integrable (fun z => huaPickrellAngularCayleyKernel s n P x z *
      huaPickrellAngularCayleyKernel s n P z y) := by
  simp_rw [huaPickrellAngularCayleyKernel_eq_finiteKernel s hs P hP n,
    ← Complex.ofReal_mul]
  exact (ISDE.integrable_huaPickrellFiniteKernel_comp s (n + 1) hs x y).ofReal

/-- The actual angular kernel reproduces itself after Cayley pullback. -/
theorem integral_huaPickrellAngularCayleyKernel_comp (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (P : ℕ → ℂ[X])
    (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P) (n : ℕ) (x y : ℝ) :
    (∫ z, huaPickrellAngularCayleyKernel s n P x z *
      huaPickrellAngularCayleyKernel s n P z y) = huaPickrellAngularCayleyKernel s n P x y := by
  simp_rw [huaPickrellAngularCayleyKernel_eq_finiteKernel s hs P hP n,
    ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, ISDE.integral_huaPickrellFiniteKernel_comp]

end
end JointMoments
