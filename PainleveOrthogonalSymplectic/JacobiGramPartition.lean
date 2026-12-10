import PainleveOrthogonalSymplectic.JacobiPairingTime
import ExchangeableArrays.ShiftedHankel
import Mathlib.LinearAlgebra.Matrix.Block
import Batteries.Tactic.OpenPrivate

/-! The finite Jacobi partition determinant in its orthogonal-polynomial basis. -/

open Filter MeasureTheory Polynomial Set SymplecticOrthogonal
open scoped Topology Matrix

open private cast_rev from PainleveOrthogonalSymplectic.TricomiHankel
open private jacobiPolynomialCore from PainleveOrthogonalSymplectic.JacobiOrthogonalRH

namespace PainleveOrthogonalSymplectic
noncomputable section

/-- The Gram matrix of the monomials in increasing degree order. -/
def inverseJacobiMonomialGram (N : ℕ) (a b t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => inverseJacobiPairing a b t (X ^ i.val) (X ^ j.val)

/-- The shifted Hankel determinant at zero shift is the monomial Gram determinant.
Its descending convention reverses both indices, so the permutation signs cancel. -/
theorem det_inverseJacobiMonomialGram_eq_hankel (N : ℕ) (a b t : ℝ) :
    (inverseJacobiMonomialGram N a b t).det = jacobiShiftedHankel N a b t (fun _ => 0) := by
  let H : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => jacobiHankelEntry N a b (i.val + j.val) t
  have he : H.submatrix Fin.revPerm Fin.revPerm = inverseJacobiMonomialGram N a b t := by
    ext i j
    change jacobiHankelEntry N a b (i.rev.val + j.rev.val) t =
      inverseJacobiPairing a b t (X ^ i.val) (X ^ j.val)
    unfold jacobiHankelEntry inverseJacobiPairing
    push_cast
    rw [cast_rev i, cast_rev j,
      show a + 2 * (N : ℝ) - 2 - ((N : ℝ) - 1 - i.val + ((N : ℝ) - 1 - j.val)) =
          a + (i.val : ℝ) + (j.val : ℝ) by ring]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
    simp only [Polynomial.eval_pow, Polynomial.eval_X, inverseJacobiWeight, jacobiWeight]
    change v ^ (a + (i.val : ℝ) + (j.val : ℝ)) * (1 - v) ^ b * Real.exp (-t / v) = _
    rw [Real.rpow_add hv.1, Real.rpow_add hv.1, Real.rpow_natCast, Real.rpow_natCast]
    simp only [Real.rpow_eq_pow]
    ring
  rw [← he, Matrix.det_submatrix_equiv_self]
  simp [jacobiShiftedHankel, H]

theorem det_inverseJacobiMonomialGram_pos (N : ℕ) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    0 < (inverseJacobiMonomialGram N a b t).det := by
  by_cases hN : N = 0
  · subst N
    simp
  have h₀ : 0 < jacobiShiftedHankel N a b 0 (fun _ => 0) := by
    rw [jacobiShiftedHankel_zero_eq_jacobiNormalization N ha hb]
    exact jacobiNormalization_pos N ha hb
  have h := (eq_div_iff h₀.ne').mp
    (jacobiUnscaledPartition_eq_hankelRatio N (Nat.pos_of_ne_zero hN) ha hb ht.le)
  rw [det_inverseJacobiMonomialGram_eq_hankel, ← h]
  exact mul_pos (analyticAt_jacobiUnscaledPartition N ha hb ht).2 h₀

private theorem polynomial_eq_sum_fin_coeff {N : ℕ} (P : ℝ[X]) (hP : P.natDegree < N) :
    P = ∑ i : Fin N, P.coeff i.val • (X ^ i.val : ℝ[X]) := by
  simp only [Polynomial.smul_eq_C_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i)]
  exact P.as_sum_range_C_mul_X_pow' hP

private theorem gram_eq_basis_mul {N : ℕ} {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : 0 ≤ s) (P : Fin N → ℝ[X])
    (hP : ∀ i, (P i).natDegree < N) :
    let T : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (P i).coeff j.val
    (Matrix.of fun i j => inverseJacobiPairing a b s (P i) (P j)) =
      T * inverseJacobiMonomialGram N a b s * Tᵀ := by
  let : InnerProductSpace.Core ℝ ℝ[X] := jacobiPolynomialCore ha hb hs
  let : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  dsimp only
  ext i j
  change inner ℝ (P i) (P j) = _
  calc
    _ = inner ℝ (∑ k : Fin N, (P i).coeff k.val • (X ^ k.val : ℝ[X]))
        (∑ l : Fin N, (P j).coeff l.val • (X ^ l.val : ℝ[X])) :=
      congrArg₂ (inner ℝ) (polynomial_eq_sum_fin_coeff (P i) (hP i))
        (polynomial_eq_sum_fin_coeff (P j) (hP j))
    _ = _ := by
      simp only [inner_sum, inner_smul_right, sum_inner, inner_smul_left, RCLike.conj_to_real,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, inverseJacobiMonomialGram]
      apply Finset.sum_congr rfl
      intro l _
      change (P j).coeff l.val * (∑ k : Fin N,
        (P i).coeff k.val * inverseJacobiPairing a b s (X ^ k.val) (X ^ l.val)) = _
      exact mul_comm _ _

/-- A monic system with one polynomial in each degree gives the same
partition determinant, even when the integration time varies. -/
theorem det_inverseJacobiGram_eq_hankel {N : ℕ} {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : 0 ≤ s) (P : Fin N → ℝ[X])
    (hP : ∀ i, (P i).Monic ∧ (P i).natDegree = i.val) :
    (Matrix.of fun i j => inverseJacobiPairing a b s (P i) (P j)).det =
      jacobiShiftedHankel N a b s (fun _ => 0) := by
  let T : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (P i).coeff j.val
  have htri : T.IsLowerTriangular := by
    intro i j hij
    change (P i).coeff j.val = 0
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hP i).2 ▸ hij)
  have hdet : T.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    exact Finset.prod_eq_one (fun i _ => by
      change (P i).coeff i.val = 1
      rw [← (hP i).2]
      exact (hP i).1)
  have hG : (Matrix.of fun i j => inverseJacobiPairing a b s (P i) (P j)) =
      T * inverseJacobiMonomialGram N a b s * Tᵀ :=
    gram_eq_basis_mul ha hb hs P (fun i => (hP i).2 ▸ i.isLt)
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, one_mul, mul_one,
    det_inverseJacobiMonomialGram_eq_hankel]

private theorem hasDerivAt_det_real_of_entry_jets {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun u => A u i j) (B i j) t) :
    HasDerivAt (fun u => (A u).det) ((A t).adjugate * B).trace t := by
  let fc := Complex.ofRealHom
  let A' := fun u => fc.mapMatrix (A u)
  let B' := fc.mapMatrix B
  have hA' (i j) : HasDerivAt (fun u => A' u i j) (B' i j) t := by
    change HasDerivAt (fun u => (A u i j : ℂ)) (B i j : ℂ) t
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hA i j)
  have h := ExchangeableArrays.hasDerivAt_matrix_det_of_entry_jets A' B' t hA'
  have hf (u : ℝ) : (A' u).det = ((A u).det : ℂ) := (fc.map_det (A u)).symm
  have hg : ((A' t).adjugate * B').trace = (((A t).adjugate * B).trace : ℂ) := by
    change ((fc.mapMatrix (A t)).adjugate * fc.mapMatrix B).trace = _
    rw [← fc.map_adjugate (A t)]
    change (fc.mapMatrix (A t).adjugate * fc.mapMatrix B).trace = _
    rw [← map_mul]
    exact (AddMonoidHom.map_trace fc ((A t).adjugate * B)).symm
  rw [hg] at h
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa only [Function.comp_def, Complex.reCLM_apply, hf, Complex.ofReal_re] using hr

private theorem trace_adjugate_diagonal_div_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (B : Matrix ι ι ℝ) (hd : ∀ i, d i ≠ 0) :
    ((Matrix.diagonal d).adjugate * B).trace / (Matrix.diagonal d).det =
      ∑ i, B i i / d i := by
  simp only [Matrix.adjugate_diagonal, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Matrix.det_diagonal, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr (fun j _ => hd j))

/-- At positive time, the logarithmic derivative of the actual Jacobi
Hankel determinant is the negative reciprocal pairing trace in its monic
orthogonal basis at the evaluation time. -/
theorem hasDerivAt_log_jacobiHankel_orthogonalBasis (N : ℕ) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (fun u => Real.log (jacobiShiftedHankel N a b u (fun _ => 0)))
      (-(∑ j : Fin N, (∫ v in Ioo (0 : ℝ) 1,
        (jacobiOrthogonalPolynomial ha hb ht.le j.val).eval v *
          (jacobiOrthogonalPolynomial ha hb ht.le j.val).eval v * inverseJacobiWeight a b t v / v) /
        jacobiOrthogonalNorm ha hb ht.le j.val)) t := by
  let P (j : Fin N) := jacobiOrthogonalPolynomial ha hb ht.le j.val
  let G (u : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => inverseJacobiPairing a b u (P i) (P j)
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    -(∫ v in Ioo (0 : ℝ) 1, (P i).eval v * (P j).eval v * inverseJacobiWeight a b t v / v)
  let D (j : Fin N) := jacobiOrthogonalNorm ha hb ht.le j.val
  have hD (j : Fin N) : 0 < D j := jacobiOrthogonalNorm_pos ha hb ht.le j.val
  have hG : G t = Matrix.diagonal D := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      rfl
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact jacobiOrthogonalPolynomial_orthogonal ha hb ht.le (Fin.val_injective.ne hij)
  have hpos : 0 < (G t).det := by
    rw [hG, Matrix.det_diagonal]
    exact Finset.prod_pos (fun i _ => hD i)
  have hEq : (fun u => Real.log (jacobiShiftedHankel N a b u (fun _ => 0))) =ᶠ[𝓝 t]
      fun u => Real.log (G u).det := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact congrArg Real.log (det_inverseJacobiGram_eq_hankel ha hb hu.le P
      (fun i => jacobiOrthogonalPolynomial_monic_natDegree ha hb ht.le i.val)).symm
  have hG' : HasDerivAt (fun u => (G u).det) ((G t).adjugate * B).trace t :=
    hasDerivAt_det_real_of_entry_jets (fun i j => hasDerivAt_inverseJacobiPairing ha hb ht (P i) (P j))
  have hL := (hG'.log hpos.ne').congr_of_eventuallyEq hEq
  have hnum : ((G t).adjugate * B).trace / (G t).det = ∑ j : Fin N, B j j / D j := by
    rw [hG, trace_adjugate_diagonal_div_det _ _ (fun j => (hD j).ne')]
  rw [hnum] at hL
  simpa only [B, Matrix.of_apply, neg_div, Finset.sum_neg_distrib] using hL

/-- The finite sigma equals minus time times the reciprocal pairing trace. -/
theorem jacobiSigma_eq_neg_mul_sum_inverse_pairing (N : ℕ) (hN : 0 < N) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    jacobiSigma N a b t = -t * ∑ j : Fin N, (∫ v in Ioo (0 : ℝ) 1,
      (jacobiOrthogonalPolynomial ha hb ht.le j.val).eval v *
        (jacobiOrthogonalPolynomial ha hb ht.le j.val).eval v * inverseJacobiWeight a b t v / v) /
      jacobiOrthogonalNorm ha hb ht.le j.val := by
  unfold jacobiSigma
  change t * deriv (fun u => Real.log (jacobiUnscaledPartition N a b u)) t = _
  rw [(hasDerivAt_log_jacobiUnscaledPartition N ha hb ht).deriv]
  rw [← (hasDerivAt_log_jacobiHankel N hN ha hb ht).deriv,
    (hasDerivAt_log_jacobiHankel_orthogonalBasis N ha hb ht).deriv, mul_neg, neg_mul]

end
end PainleveOrthogonalSymplectic
