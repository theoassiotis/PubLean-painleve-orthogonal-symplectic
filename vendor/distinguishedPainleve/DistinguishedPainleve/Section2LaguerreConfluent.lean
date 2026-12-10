import DistinguishedPainleve.Section2LaguerreLadder
import InverseWishart.LaguerreMoments
import InverseWishart.PositiveProduct
import Mathlib.Algebra.Polynomial.Taylor

/-! The confluent Laguerre determinant in the finite-rank input (61).
The determinant is evaluated in two monic polynomial bases, using moments
against the undeformed Laguerre weight and Taylor coefficients at the
confluent point as the row functionals. -/

open MeasureTheory Polynomial Set
open scoped BigOperators Matrix

namespace DistinguishedPainleve

noncomputable section

private theorem det_linearRows_monic {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n)
    (L : ι → ℝ[X] →ₗ[ℝ] ℝ) (B : Fin n → ℝ[X])
    (hB : ∀ j, (B j).natDegree = j.val ∧ (B j).Monic) :
    (Matrix.of (fun i j : ι => L i (B (e j)))).det =
      (Matrix.of (fun i j : Fin n => L (e.symm i) (X ^ j.val))).det := by
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => L (e.symm i) (X ^ j.val))
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => (B j).coeff i.val)
  have hC : C.det = 1 := Matrix.det_matrixOfPolynomials B (fun j => (hB j).1)
    (fun j => (hB j).2)
  have hMC : (Matrix.of (fun i j : ι => L i (B (e j)))).submatrix e.symm e.symm = M * C := by
    ext i j
    have h := (B j).as_sum_range_C_mul_X_pow' ((hB j).1 ▸ j.isLt)
    rw [← Fin.sum_univ_eq_sum_range] at h
    simp only [← Polynomial.smul_eq_C_mul] at h
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.mul_apply,
      M, C]
    conv_lhs => rw [h, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hMC, Matrix.det_mul, hC, mul_one]

private def laguerreMomentRow (s : ℕ) (h : -(1 : ℝ) < s) (i : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := deformedLaguerrePairing s 0 1 (X ^ i) P
  map_add' P Q := by
    simp only [deformedLaguerrePairing, Polynomial.eval_add, mul_add, add_mul]
    exact integral_add (integrableOn_deformedLaguerrePairing h one_pos (X ^ i) P)
      (integrableOn_deformedLaguerrePairing h one_pos (X ^ i) Q)
  map_smul' c P := by
    simp only [deformedLaguerrePairing, Polynomial.eval_smul, smul_eq_mul,
      RingHom.id_apply, mul_left_comm ((X ^ i : ℝ[X]).eval _) c,
      mul_assoc, integral_const_mul]

private theorem laguerreMomentRow_monic (s : ℕ) (hs : -(1 : ℝ) < s) {i j : ℕ} (hij : i ≤ j) :
    laguerreMomentRow s hs i (InverseWishart.monicLaguerrePolynomial s j) =
      if i = j then InverseWishart.Draft.laguerreNormSq s j else 0 := by
  let f (x : ℝ) := InverseWishart.Draft.monicLaguerre s j x * x ^ i * InverseWishart.laguerreWeight s x
  change deformedLaguerrePairing s 0 1 (X ^ i) (InverseWishart.monicLaguerrePolynomial s j) = _
  calc
    _ = ∫ x in Ioi (0 : ℝ), f x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      unfold deformedLaguerreWeight f InverseWishart.laguerreWeight
      simp only [Real.rpow_zero, one_mul, Polynomial.eval_pow, Polynomial.eval_X,
        InverseWishart.eval_monicLaguerrePolynomial _ hs, mul_comm (x ^ i), Real.rpow_natCast]
      rw [show x.rpow (s : ℝ) = x ^ s from Real.rpow_natCast x s]
    _ = ∫ x : InverseWishart.Positive, f x.val ∂InverseWishart.positiveLebesgue := by
      rw [← InverseWishart.positiveLebesgue_map_coe,
        (MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))).integral_map]
    _ = _ := (InverseWishart.laguerre_monomial_moment s hs hij).2

/-- The Taylor rows in the confluent shifted characteristic-polynomial average. -/
def laguerreConfluentMatrix (N s : ℕ) (u : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of (fun i j => (Polynomial.taylor (-u)
    (InverseWishart.monicLaguerrePolynomial s (N + j.val))).coeff i.val)

private theorem laguerreMomentRow_shift (s : ℕ) (hs : -(1 : ℝ) < s) (i j : ℕ) (u : ℝ) :
    laguerreMomentRow s hs i (X ^ j * (X + Polynomial.C u) ^ s) =
      ∫ x in Ioi (0 : ℝ), x ^ (i + j) * (x + u) ^ (s : ℝ) * x ^ (s : ℝ) * Real.exp (-x) := by
  change deformedLaguerrePairing s 0 1 (X ^ i) (X ^ j * (X + Polynomial.C u) ^ s) = _
  simp only [deformedLaguerrePairing, deformedLaguerreWeight, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C,
    Real.rpow_zero, one_mul, Real.rpow_natCast, pow_add, mul_assoc]

private theorem taylor_shift (u : ℝ) :
    Polynomial.taylor (-u) (X + Polynomial.C u) = (X : ℝ[X]) := by
  rw [map_add, Polynomial.taylor_X, Polynomial.taylor_C, add_assoc, ← Polynomial.C_add]
  simp


/-- The confluent determinant and the deformed Hankel determinant have a
common proportionality factor independent of the deformation. -/
theorem deformedLaguerreHankel_eq_confluent (N s : ℕ) :
    ∃ c : ℝ, ∀ u : ℝ,
      deformedLaguerreHankel N s s u = c * (laguerreConfluentMatrix N s u).det := by
  classical
  let e : Fin N ⊕ Fin s ≃ Fin (N + s) := finSumFinEquiv
  let g : Fin N ⊕ Fin s ≃ Fin (N + s) :=
    (Equiv.sumComm (Fin N) (Fin s)).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm s N)))
  let sign : ℝ := Equiv.Perm.sign (g.trans e.symm)
  let norms : ℝ := ∏ i : Fin N, InverseWishart.Draft.laguerreNormSq s i.val
  refine ⟨sign * norms, fun u => ?_⟩
  have hs : -(1 : ℝ) < (s : ℝ) := (by norm_num : -(1 : ℝ) < 0).trans_le (Nat.cast_nonneg s)
  let L : Fin N ⊕ Fin s → ℝ[X] →ₗ[ℝ] ℝ := Sum.elim
    (fun i => laguerreMomentRow s hs i.val)
    (fun i => (Polynomial.lcoeff ℝ i.val).comp (Polynomial.taylor (-u)))
  let P (j : Fin (N + s)) := InverseWishart.monicLaguerrePolynomial s j.val
  let Z : ℝ[X] := X + Polynomial.C u
  let B : Fin N ⊕ Fin s → ℝ[X] := Sum.elim (fun j => X ^ j.val * Z ^ s) (fun j => Z ^ j.val)
  let Q (j : Fin (N + s)) := B (g.symm j)
  have hZ : Z.Monic := Polynomial.monic_X_add_C u
  have hZt : Polynomial.taylor (-u) Z = X := taylor_shift u
  have hP (j : Fin (N + s)) : (P j).natDegree = j.val ∧ (P j).Monic :=
    InverseWishart.monicLaguerrePolynomial_degree s hs j.val
  have hQ (j : Fin (N + s)) : (Q j).natDegree = j.val ∧ (Q j).Monic := by
    obtain ⟨k, rfl⟩ := g.surjective j
    change (B (g.symm (g k))).natDegree = (g k).val ∧ (B (g.symm (g k))).Monic
    rw [Equiv.symm_apply_apply]
    cases k with
    | inl k =>
      change (X ^ k.val * Z ^ s).natDegree = (g (Sum.inl k)).val ∧ (X ^ k.val * Z ^ s).Monic
      have hm : (X ^ k.val : ℝ[X]).Monic := Polynomial.monic_X_pow _
      refine ⟨?_, hm.mul (hZ.pow s)⟩
      rw [hm.natDegree_mul (hZ.pow s), Polynomial.natDegree_X_pow,
        show (Z ^ s).natDegree = s from Polynomial.natDegree_pow_X_add_C s u]
      simp [g, finSumFinEquiv_apply_right, Nat.add_comm]
    | inr k =>
      change (Z ^ k.val).natDegree = (g (Sum.inr k)).val ∧ (Z ^ k.val).Monic
      exact ⟨by simp [Z, g, finSumFinEquiv_apply_left], hZ.pow _⟩
  let MP : Matrix (Fin N ⊕ Fin s) (Fin N ⊕ Fin s) ℝ := Matrix.of (fun i j => L i (P (e j)))
  let MQ : Matrix (Fin N ⊕ Fin s) (Fin N ⊕ Fin s) ℝ := Matrix.of (fun i j => L i (Q (e j)))
  let MB : Matrix (Fin N ⊕ Fin s) (Fin N ⊕ Fin s) ℝ := Matrix.of (fun i j => L i (B j))
  have hPQ : MP.det = MQ.det :=
    (det_linearRows_monic e L P hP).trans (det_linearRows_monic e L Q hQ).symm
  have hMB : MB.det = sign * MQ.det := by
    let p := g.trans e.symm
    have he : MB = MQ.submatrix id p := by
      ext i j
      simp [MB, MQ, Q, p]
    rw [he, Matrix.det_permute']
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j =>
    laguerreMomentRow s hs i.val (InverseWishart.monicLaguerrePolynomial s j.val))
  let T : Matrix (Fin s) (Fin N) ℝ := Matrix.of (fun i j =>
    (Polynomial.taylor (-u) (InverseWishart.monicLaguerrePolynomial s j.val)).coeff i.val)
  have hMPblocks : MP = Matrix.fromBlocks A 0 T (laguerreConfluentMatrix N s u) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change laguerreMomentRow s hs i.val (InverseWishart.monicLaguerrePolynomial s (N + j.val)) = 0
        rw [laguerreMomentRow_monic s hs (by omega), ite_eq_right (by omega)]
    | inr i => cases j <;> rfl
  have hMP : MP.det = norms * (laguerreConfluentMatrix N s u).det := by
    have hTri : A.IsLowerTriangular := by
      intro i j hij
      have hij' : i.val < j.val := hij
      change laguerreMomentRow s hs i.val (InverseWishart.monicLaguerrePolynomial s j.val) = 0
      rw [laguerreMomentRow_monic s hs hij'.le, ite_eq_right hij'.ne]
    rw [hMPblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_of_isLowerTriangular _ hTri]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change laguerreMomentRow s hs i.val (InverseWishart.monicLaguerrePolynomial s i.val) = _
    rw [laguerreMomentRow_monic s hs le_rfl, ite_eq_left rfl]
  let H : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j =>
    ∫ x in Ioi (0 : ℝ), x ^ (i.val + j.val) * (x + u) ^ (s : ℝ) * x ^ (s : ℝ) * Real.exp (-x))
  let U : Matrix (Fin N) (Fin s) ℝ := Matrix.of (fun i j => laguerreMomentRow s hs i.val (Z ^ j.val))
  have hMBblocks : MB = Matrix.fromBlocks H U 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact laguerreMomentRow_shift s hs i.val j.val u
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change (Polynomial.taylor (-u) (X ^ j.val * Z ^ s)).coeff i.val = 0
        rw [Polynomial.taylor_mul, Polynomial.taylor_pow (-u) Z s, hZt, Polynomial.coeff_mul_X_pow',
          ite_eq_right (not_le_of_gt i.isLt)]
      | inr j =>
        change (Polynomial.taylor (-u) (Z ^ j.val)).coeff i.val = (1 : Matrix (Fin s) (Fin s) ℝ) i j
        rw [Polynomial.taylor_pow, hZt]
        simp [Polynomial.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]
  have hdet : MB.det = deformedLaguerreHankel N s s u := by
    rw [hMBblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rfl
  rw [← hdet, hMB, ← hPQ, hMP, mul_assoc]

end

end DistinguishedPainleve
