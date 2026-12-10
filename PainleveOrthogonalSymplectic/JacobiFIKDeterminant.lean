import PainleveOrthogonalSymplectic.JacobiFIKMatrix
import Mathlib.Algebra.Polynomial.Div

/-!
# Exact determinant of the Jacobi Fokas–Its–Kitaev matrix

Polynomial division and moment orthogonality give a resolvent Wronskian off the
closed interval `[0, 1]`. With the Cauchy-transform signs and norm constants of
`JacobiFIKMatrix`, this proves that the actual matrix has determinant one.
-/

open MeasureTheory Polynomial Set Finset
open scoped BigOperators
namespace PainleveOrthogonalSymplectic
noncomputable section


/-- The complement of the closed Jacobi orthogonality interval in the complex plane. -/
def jacobiOffCut (z : ℂ) : Prop := ∀ x ∈ Set.Icc (0 : ℝ) 1, z ≠ (x : ℂ)

/-- Every polynomial Cauchy integrand is absolutely integrable off the closed interval. -/
theorem integrableOn_jacobiMomentResolvent_offCut {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (P : ℝ[X]) (k : ℕ) {z : ℂ} (hz : jacobiOffCut z) :
    IntegrableOn (fun x => jacobiMomentDensity a b t P k x / (z - (x : ℂ))) (Ioo (0 : ℝ) 1) := by
  let g (x : ℝ) : ℂ := (z - (x : ℂ))⁻¹
  have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    exact ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).inv₀
      (sub_ne_zero.mpr (hz x hx))).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm
  have hm : Measurable g := (measurable_const.sub Complex.continuous_ofReal.measurable).inv
  have hbnd : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖g x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact hC ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  have hi := (integrableOn_jacobiMomentDensity ha hb ht P k).mul_bdd hm.aestronglyMeasurable hbnd
  refine hi.congr ?_
  filter_upwards [] with x
  simp only [g, div_eq_mul_inv]

private theorem complex_pairing_formula {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (Q : ℂ[X]) (hQ : Q.natDegree ≤ n) :
    IntegrableOn (fun x : ℝ => Q.eval (x : ℂ) * jacobiMomentDensity a b t (jacobiOrthogonalPolynomial ha hb ht n) 0 x) (Ioo (0 : ℝ) 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, Q.eval (x : ℂ) * jacobiMomentDensity a b t (jacobiOrthogonalPolynomial ha hb ht n) 0 x) =
      Q.coeff n * (jacobiOrthogonalNorm ha hb ht n : ℂ) := by
  let P := jacobiOrthogonalPolynomial ha hb ht n
  have hpoint (x : ℝ) : Q.eval (x : ℂ) * jacobiMomentDensity a b t P 0 x =
      ∑ k ∈ range (n + 1), Q.coeff k * jacobiMomentDensity a b t P k x := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [jacobiMomentDensity, pow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hI (k : ℕ) := (integrableOn_jacobiMomentDensity ha hb ht P k).const_mul (Q.coeff k)
  have hi : IntegrableOn (fun x => ∑ k ∈ range (n + 1), Q.coeff k * jacobiMomentDensity a b t P k x) (Ioo (0 : ℝ) 1) :=
    integrable_finsetSum _ fun k _ => hI k
  have hm (k : ℕ) : (∫ x in Ioo (0 : ℝ) 1, jacobiMomentDensity a b t P k x) =
      (inverseJacobiPairing a b t P (X ^ k) : ℂ) := by
    simp only [jacobiMomentDensity, integral_complex_ofReal, inverseJacobiPairing, eval_pow, eval_X]
  constructor
  · exact hi.congr (.of_forall fun x => (hpoint x).symm)
  · change (∫ x in Ioo (0 : ℝ) 1, Q.eval (x : ℂ) * jacobiMomentDensity a b t P 0 x) = _
    simp_rw [hpoint]
    rw [integral_finsetSum _ (fun k _ => hI k)]
    simp only [integral_const_mul, hm]
    rw [Finset.sum_eq_single n]
    · rw [jacobiOrthogonalPolynomial_leading_moment ha hb ht n]
    · intro k hk hkn
      rw [jacobiOrthogonalPolynomial_monomial_orthogonal ha hb ht n k (by have := mem_range.mp hk; omega), Complex.ofReal_zero, mul_zero]
    · simp

private theorem quotient_eval_identity (P : ℂ[X]) (z x : ℂ) :
    P.eval z + (x - z) * (P /ₘ (X - C z)).eval x = P.eval x := by
  have h := congrArg (fun Q : ℂ[X] => Q.eval x) (modByMonic_add_div P (X - C z))
  simpa only [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X] using h

/-- Moment orthogonality gives the exact polynomial-resolvent Wronskian. -/
theorem jacobiResolvent_wronskian_offCut {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) {z : ℂ} (hz : jacobiOffCut z) :
    (jacobiOrthogonalPolynomial ha hb ht (n + 1)).eval₂ Complex.ofRealHom z *
        inverseJacobiResolvent a b t (jacobiOrthogonalPolynomial ha hb ht n) z -
    (jacobiOrthogonalPolynomial ha hb ht n).eval₂ Complex.ofRealHom z *
        inverseJacobiResolvent a b t (jacobiOrthogonalPolynomial ha hb ht (n + 1)) z =
      (jacobiOrthogonalNorm ha hb ht n : ℂ) := by
  let P := jacobiOrthogonalPolynomial ha hb ht n
  let R := jacobiOrthogonalPolynomial ha hb ht (n + 1)
  let Pc := P.map Complex.ofRealHom
  let Rc := R.map Complex.ofRealHom
  let Q := Rc /ₘ (X - C z)
  let S := Pc /ₘ (X - C z)
  have hP : Pc.Monic := (jacobiOrthogonalPolynomial_monic_natDegree ha hb ht n).1.map _
  have hR : Rc.Monic := (jacobiOrthogonalPolynomial_monic_natDegree ha hb ht (n + 1)).1.map _
  have hPd : Pc.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    exact (jacobiOrthogonalPolynomial_monic_natDegree ha hb ht n).2
  have hRd : Rc.natDegree = n + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    exact (jacobiOrthogonalPolynomial_monic_natDegree ha hb ht (n + 1)).2
  have hQd : Q.natDegree = n := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hRd]
    omega
  have hSd : S.natDegree ≤ n := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hPd]
    exact Nat.sub_le _ _
  have hQcoeff : Q.coeff n = 1 := by
    rw [← hQd]
    change Q.leadingCoeff = 1
    rw [leadingCoeff_divByMonic_X_sub_C Rc (by rw [degree_eq_natDegree hR.ne_zero, hRd]; exact_mod_cast Nat.succ_ne_zero n), hR.leadingCoeff]
  have hScoeff : S.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (hSd.trans_lt (Nat.lt_succ_self _))
  have hL := complex_pairing_formula ha hb ht n Q hQd.le
  have hH := complex_pairing_formula ha hb ht (n + 1) S (hSd.trans (Nat.le_succ _))
  have hiP := integrableOn_jacobiMomentResolvent_offCut ha hb ht P 0 hz
  have hiR := integrableOn_jacobiMomentResolvent_offCut ha hb ht R 0 hz
  have hraw : Rc.eval z * inverseJacobiResolvent a b t P z - Pc.eval z * inverseJacobiResolvent a b t R z =
      (jacobiOrthogonalNorm ha hb ht n : ℂ) := by
    calc
      _ = ∫ x in Ioo (0 : ℝ) 1,
          Rc.eval z * (jacobiMomentDensity a b t P 0 x / (z - (x : ℂ))) -
          Pc.eval z * (jacobiMomentDensity a b t R 0 x / (z - (x : ℂ))) := by
        rw [integral_sub (hiP.const_mul _) (hiR.const_mul _)]
        simp only [integral_const_mul, inverseJacobiResolvent]
      _ = ∫ x in Ioo (0 : ℝ) 1,
          Q.eval (x : ℂ) * jacobiMomentDensity a b t P 0 x -
          S.eval (x : ℂ) * jacobiMomentDensity a b t R 0 x := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        dsimp only
        have hpx : jacobiMomentDensity a b t P 0 x = Pc.eval (x : ℂ) * (inverseJacobiWeight a b t x : ℂ) := by
          have he := Polynomial.eval_map_apply (p := P) Complex.ofRealHom x
          change Pc.eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) at he
          rw [he]
          simp [jacobiMomentDensity]
        have hrx : jacobiMomentDensity a b t R 0 x = Rc.eval (x : ℂ) * (inverseJacobiWeight a b t x : ℂ) := by
          have he := Polynomial.eval_map_apply (p := R) Complex.ofRealHom x
          change Rc.eval (x : ℂ) = ((R.eval x : ℝ) : ℂ) at he
          rw [he]
          simp [jacobiMomentDensity]
        rw [hpx, hrx, ← quotient_eval_identity Rc z (x : ℂ), ← quotient_eval_identity Pc z (x : ℂ)]
        have hden : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (hz x (Ioo_subset_Icc_self hx))
        dsimp only [Q, S]
        field_simp [hden]
        <;> ring
      _ = _ := by
        rw [integral_sub hL.1 hH.1, hL.2, hH.2, hQcoeff, hScoeff, one_mul, zero_mul, sub_zero]
  simpa only [Rc, Pc, Polynomial.eval_map] using hraw

/-- The actual FIK matrix has determinant one throughout the complement of its closed cut. -/
theorem det_jacobiFIKMatrix_eq_one {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) {z : ℂ} (hz : jacobiOffCut z) : (jacobiFIKMatrix ha hb ht n z).det = 1 := by
  have hn : (jacobiOrthogonalNorm ha hb ht n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (jacobiOrthogonalNorm_pos ha hb ht n).ne'
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hw := jacobiResolvent_wronskian_offCut ha hb ht n hz
  calc
    _ = ((jacobiOrthogonalPolynomial ha hb ht (n + 1)).eval₂ Complex.ofRealHom z *
        inverseJacobiResolvent a b t (jacobiOrthogonalPolynomial ha hb ht n) z -
        (jacobiOrthogonalPolynomial ha hb ht n).eval₂ Complex.ofRealHom z *
        inverseJacobiResolvent a b t (jacobiOrthogonalPolynomial ha hb ht (n + 1)) z) /
          (jacobiOrthogonalNorm ha hb ht n : ℂ) := by
      rw [det_jacobiFIKMatrix]
      unfold jacobiFIKGamma inverseJacobiCauchyTransform
      field_simp
      <;> ring
    _ = 1 := by rw [hw, div_self hn]
end
end PainleveOrthogonalSymplectic
