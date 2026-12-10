import JointMoments.ISDEMatrixDensity
import JointMoments.CharacteristicLimitRegularity
import Mathlib.MeasureTheory.Integral.Pi

/-! The concrete finite Cauchy Hankel transform underlying Proposition 1.6.
The generic complex Andréief proof below is ported from
`Moments.Andreief`.
No Painlevé equation for this determinant is assumed or asserted. -/

open Matrix Finset MeasureTheory
open scoped BigOperators ENNReal

namespace JointMoments
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) measurableHermitianForHankel (N : ℕ) :
    MeasurableSpace (OV.MatrixModel.Hermitian N) := Subtype.instMeasurableSpace

private theorem complex_det_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  rfl

private theorem complex_integrable_det_rows {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → Fin n → X → ℂ) (hf : ∀ i j, Integrable (f i j) (μ i)) :
    Integrable (fun x : Fin n → X => Matrix.det (fun i j => f i j (x i))) (Measure.pi μ) := by
  simp only [complex_det_columns]
  apply integrable_finsetSum
  intro σ _
  exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

private theorem complex_integral_det_rows {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → Fin n → X → ℂ) (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ x : Fin n → X, Matrix.det (fun i j => f i j (x i)) ∂Measure.pi μ) =
      Matrix.det (fun i j => ∫ t, f i j t ∂μ i) := by
  classical
  simp only [complex_det_columns]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · intro σ _
    exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

/-- Generic complex Andréief identity, with all mixed integrability premises visible. -/
theorem complex_andreief {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f g : Fin n → X → ℂ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) μ) :
    (∫ x : Fin n → X,
      Matrix.det (fun i j => f j (x i)) * Matrix.det (fun i j => g j (x i))
      ∂Measure.pi (fun _ => μ)) =
      (n.factorial : ℂ) * Matrix.det (fun i j => ∫ t, f i t * g j t ∂μ) := by
  classical
  let G : Matrix (Fin n) (Fin n) ℂ := fun i j => ∫ t, f i t * g j t ∂μ
  have hm (σ : Equiv.Perm (Fin n)) (x : Fin n → X) :
      (∏ i, f (σ i) (x i)) * Matrix.det (fun i j => g j (x i)) =
        Matrix.det (fun i j => f (σ i) (x i) * g j (x i)) :=
    (Matrix.det_mul_column _ _).symm
  have hi (σ : Equiv.Perm (Fin n)) : Integrable (fun x : Fin n → X =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * Matrix.det (fun i j => f (σ i) (x i) * g j (x i)))
      (Measure.pi (fun _ => μ)) :=
    (complex_integrable_det_rows (fun _ => μ) (fun i j t => f (σ i) t * g j t)
      (fun i j => hfg (σ i) j)).const_mul _
  have hex (x : Fin n → X) :
      Matrix.det (fun i j => f j (x i)) * Matrix.det (fun i j => g j (x i)) =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Matrix.det (fun i j => f (σ i) (x i) * g j (x i)) := by
    rw [complex_det_columns (fun i j => f j (x i)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_assoc, hm]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun σ _ => hi σ)]
  simp only [integral_const_mul]
  have ht (σ : Equiv.Perm (Fin n)) :
      (∫ x : Fin n → X, Matrix.det (fun i j => f (σ i) (x i) * g j (x i)) ∂Measure.pi (fun _ => μ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * G.det := by
    rw [complex_integral_det_rows _ _ (fun i j => hfg (σ i) j)]
    exact Matrix.det_permute σ G
  simp_rw [ht]
  have hs (σ : Equiv.Perm (Fin n)) : ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * G.det) = G.det := by
    rw [← mul_assoc, ← Int.cast_mul]
    simp
  simp only [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The actual one-variable Fourier moments of the finite Cauchy weight. -/
def cauchyFourierMoment (N : ℕ) (s u : ℝ) (m : ℕ) : ℂ :=
  ∫ x : ℝ, (x : ℂ) ^ m * (CauchyMoments.cauchyWeight (s + (N : ℝ)) x : ℂ) *
    Complex.exp (Complex.I * ((u * x / 2 : ℝ) : ℂ))

/-- The concrete zero-based Hankel determinant of these Fourier moments. -/
def finiteCauchyHankel (N : ℕ) (s u : ℝ) : ℂ :=
  Matrix.det (fun i j : Fin N => cauchyFourierMoment N s u (i.val + j.val))

private theorem norm_fourierPhase (u x : ℝ) :
    ‖Complex.exp (Complex.I * ((u * x / 2 : ℝ) : ℂ))‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- The genuine deformed Cauchy integral is N! times its Hankel determinant. -/
theorem integral_cauchyFourierWeight_eq_hankel (N : ℕ) (s u : ℝ)
    (hs : -(1 / 2 : ℝ) < s) :
    (∫ x : Row N, (huaPickrellWeight s x : ℂ) *
      Complex.exp (Complex.I * ((u * traceSum x / 2 : ℝ) : ℂ))) =
      (N.factorial : ℂ) * finiteCauchyHankel N s u := by
  let f : Fin N → ℝ → ℂ := fun i x => (x : ℂ) ^ i.val
  let g : Fin N → ℝ → ℂ := fun j x => (x : ℂ) ^ j.val *
    (CauchyMoments.cauchyWeight (s + (N : ℝ)) x : ℂ) *
      Complex.exp (Complex.I * ((u * x / 2 : ℝ) : ℂ))
  have hi (i j : Fin N) : Integrable (fun x => f i x * g j x) := by
    have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hd : ((i.val + j.val : ℕ) : ℝ) < 2 * (s + (N : ℝ)) - 1 := by push_cast; linarith
    have hI := (CauchyMoments.integrable_cauchyMonomial (s + (N : ℝ)) (i.val + j.val) hd).ofReal.mul_bdd
      (show AEStronglyMeasurable (fun x : ℝ => Complex.exp (Complex.I * ((u * x / 2 : ℝ) : ℂ))) volume from by fun_prop)
      (Filter.Eventually.of_forall fun x => (norm_fourierPhase u x).le)
    apply hI.congr
    filter_upwards [] with x
    change Complex.ofReal (x ^ (i.val + j.val) * CauchyMoments.cauchyWeight (s + (N : ℝ)) x) * _ = _
    simp only [f, g, Complex.ofReal_mul, Complex.ofReal_pow, pow_add]
    ac_rfl
  have hA := complex_andreief volume f g hi
  rw [← volume_pi] at hA
  have hentry (i j : Fin N) : (∫ x : ℝ, f i x * g j x) =
      cauchyFourierMoment N s u (i.val + j.val) := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [f, g, pow_add]
    ring
  simp_rw [hentry] at hA
  change _ = (N.factorial : ℂ) * finiteCauchyHankel N s u at hA
  rw [← hA]
  apply integral_congr_ae
  filter_upwards [] with x
  let V : Matrix (Fin N) (Fin N) ℂ := Matrix.vandermonde (fun i => (x i : ℂ))
  have hf : Matrix.det (fun i j => f j (x i)) = V.det := rfl
  have hg : Matrix.det (fun i j => g j (x i)) =
      (∏ i, (CauchyMoments.cauchyWeight (s + (N : ℝ)) (x i) : ℂ) *
        Complex.exp (Complex.I * ((u * x i / 2 : ℝ) : ℂ))) * V.det := by
    have he : (fun i j => g j (x i)) = fun i j =>
        ((CauchyMoments.cauchyWeight (s + (N : ℝ)) (x i) : ℂ) *
          Complex.exp (Complex.I * ((u * x i / 2 : ℝ) : ℂ))) * V i j := by
      funext i j
      dsimp [g, V, Matrix.vandermonde]
      ring
    rw [he]
    exact Matrix.det_mul_column _ V
  have hv : V.det = (CauchyMoments.eigenvalueVandermonde x : ℂ) := by
    rw [show V = Matrix.vandermonde (fun i => (x i : ℂ)) from rfl, Matrix.det_vandermonde]
    simp only [CauchyMoments.eigenvalueVandermonde, Complex.ofReal_prod, Complex.ofReal_sub]
  have hp : (∏ i : Fin N, Complex.exp (Complex.I * ((u * x i / 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((u * traceSum x / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [traceSum, Finset.mul_sum, Finset.sum_div, Complex.ofReal_sum]
  have hw : (huaPickrellWeight s x : ℂ) = V.det ^ 2 *
      ∏ i : Fin N, (CauchyMoments.cauchyWeight (s + (N : ℝ)) (x i) : ℂ) := by
    rw [hv]
    simp only [huaPickrellWeight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
      CauchyMoments.cauchyWeight]
    congr 3
    ring
  rw [hf, hg, Finset.prod_mul_distrib, hp, hw]
  ring

/-- At zero deformation this determinant is the actual chamber normalizer. -/
theorem finiteCauchyHankel_zero (N : ℕ) (hN : 0 < N) (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) : finiteCauchyHankel N s 0 = (huaPickrellNormalizer N s : ℂ) := by
  have he := integral_cauchyFourierWeight_eq_hankel N s 0 hs
  simp only [zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at he
  have hcomplex : (∫ x : Row N, (huaPickrellWeight s x : ℂ)) =
      Complex.ofReal (∫ x : Row N, huaPickrellWeight s x) := integral_complex_ofReal
  rw [hcomplex, integral_huaPickrellWeight s hN hs, Complex.ofReal_mul] at he
  exact (mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero N) he).symm

private theorem labeledDensity_ofReal (N : ℕ) (hN : 0 < N) (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (x : Row N) :
    MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueDensity (s : ℂ) N
      (by rw [Complex.ofReal_re]; linarith) x =
      huaPickrellWeight s x / ((N.factorial : ℝ) * huaPickrellNormalizer N s) := by
  have hw : MatrixBougerol.ChamberDensity.eigenvalueWeight (s : ℂ) N = huaPickrellWeight s := by
    funext y
    simp only [MatrixBougerol.ChamberDensity.eigenvalueWeight,
      MatrixBougerol.HuaPickrellIntegrability.scalarWeight_ofReal, huaPickrellWeight,
      MatrixBougerol.ChamberDensity.vandermonde, CauchyMoments.eigenvalueVandermonde,
      CauchyMoments.cauchyWeight]
    congr 2
    funext i
    congr 1
    ring
  rw [MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueDensity, hw, integral_huaPickrellWeight s hN hs]

/-- The trace law agrees under the actual ordered and labeled probabilities. -/
theorem map_huaPickrell_trace_eq_labeled (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (huaPickrell (n + 1) s).map traceSum =
      (MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueMeasure (s : ℂ) (n + 1)
        (by rw [Complex.ofReal_re]; linarith)).map traceSum := by
  let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  let tr : CauchyMoments.HermitianMatrix (n + 1) → ℝ := fun H => H.val.trace.re
  have htr : Measurable tr := by unfold tr Matrix.trace; fun_prop
  have hclass : CauchyMoments.HermitianClassFunction tr := by
    intro U H
    change (Matrix.trace (Unitary.conjStarAlgAut ℂ _ U H.val)).re = H.val.trace.re
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hLabel := MatrixBougerol.HuaPickrellMatrix.map_matrixMeasure_classStatistic
    (s : ℂ) (n + 1) hsc tr htr hclass
  have hdiag : (fun x : Row (n + 1) => tr (CauchyMoments.hermitianDiagonal x)) = traceSum := by
    funext x
    simp [tr, CauchyMoments.hermitianDiagonal, Matrix.trace_diagonal, traceSum]
  rw [hdiag] at hLabel
  have hCorner := map_huaPickrellCorner_trace s hs n
  rw [huaPickrellCorner_eq_matrixMeasure,
    Measure.map_map (by unfold Matrix.trace; fun_prop) (cauchyHermitianEquiv _).measurable] at hCorner
  exact hCorner.symm.trans hLabel

/-- The normalized finite transform is the ratio of its genuine deformed
Cauchy Hankel determinant and its zero-deformation determinant. -/
theorem normalizedTraceCharacteristic_eq_hankel_ratio
    (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) (t : ℝ) :
    normalizedTraceCharacteristic (n + 1) s t =
      finiteCauchyHankel (n + 1) s (t / ((n + 1 : ℕ) : ℝ)) /
        finiteCauchyHankel (n + 1) s 0 := by
  let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  let F : ℝ → ℂ := fun y => Complex.exp (Complex.I *
    (((t / ((n + 1 : ℕ) : ℝ)) * y / 2 : ℝ) : ℂ))
  have hF : Measurable F := by unfold F; fun_prop
  have htr : Measurable (traceSum (N := n + 1)) := by unfold traceSum; fun_prop
  have he := congrArg (fun m : Measure ℝ => ∫ y, F y ∂m) (map_huaPickrell_trace_eq_labeled s hs n)
  rw [integral_map htr.aemeasurable hF.aestronglyMeasurable,
    integral_map htr.aemeasurable hF.aestronglyMeasurable] at he
  have hleft : (∫ x : Row (n + 1), F (traceSum x) ∂huaPickrell (n + 1) s) =
      normalizedTraceCharacteristic (n + 1) s t := by
    apply integral_congr_ae
    filter_upwards [] with x
    congr 1
    unfold F normalizedTrace
    push_cast
    ring
  rw [hleft] at he
  rw [he, finiteCauchyHankel_zero _ (Nat.succ_pos n) s hs]
  rw [MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (MatrixBougerol.HuaPickrellMatrix.continuous_labeledEigenvalueDensity (s : ℂ) (n + 1) hsc).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueDensity_nonneg
    (s : ℂ) (n + 1) hsc _)]
  simp only [RCLike.real_smul_eq_coe_mul, labeledDensity_ofReal _ (Nat.succ_pos n) s hs]
  have hpoint (x : Row (n + 1)) :
      (huaPickrellWeight s x / (((n + 1).factorial : ℝ) * huaPickrellNormalizer (n + 1) s) : ℝ) *
        F (traceSum x) =
      ((huaPickrellWeight s x : ℂ) * Complex.exp (Complex.I *
        ((((t / ((n + 1 : ℕ) : ℝ)) * traceSum x / 2 : ℝ)) : ℂ))) /
          (((n + 1).factorial : ℂ) * (huaPickrellNormalizer (n + 1) s : ℂ)) := by
    unfold F
    push_cast
    ring
  calc
    _ = ∫ x : Row (n + 1),
        ((huaPickrellWeight s x : ℂ) * Complex.exp (Complex.I *
          (((t / ((n + 1 : ℕ) : ℝ)) * traceSum x / 2 : ℝ) : ℂ))) /
            (((n + 1).factorial : ℂ) * (huaPickrellNormalizer (n + 1) s : ℂ)) :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_div, integral_cauchyFourierWeight_eq_hankel _ s _ hs]
      exact mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero (n + 1))

end
end JointMoments
