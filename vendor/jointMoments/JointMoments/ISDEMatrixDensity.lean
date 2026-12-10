import JointMoments.ISDEMatrix
import MatrixBougerol.HuaPickrellUnitaryInvariance
import OV.MatrixClassification

/-! The matrix law underlying Proposition 2.11 and equation (16).
The invariant spectral construction agrees with the independently normalized
Hua–Pickrell density against independent-entry real Lebesgue measure. -/

open MeasureTheory
open scoped BigOperators
open OV.MatrixModel OrbitalBetaRandomEntire

namespace JointMoments

set_option backward.isDefEq.respectTransparency false

noncomputable section

local instance (priority := 2000) measurableHermitianForMatrixDensity (N : ℕ) :
    MeasurableSpace (Hermitian N) :=
  Subtype.instMeasurableSpace

/-- The two matrix carriers retain exactly the same entries. -/
def cauchyHermitianEquiv (N : ℕ) : CauchyMoments.HermitianMatrix N ≃ᵐ Hermitian N where
  toFun H := ⟨H.val, H.isHermitian⟩
  invFun H := ⟨H.val, H.property.isSelfAdjoint⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  measurable_toFun := (continuous_subtype_val.subtype_mk _).measurable
  measurable_invFun := (continuous_subtype_val.subtype_mk _).measurable

theorem cauchyHermitianEquiv_conjugate {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (H : CauchyMoments.HermitianMatrix N) :
    cauchyHermitianEquiv N (CauchyMoments.hermitianConjugate U H) =
      conjugate U (cauchyHermitianEquiv N H) := Subtype.ext rfl

theorem eigenvalues_cauchyHermitianEquiv {N : ℕ} (H : CauchyMoments.HermitianMatrix N) :
    eigenvalues (cauchyHermitianEquiv N H) = toTuple (ISDE.huaPickrellMatrixRow H) := by
  rfl

/-- The independent matrix density is invariant on the corner's matrix carrier. -/
theorem matrixMeasure_asCorner_invariant (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) :
    UnitarilyInvariant ((MatrixBougerol.HuaPickrellMatrix.matrixMeasure s N hs).map
      (cauchyHermitianEquiv N)) := by
  intro U
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map hU (cauchyHermitianEquiv N).measurable]
  have he : conjugate U ∘ cauchyHermitianEquiv N =
      cauchyHermitianEquiv N ∘ CauchyMoments.hermitianConjugate U :=
    funext fun H => (cauchyHermitianEquiv_conjugate U H).symm
  rw [he, ← Measure.map_map (cauchyHermitianEquiv N).measurable
    (CauchyMoments.measurable_hermitianConjugate U),
    MatrixBougerol.HuaPickrellMatrix.map_matrixMeasure_conjugate]

/-- Its spectrum is exactly the signed decreasing row, including multiplicities. -/
theorem map_matrixMeasure_asCorner_eigenvalues (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) :
    ((MatrixBougerol.HuaPickrellMatrix.matrixMeasure s N hs).map
      (cauchyHermitianEquiv N)).map eigenvalues =
      (ISDE.huaPickrellSignedRowMeasure s N hs).map toTuple := by
  rw [Measure.map_map (measurable_eigenvalues N) (cauchyHermitianEquiv N).measurable]
  have he : eigenvalues ∘ cauchyHermitianEquiv N =
      toTuple ∘ ISDE.huaPickrellMatrixRow := funext eigenvalues_cauchyHermitianEquiv
  rw [he, ← Measure.map_map (measurable_toTuple N)
    (ISDE.continuous_huaPickrellMatrixRow N).measurable,
    ISDE.map_matrixMeasure_huaPickrellMatrixRow]

/-- The matrix corners used for equation (16) have the source Hua–Pickrell matrix law. -/
theorem huaPickrellCorner_eq_matrixMeasure (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (huaPickrellCorner s hs n).toMeasure =
      (MatrixBougerol.HuaPickrellMatrix.matrixMeasure (s : ℂ) (n + 1)
        (by rw [Complex.ofReal_re]; linarith)).map (cauchyHermitianEquiv (n + 1)) := by
  let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have he := invariant_eq_spectral_mixture
    ((MatrixBougerol.HuaPickrellMatrix.matrixMeasure (s : ℂ) (n + 1) hsc).map
      (cauchyHermitianEquiv (n + 1)))
    (matrixMeasure_asCorner_invariant (s : ℂ) (n + 1) hsc)
  rw [map_matrixMeasure_asCorner_eigenvalues] at he
  exact he

/-- The same corner law, expressed on self-adjoint matrices, has the actual
independent-entry density from the source matrix construction. -/
theorem map_huaPickrellCorner_eq_entryDensity (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (huaPickrellCorner s hs n).toMeasure.map (cauchyHermitianEquiv (n + 1)).symm =
      (CauchyMoments.hermitianEntryMeasure (n + 1)).withDensity
        (fun H => ENNReal.ofReal
          ((∏ i : Fin (n + 1), MatrixBougerol.scalarWeight (s : ℂ) (n + 1)
            (H.isHermitian.eigenvalues i)) /
            MatrixBougerol.HuaPickrellMatrix.matrixNormalizer (s : ℂ) (n + 1))) := by
  rw [huaPickrellCorner_eq_matrixMeasure,
    Measure.map_map (cauchyHermitianEquiv (n + 1)).symm.measurable
      (cauchyHermitianEquiv (n + 1)).measurable,
    show (cauchyHermitianEquiv (n + 1)).symm ∘ cauchyHermitianEquiv (n + 1) = id from
      funext (cauchyHermitianEquiv (n + 1)).symm_apply_apply,
    Measure.map_id,
    MatrixBougerol.HuaPickrellMatrix.matrixMeasure_eq_entryDensity]

/-- The real slice is the determinant density in the proof of Proposition 2.11. -/
theorem map_huaPickrellCorner_eq_real_entryDensity (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (huaPickrellCorner s hs n).toMeasure.map (cauchyHermitianEquiv (n + 1)).symm =
      (CauchyMoments.hermitianEntryMeasure (n + 1)).withDensity
        (fun H => ENNReal.ofReal
          (((Matrix.det (1 + (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ^ 2)).re ^
            (-(s + ((n + 1 : ℕ) : ℝ)))) /
            MatrixBougerol.HuaPickrellMatrix.matrixNormalizer (s : ℂ) (n + 1))) := by
  rw [map_huaPickrellCorner_eq_entryDensity]
  congr 1
  funext H
  congr 2
  change (∏ i : Fin (n + 1), MatrixBougerol.scalarWeight (s : ℂ) (n + 1)
      (H.isHermitian.eigenvalues i)) =
    CauchyMoments.hermitianDeterminantWeight s H.val H.isHermitian
  rw [CauchyMoments.hermitianDeterminantWeight_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  unfold MatrixBougerol.scalarWeight CauchyMoments.cauchyWeight
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, Real.exp_zero, mul_one]
  rw [show -s - ((n + 1 : ℕ) : ℝ) = -(s + ((n + 1 : ℕ) : ℝ)) by ring]

/-- The entry-volume normalizer has the printed product on the full real strip. -/
theorem matrixNormalizer_eq_printed_ofReal (s : ℝ) {N : ℕ} (hN : 0 < N)
    (hs : -(1 / 2 : ℝ) < s) :
    MatrixBougerol.HuaPickrellMatrix.matrixNormalizer (s : ℂ) N =
      CauchyMoments.printedCauchyMatrixNormalizer s N := by
  rw [MatrixBougerol.HuaPickrellMatrix.matrixNormalizer,
    MatrixBougerol.HuaPickrellIntegrability.integral_eigenvalueWeight_ofReal s N (by linarith),
    generalizedCauchyEigenvalueNormalizer_eq N s hN hs,
    huaPickrellNormalizer_eq_printed,
    CauchyMoments.printedCauchyMatrixNormalizer_eq_angular_factorial_mul_printed]
  ring

end

end JointMoments
