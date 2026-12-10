import BaileyKeating.OrthogonalGTHaarVanishing
import BaileyKeating.OrthogonalGTDualCauchy
import BaileyKeating.OrthogonalCharacteristicFactors

/-! # Actual SO characteristic-product Haar identity

The finite signed-GT expansion holds on every actual matrix, including repeated
spectra. Its Haar integral retains exactly the rectangular term.
-/
noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory
open TypeC

theorem soGTClassFunction_integrable {m N : ℕ} (lam : RectanglePartition m N) :
    Integrable (soGTClassFunction lam) (soHaar m) :=
  (continuous_soGTClassFunction lam).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The finite dual-Cauchy expansion on actual SO matrices. -/
theorem characteristicProductSO_eq_gtExpansion (N M : ℕ) (x : Fin M → ℂˣ) (g : SO N) :
    (∏ i,charDetSO g (-(x i : ℂ))) =
      (∏ i,(x i : ℂ))^N * ∑ lam : RectanglePartition M N,
        Orthogonal.gtOrthogonalSchur lam x * soGTClassFunction lam.complement g := by
  obtain ⟨t,ht⟩ := exists_so_paired_roots N g
  have hc (i : Fin M) : charDetSO g (-(x i : ℂ)) =
      ∏ j,(1+(x i : ℂ)*(t j : ℂ)) * (1+(x i : ℂ)*(t j : ℂ)⁻¹) := by
    rw [charDetSO_eq_paired_factors g t ht]
    simp only [neg_mul,sub_neg_eq_add]
  have hg (lam : RectanglePartition M N) :
      soGTClassFunction lam.complement g=Orthogonal.gtOrthogonalSchur lam.complement t :=
    soGTClassFunction_eq_gt_of_paired_roots lam.complement g t ht
  simp only [hc,hg]
  exact TypeD.dualCauchy_gt_characteristicFactors x t

/-- The coefficients of the finite expansion are actual probability-Haar averages. -/
theorem averageCharacteristicProductSO_eq_gtExpansion (N M : ℕ) (x : Fin M → ℂˣ) :
    averageCharacteristicProductSO N M (fun i => -(x i : ℂ)) =
      (∏ i,(x i : ℂ))^N * ∑ lam : RectanglePartition M N,
        Orthogonal.gtOrthogonalSchur lam x * soGTHaarAverage lam.complement := by
  unfold averageCharacteristicProductSO
  simp_rw [characteristicProductSO_eq_gtExpansion N M x]
  rw [integral_const_mul,integral_finset_sum]
  · congr 1
    apply sum_congr rfl
    intro lam _
    exact integral_const_mul _ _
  · intro lam _
    exact (soGTClassFunction_integrable lam.complement).const_mul _

theorem averageCharacteristicProductSO_neg_eq_rectangle (N M : ℕ) (x : Fin M → ℂˣ) :
    averageCharacteristicProductSO N M (fun i => -(x i : ℂ)) =
      (∏ i,(x i : ℂ))^N * Orthogonal.rectangularOrthogonalSchur N M x := by
  rw [averageCharacteristicProductSO_eq_gtExpansion]
  have hs : (∑ lam : RectanglePartition M N,
      Orthogonal.gtOrthogonalSchur lam x * soGTHaarAverage lam.complement) =
      Orthogonal.gtOrthogonalSchur (rectangleSignature M N) x := by
    classical
    rw [Finset.sum_eq_single (rectangleSignature M N)]
    · rw [rectangle_complement,soGTHaarAverage_zeroSignature,mul_one]
    · intro lam _ hlam
      have hc : lam.complement ≠ zeroSignature N M :=
        fun h => hlam ((complement_eq_zeroSignature_iff lam).mp h)
      rw [soGTHaarAverage_eq_zero lam.complement hc,mul_zero]
    · simp
  rw [hs,Orthogonal.gtOrthogonalSchur_rectangle]

/-- The actual central matrix -I belongs to SO in its even defining dimension. -/
def soNegOne (N : ℕ) : SO N :=
  ⟨⟨-1,by constructor <;> simp⟩,by
    change (-1 : SOMatrix N).det=1
    rw [Matrix.det_neg,Matrix.det_one,card_soIndex]
    simp [pow_mul]⟩

theorem soComplexMatrix_negOne (N : ℕ) : soComplexMatrix (soNegOne N) = -1 := by
  ext i j
  simp [soComplexMatrix,soMatrix,soNegOne,Matrix.one_apply]
  split_ifs <;> rfl

theorem charDetSO_negOne_mul {N : ℕ} (g : SO N) (z : ℂ) :
    charDetSO (soNegOne N*g) z=charDetSO g (-z) := by
  unfold charDetSO
  rw [soComplexMatrix_mul,soComplexMatrix_negOne]
  simp only [Matrix.neg_mul,one_mul,smul_neg,neg_smul]

theorem averageCharacteristicProductSO_neg (N M : ℕ) (x : Fin M → ℂ) :
    averageCharacteristicProductSO N M (fun i => -x i)=averageCharacteristicProductSO N M x := by
  unfold averageCharacteristicProductSO
  simp_rw [← charDetSO_negOne_mul]
  exact integral_mul_left_eq_self (μ := soHaar N)
    (fun g : SO N => ∏ i,charDetSO g (x i)) (soNegOne N)

/-- The normalized Haar/GT characteristic-product identity, in all natural ranks. -/
theorem averageCharacteristicProductSO_eq_rectangle (N M : ℕ) (x : Fin M → ℂˣ) :
    averageCharacteristicProductSO N M (fun i => (x i : ℂ)) =
      (∏ i,(x i : ℂ))^N * Orthogonal.rectangularOrthogonalSchur N M x := by
  rw [← averageCharacteristicProductSO_neg]
  exact averageCharacteristicProductSO_neg_eq_rectangle N M x

end BaileyKeating.Analytic
