import BaileyKeating.GTGeneralHaarVanishing

/-! # The full symplectic determinant-product Haar identity -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory BaileyKeating.TypeC

/-- The finite Haar expansion has exactly its zero-complement rectangular term. -/
theorem averageCharacteristicProduct_neg_eq_rectangle (N M : ℕ) (x : Fin M → ℂˣ) :
    averageCharacteristicProduct N M (fun i => -(x i : ℂ)) =
      (∏ i, (x i : ℂ)) ^ N * rectangularSymplecticSchur N M x := by
  rw [averageCharacteristicProduct_eq_gtExpansion]
  have hs : (∑ lam : RectanglePartition M N,
      gtSymplecticSchur lam x * spGTHaarAverage lam.complement) =
      gtSymplecticSchur (rectangleSignature M N) x := by
    classical
    rw [Finset.sum_eq_single (rectangleSignature M N)]
    · rw [rectangle_complement, spGTHaarAverage_zeroSignature, mul_one]
    · intro lam _ hlam
      have hc : lam.complement ≠ zeroSignature N M :=
        fun h => hlam ((complement_eq_zeroSignature_iff lam).mp h)
      rw [spGTHaarAverage_eq_zero lam.complement hc, mul_zero]
    · simp
  rw [hs, gtSymplecticSchur_rectangle]

theorem charDet_spNegOne_mul {N : ℕ} (g : Sp N) (z : ℂ) :
    charDet (spNegOne N * g) z = charDet g (-z) := by
  unfold charDet
  change (1-z • ((-1 : SpMatrix N) * spMatrix g)).det = _
  simp only [Matrix.neg_mul, one_mul, smul_neg, neg_smul]

theorem averageCharacteristicProduct_neg (N M : ℕ) (x : Fin M → ℂ) :
    averageCharacteristicProduct N M (fun i => -x i) = averageCharacteristicProduct N M x := by
  unfold averageCharacteristicProduct
  simp_rw [← charDet_spNegOne_mul]
  exact integral_mul_left_eq_self (μ := spHaar N) (fun g : Sp N => ∏ i, charDet g (x i)) (spNegOne N)

/-- The actual normalized symplectic Haar average, for all complex unit parameters and all ranks. -/
theorem averageCharacteristicProduct_eq_rectangle (N M : ℕ) (x : Fin M → ℂˣ) :
    averageCharacteristicProduct N M (fun i => (x i : ℂ)) =
      (∏ i, (x i : ℂ)) ^ N * rectangularSymplecticSchur N M x := by
  rw [← averageCharacteristicProduct_neg]
  exact averageCharacteristicProduct_neg_eq_rectangle N M x

end BaileyKeating.Analytic
