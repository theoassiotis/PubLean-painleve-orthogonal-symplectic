module

public import ExchangeableArrays.MatrixStatements

/-! Principal-minor identities, measurability, and relabelling. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace ExchangeableArrays

/-- Every principal minor is a continuous real function of the Hermitian entries. -/
theorem continuous_principalMinor (J : Finset ℕ) : Continuous (principalMinor J) := by
  exact Complex.continuous_re.comp ((continuous_subtype_val.matrix_submatrix
    (Subtype.val : J → ℕ) (Subtype.val : J → ℕ)).matrix_det)

@[fun_prop]
theorem measurable_principalMinor (J : Finset ℕ) : Measurable (principalMinor J) :=
  (continuous_principalMinor J).measurable

@[fun_prop]
theorem measurable_minorArray (k : ℕ) : Measurable (minorArray k) :=
  measurable_pi_iff.mpr fun J => measurable_principalMinor J.val

@[fun_prop]
theorem measurable_matrixRelabel (σ : Equiv.Perm ℕ) : Measurable (matrixRelabel σ) := by
  exact (Measurable.of_eval_matrix _ fun i j =>
    (Matrix.measurable_apply (i := σ i) (j := σ j)).comp measurable_subtype_coe).subtype_mk

private theorem det_principal_submatrix_map {α β R : Type*} [DecidableEq α] [DecidableEq β]
    [CommRing R] (M : Matrix α α R) (e : β ↪ α) (J : Finset β) :
    (M.submatrix (fun j : J => e j.val) (fun j : J => e j.val)).det =
      (M.submatrix (Subtype.val : J.map e → α) (Subtype.val : J.map e → α)).det := by
  exact Matrix.det_submatrix_equiv_self (Finset.equivMap e J)
    (M.submatrix (Subtype.val : J.map e → α) (Subtype.val : J.map e → α))

/-- Relabelling a matrix relabels its principal minors. -/
theorem principalMinor_matrixRelabel (σ : Equiv.Perm ℕ) (J : Finset ℕ)
    (H : InfiniteHermitian) :
    principalMinor J (matrixRelabel σ H) = principalMinor (J.map σ.toEmbedding) H := by
  exact congrArg Complex.re (det_principal_submatrix_map H.val σ.toEmbedding J)

/-- The minor array commutes exactly with every permutation of labels. -/
theorem minorArray_matrixRelabel (k : ℕ) (σ : Equiv.Perm ℕ) (H : InfiniteHermitian) :
    minorArray k (matrixRelabel σ H) = relabel σ.toEmbedding (minorArray k H) := by
  funext J
  exact principalMinor_matrixRelabel σ J.val H


/-- Principal minors in a finite corner are precisely the minors indexed by
subsets of the corresponding initial segment of natural labels. -/
theorem sum_corner_principalMinor (N d : ℕ) (H : InfiniteHermitian) :
    (∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      ((corner N H).submatrix (Subtype.val : J → Fin N)
        (Subtype.val : J → Fin N)).det.re) =
    ∑ J ∈ (Finset.range N).powersetCard d, principalMinor J H := by
  have hrange : (Finset.univ : Finset (Fin N)).map Fin.valEmbedding = Finset.range N := by
    ext i
    simp
  rw [← hrange, Finset.powersetCard_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro J hJ
  exact congrArg Complex.re (det_principal_submatrix_map H.val Fin.valEmbedding J)

/-- The exact principal-minor coefficient formula of Section 2.2. -/
theorem principalMinorExpansion : PrincipalMinorExpansion := by
  intro N d H
  unfold coefficient reverseCharacteristic
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors, Complex.re_sum]
  rw [← sum_corner_principalMinor N d H, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hcard : Fintype.card J = d := by
    simpa only [Fintype.card_coe] using (Finset.mem_powersetCard.mp hJ).2
  have hscalar : (-(N : ℂ)⁻¹) ^ d = (((-1 : ℝ) ^ d / (N : ℝ) ^ d : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast,
      neg_pow, inv_pow, div_eq_mul_inv]
  simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.det_smul, hcard, hscalar,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]


/-- A Hermitian corner's elementary eigenvalue statistic equals its sum of
principal minors, with natural labels as in Section 2.2. -/
theorem elementaryOfCorner_eq_sum_principalMinor (N d : ℕ) (H : InfiniteHermitian) :
    elementaryOfCorner N d H =
      ∑ J ∈ (Finset.range N).powersetCard d, principalMinor J H := by
  rw [← sum_corner_principalMinor N d H]
  let D : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun i => ((corner_isHermitian N H).eigenvalues i : ℂ))
  have hchar : (corner N H).charpoly = D.charpoly := by
    rw [(corner_isHermitian N H).charpoly_eq, Matrix.charpoly_diagonal]
    rfl
  have hsum :
      (∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        ((corner N H).submatrix (Subtype.val : J → Fin N)
          (Subtype.val : J → Fin N)).det) =
      ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        (D.submatrix (Subtype.val : J → Fin N) (Subtype.val : J → Fin N)).det := by
    by_cases hd : d ≤ N
    · have h := congrArg (fun p : Polynomial ℂ => p.coeff (N-d)) hchar
      have hd' : d ≤ Fintype.card (Fin N) := by simpa using hd
      have hM := Matrix.charpoly_coeff_eq_sum_minors (corner N H) d hd'
      have hD := Matrix.charpoly_coeff_eq_sum_minors D d hd'
      simp only [Fintype.card_fin] at hM hD
      rw [hM, hD] at h
      exact mul_left_cancel₀
        (pow_ne_zero d (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0))) h
    · have hemp : (Finset.univ : Finset (Fin N)).powersetCard d = ∅ := by
        apply Finset.powersetCard_eq_empty.mpr
        simpa using Nat.lt_of_not_ge hd
      simp only [hemp, Finset.sum_empty]
  have hre := congrArg Complex.re hsum
  rw [Complex.re_sum, Complex.re_sum] at hre
  rw [hre]
  apply Finset.sum_congr rfl
  intro J hJ
  dsimp [D]
  rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
  simp only [Function.comp_apply]
  rw [Finset.prod_coe_sort J (fun i => ((corner_isHermitian N H).eigenvalues i : ℂ))]
  simp only [← Complex.ofReal_prod, Complex.ofReal_re]


/-- Permutation invariant matrix laws give exchangeable principal-minor arrays. -/
theorem isExchangeable_map_minorArray (k : ℕ) {μ : Measure InfiniteHermitian}
    (hμ : IsPermutationInvariant μ) : IsExchangeable (μ.map (minorArray k)) := by
  intro N σ hσ
  rw [Measure.map_map (measurable_relabel σ.toEmbedding) (measurable_minorArray k)]
  have heq : relabel σ.toEmbedding ∘ minorArray k = minorArray k ∘ matrixRelabel σ := by
    funext H
    exact (minorArray_matrixRelabel k σ H).symm
  rw [heq, ← Measure.map_map (measurable_minorArray k) (measurable_matrixRelabel σ),
    hμ N σ hσ]

/-- The principal minor on the first `N` labels is the corner determinant. -/
theorem principalMinor_range (N : ℕ) (H : InfiniteHermitian) :
    principalMinor (Finset.range N) H = (corner N H).det.re := by
  let e : (Finset.range N) ≃ Fin N :=
    { toFun := fun i => ⟨i.val, Finset.mem_range.mp i.property⟩
      invFun := fun i => ⟨i.val, Finset.mem_range.mpr i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact congrArg Complex.re (Matrix.det_submatrix_equiv_self e (corner N H))

/-- The coefficient statistic expressed directly through the corner eigenvalues. -/
theorem coefficient_eq_elementaryOfCorner (N d : ℕ) (H : InfiniteHermitian) :
    coefficient N d H = (-1 : ℝ) ^ d / (N : ℝ) ^ d * elementaryOfCorner N d H := by
  rw [elementaryOfCorner_eq_sum_principalMinor]
  exact principalMinorExpansion N d H

@[fun_prop]
theorem measurable_elementaryOfCorner (N d : ℕ) : Measurable (elementaryOfCorner N d) := by
  change Measurable (fun H => elementaryOfCorner N d H)
  simp_rw [elementaryOfCorner_eq_sum_principalMinor]
  exact Finset.measurable_sum _ fun J _ => measurable_principalMinor J

@[fun_prop]
theorem measurable_scaledElementaryOfCorner (N d : ℕ) :
    Measurable (scaledElementaryOfCorner N d) :=
  measurable_const.mul (measurable_elementaryOfCorner N d)

/-- The matrix statistic is exactly the array statistic for its minor array. -/
theorem scaledElementaryOfCorner_eq_scaledUStatistic {d : ℕ} (hd : 0 < d)
    (N : ℕ) (H : InfiniteHermitian) :
    scaledElementaryOfCorner N d H = scaledUStatistic d N (minorArray d H) := by
  unfold scaledElementaryOfCorner scaledUStatistic subsetSum
  rw [elementaryOfCorner_eq_sum_principalMinor]
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  have hcard : J.card = d := (Finset.mem_powersetCard.mp hJ).2
  unfold coordinate
  rw [dite_eq_left (show 0 < J.card ∧ J.card ≤ d by omega)]
  rfl

end ExchangeableArrays
