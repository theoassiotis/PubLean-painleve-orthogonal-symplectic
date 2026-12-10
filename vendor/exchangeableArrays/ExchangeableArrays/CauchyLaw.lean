module

public import ExchangeableArrays.CauchyRationalMoments
public import CauchyMoments.GeneralizedCauchyEnsemble

/-! Adapters from the checked generalized Cauchy eigenvalue probability law to
the raw integral bounds and rationality statements used in this project. -/

@[expose] public section
noncomputable section
open MeasureTheory CauchyMoments
open scoped BigOperators ENNReal

namespace ExchangeableArrays

theorem squaredVandermonde_eq_eigenvalueVandermonde_sq {N : ℕ} (x : Fin N → ℝ) :
    squaredVandermonde x = eigenvalueVandermonde x ^ 2 := by
  simp only [squaredVandermonde, eigenvalueVandermonde, Matrix.det_vandermonde]

theorem generalizedCauchyEigenvalueDensity_eq_weight_div (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) (x : Fin N → ℝ) :
    generalizedCauchyEigenvalueDensity s N hs x =
      cauchyDensityWeight N s x / generalizedCauchyEigenvalueNormalizer s N hs := by
  rw [generalizedCauchyEigenvalueDensity, cauchyDensityWeight,
    squaredVandermonde_eq_eigenvalueVandermonde_sq]
  simp only [cauchyWeight, add_comm]

@[fun_prop]
theorem measurable_generalizedCauchyEigenvalueDensity (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) : Measurable (generalizedCauchyEigenvalueDensity s N hs) := by
  have heq : generalizedCauchyEigenvalueDensity s N hs =
      fun x => cauchyDensityWeight N s x / generalizedCauchyEigenvalueNormalizer s N hs :=
    funext (generalizedCauchyEigenvalueDensity_eq_weight_div s N hs)
  rw [heq]
  exact (measurable_cauchyDensityWeight N s).div_const _

/-- The checked normalization theorem identifies the normalizer with the
literal labelled Vandermonde mass, without a Gamma-product convention change. -/
theorem generalizedCauchyEigenvalueNormalizer_eq_integral (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) :
    generalizedCauchyEigenvalueNormalizer s N hs =
      ∫ x : Fin N → ℝ, cauchyDensityWeight N s x := by
  have h := integral_generalizedCauchyEigenvalueDensity s N hs
  simp_rw [generalizedCauchyEigenvalueDensity_eq_weight_div] at h
  rw [integral_div] at h
  exact ((div_eq_one_iff_eq (generalizedCauchyEigenvalueNormalizer_pos s N hs).ne').mp h).symm

/-- Expectations under the actual labelled Cauchy law are the raw ratios. -/
theorem integral_generalizedCauchyEigenvalueMeasure_eq_ratio (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) (f : (Fin N → ℝ) → ℝ) :
    (∫ x, f x ∂generalizedCauchyEigenvalueMeasure s N hs) =
      (∫ x : Fin N → ℝ, f x * cauchyDensityWeight N s x) /
        (∫ x : Fin N → ℝ, cauchyDensityWeight N s x) := by
  unfold generalizedCauchyEigenvalueMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_generalizedCauchyEigenvalueDensity s N hs).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (generalizedCauchyEigenvalueDensity_nonneg s N hs _), smul_eq_mul]
  simp_rw [generalizedCauchyEigenvalueDensity_eq_weight_div, div_mul_eq_mul_div, mul_comm]
  rw [integral_div, generalizedCauchyEigenvalueNormalizer_eq_integral]

/-- Integrability under the probability law is equivalent to integrability
against the unnormalized Cauchy weight. -/
theorem integrable_generalizedCauchyEigenvalueMeasure_iff (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) (f : (Fin N → ℝ) → ℝ) :
    Integrable f (generalizedCauchyEigenvalueMeasure s N hs) ↔
      Integrable (fun x : Fin N → ℝ => f x * cauchyDensityWeight N s x) := by
  unfold generalizedCauchyEigenvalueMeasure
  rw [integrable_withDensity_iff
    (measurable_generalizedCauchyEigenvalueDensity s N hs).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (generalizedCauchyEigenvalueDensity_nonneg s N hs _)]
  simp_rw [generalizedCauchyEigenvalueDensity_eq_weight_div, ← mul_div_assoc, div_eq_mul_inv]
  exact integrable_mul_const_iff (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (generalizedCauchyEigenvalueNormalizer_pos s N hs).ne')) _

/-- The determinant/product absolute moment bound for the actual probability law. -/
theorem integrable_abs_prod_rpow_generalizedCauchyEigenvalueMeasure (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ => |∏ i, x i| ^ p)
      (generalizedCauchyEigenvalueMeasure s N hs) :=
  (integrable_generalizedCauchyEigenvalueMeasure_iff s N hs _).mpr
    (integrable_abs_prod_rpow_cauchyDensityWeight N hp0 hp)

/-- Joint elementary-product moments under the actual probability law. -/
theorem integrable_elementaryProduct_generalizedCauchyEigenvalueMeasure {ι : Type*} [Fintype ι]
    (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) (n r : ι → ℕ)
    (hR : ((∑ j, r j : ℕ) : ℝ) < 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ => ∏ j, rowElementary x (n j) ^ r j)
      (generalizedCauchyEigenvalueMeasure s N hs) :=
  (integrable_generalizedCauchyEigenvalueMeasure_iff s N hs _).mpr
    (integrable_elementaryProduct_cauchyDensityWeight N n r hR)

/-- Rationality for joint elementary expectations under the checked labelled
Cauchy probability law, on the full strict (possibly odd) moment domain. -/
theorem generalizedCauchyElementaryProductExpectation_rational {ι : Type*} [Fintype ι]
    (N : ℕ) (n r : ι → ℕ) :
    ∃ U W : Polynomial ℝ, ∀ (s : ℝ) (hs : (-1 / 2 : ℝ) < s),
      ((∑ j, r j : ℕ) : ℝ) < 2 * s + 1 → W.eval s ≠ 0 ∧
      (∫ x : Fin N → ℝ, (∏ j, rowElementary x (n j) ^ r j)
        ∂generalizedCauchyEigenvalueMeasure s N hs) = U.eval s / W.eval s := by
  obtain ⟨U, W, hUW⟩ := cauchyElementaryProductExpectation_rational N n r
  refine ⟨U, W, fun s hs hR => ?_⟩
  obtain ⟨hW, hEq⟩ := hUW s hR
  exact ⟨hW, (integral_generalizedCauchyEigenvalueMeasure_eq_ratio s N hs _).trans hEq⟩


/-- The positive-order determinant moments also provide the corresponding Lᵖ fact. -/
theorem memLp_prod_generalizedCauchyEigenvalueMeasure (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) {p : ℝ} (hp0 : 0 < p) (hp : p < 2 * s + 1) :
    MemLp (fun x : Fin N → ℝ => ∏ i, x i) (ENNReal.ofReal p)
      (generalizedCauchyEigenvalueMeasure s N hs) := by
  have hf : AEStronglyMeasurable (fun x : Fin N → ℝ => ∏ i, x i)
      (generalizedCauchyEigenvalueMeasure s N hs) := (by fun_prop : Measurable
        (fun x : Fin N → ℝ => ∏ i, x i)).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hf (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
    integrable_abs_prod_rpow_generalizedCauchyEigenvalueMeasure s N hs hp0.le hp

/-- Arbitrary coordinate-degree-bounded polynomial observables are integrable
under the actual labelled probability law. -/
theorem integrable_polynomial_generalizedCauchyEigenvalueMeasure (s : ℝ) (N R : ℕ)
    (hs : (-1 / 2 : ℝ) < s) (P : MvPolynomial (Fin N) ℝ)
    (hP : ∀ i, P.degreeOf i ≤ R) (hR : (R : ℝ) < 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ => MvPolynomial.eval x P)
      (generalizedCauchyEigenvalueMeasure s N hs) :=
  (integrable_generalizedCauchyEigenvalueMeasure_iff s N hs _).mpr
    (integrable_polynomial_cauchyDensityWeight N R P hP hR)

/-- The generic polynomial rationality theorem for the actual Cauchy measure. -/
theorem generalizedCauchyPolynomialExpectation_rational (N R : ℕ)
    (P : MvPolynomial (Fin N) ℝ) (hP : ∀ i, P.degreeOf i ≤ R) :
    ∃ U W : Polynomial ℝ, ∀ (s : ℝ) (hs : (-1 / 2 : ℝ) < s),
      (R : ℝ) < 2 * s + 1 → W.eval s ≠ 0 ∧
      (∫ x : Fin N → ℝ, MvPolynomial.eval x P
        ∂generalizedCauchyEigenvalueMeasure s N hs) = U.eval s / W.eval s := by
  obtain ⟨U, W, hUW⟩ := cauchyPolynomialExpectation_rational N R P hP
  refine ⟨U, W, fun s hs hR => ?_⟩
  obtain ⟨hW, hEq⟩ := hUW s hR
  exact ⟨hW, (integral_generalizedCauchyEigenvalueMeasure_eq_ratio s N hs _).trans hEq⟩

end ExchangeableArrays
