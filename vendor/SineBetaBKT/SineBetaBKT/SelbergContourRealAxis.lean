module

public import SineBetaBKT.SelbergContourKernel

/-! At the real endpoint the contour integral is the normalized
centered Selberg profile before its overall normalization. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory Finset
open scoped BigOperators

namespace SineBetaBKT.Selberg.Contour

private theorem gap_zero (t u : ℝ) : gap 0 t u = (|t-u|:ℝ) := by
  rw [gap, contourPoint_zero, contourPoint_zero, ← Complex.ofReal_sub, Complex.ofReal_inj]
  rcases le_total t u with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem contourEndpointFactor_zero {m : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    contourEndpointFactor m 0 t = (betaFactor m t:ℂ) := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
  rw [contourEndpointFactor, contourPoint_zero, betaFactor, Real.mul_rpow ht.1.le ht',
    Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow ht',
    Complex.ofReal_sub, Complex.ofReal_one]

private theorem contourGapFactor_zero (m : ℕ) (t u : ℝ) :
    contourGapFactor m 0 t u = ((|t-u| ^ differenceExponent m : ℝ):ℂ) := by
  rw [contourGapFactor, gap_zero, Complex.ofReal_cpow (abs_nonneg _)]

private theorem contourIntegrand_zero (m : ℕ) (x : ℝ) {t : EvenCoordinates m}
    (ht : t ∈ openUnitCube m) :
    contourIntegrand m 0 x t =
      Complex.exp (Complex.I * (x:ℂ) * ((∑ j, t j : ℝ):ℂ) - Complex.I * (m:ℂ) * (x:ℂ)) *
        (evenWeight m t : ℂ) := by
  simp only [contourIntegrand, contourWeight, contourTangent_zero, Finset.prod_const_one, mul_one,
    contourPoint_zero, contourGapFactor_zero, ← Complex.ofReal_sum, ← Complex.ofReal_prod,
    evenWeight, Set.indicator_of_mem ht, Complex.ofReal_mul, betaProduct, differenceProduct]
  have hphase : Complex.I*(x:ℂ)*(((∑ j, t j : ℝ):ℂ)-(m:ℂ)) =
      Complex.I*(x:ℂ)*((∑ j, t j : ℝ):ℂ) - Complex.I*(m:ℂ)*(x:ℂ) := by ring
  rw [hphase, mul_assoc]
  congr 2
  · rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    exact contourEndpointFactor_zero (mem_openUnitCube.mp ht j)
  · unfold orderedPairs
    simp only [Finset.prod_filter]
    rw [← Finset.univ_product_univ, Finset.prod_product]

theorem contourIntegral_zero {m : ℕ} (hm : 0 < m) (x : ℝ) :
    contourIntegral m 0 x = (normalization m:ℂ) * centeredFourier m x := by
  let c : ℂ := Complex.exp (-Complex.I*(m:ℂ)*(x:ℂ))
  have hZ : (normalization m:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (normalization_pos hm).ne'
  have hnorm :
      (normalization m:ℂ)*centeredFourier m x = c*fourierNumerator m x := by
    rw [centeredFourier]
    change (normalization m:ℂ)*(c*(fourierNumerator m x/(normalization m:ℂ))) = _
    field_simp
  rw [hnorm, fourierNumerator, ← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply setIntegral_congr_fun (isOpen_openUnitCube m).measurableSet
    intro t ht
    rw [contourIntegrand_zero m x ht, sub_eq_add_neg, Complex.exp_add]
    simp only [c, neg_mul]
    ring
  · intro t ht
    simp [evenWeight, ht]

end SineBetaBKT.Selberg.Contour
