module
public import PainleveOrthogonalSymplectic.BesselOuterExpansion
public import PainleveOrthogonalSymplectic.BesselAdjacentExpansion
import Mathlib.Tactic

/-! Assembly of scalar sector bounds through the exact principal branches. -/
open scoped Topology
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

private theorem sqrt_re_cos (ξ : ℂ) :
    (ξ^(1/2:ℂ)).re = ‖ξ^(1/2:ℂ)‖*Real.cos (ξ.arg/2) := by
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.cpow_ofReal_re,Complex.norm_cpow_real]
  congr 2
  ring

/-- The central ξ sector maps to the closed right scalar sector. -/
theorem besselSqrt_re_central {ξ : ℂ} (hξ : |ξ.arg| ≤ 2*Real.pi/3) :
    ‖ξ^(1/2:ℂ)‖/2 ≤ (ξ^(1/2:ℂ)).re := by
  have hθ : |ξ.arg/2| ≤ Real.pi/3 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (ξ.arg/2))
    (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi) hθ
  rw [Real.cos_pi_div_three,Real.cos_abs] at hc
  rw [sqrt_re_cos]
  nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (ξ^(1/2:ℂ)))]

/-- Rotating the outer principal square root stays in the scalar K sector. -/
theorem besselNegSqrt_re_outer {ξ : ℂ} (hξ : 2*Real.pi/3 ≤ |ξ.arg|) :
    -‖-(ξ^(1/2:ℂ))‖/2 ≤ (-(ξ^(1/2:ℂ))).re := by
  have hθ : Real.pi/3 ≤ |ξ.arg/2| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hθπ : |ξ.arg/2| ≤ Real.pi := abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg ξ,Real.pi_pos],by linarith [Complex.arg_le_pi ξ,Real.pi_pos]⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ Real.pi/3) hθπ hθ
  rw [Real.cos_abs,Real.cos_pi_div_three] at hc
  simp only [norm_neg,Complex.neg_re]
  rw [sqrt_re_cos]
  nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (ξ^(1/2:ℂ)))]

/-- The principal square root itself always lies in the scalar K sector. -/
theorem besselSqrt_re_Ksector (ξ : ℂ) : -‖ξ^(1/2:ℂ)‖/2 ≤ (ξ^(1/2:ℂ)).re := by
  have hh : 0 ≤ (ξ^(1/2:ℂ)).re := by
    rw [show (1/2:ℂ) = (2⁻¹:ℂ) by norm_num,Complex.cpow_inv_two_re]
    positivity
  linarith [norm_nonneg (ξ^(1/2:ℂ))]

/-- Off the lateral rays the rotated square root lies in the open K sector. -/
theorem besselNegSqrt_re_outer_strict {ξ : ℂ} (hξ₀ : ξ ≠ 0) (hξ : 2*Real.pi/3 < |ξ.arg|) :
    -‖-(ξ^(1/2:ℂ))‖/2 < (-(ξ^(1/2:ℂ))).re := by
  have hθ : Real.pi/3 < |ξ.arg/2| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hθπ : |ξ.arg/2| ≤ Real.pi := abs_le.mpr
    ⟨by linarith [Complex.neg_pi_lt_arg ξ, Real.pi_pos], by linarith [Complex.arg_le_pi ξ, Real.pi_pos]⟩
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ Real.pi/3) hθπ hθ
  rw [Real.cos_abs, Real.cos_pi_div_three] at hc
  have hn : 0 < ‖ξ^(1/2:ℂ)‖ := norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hξ₀))
  simp only [norm_neg, Complex.neg_re]
  rw [sqrt_re_cos]
  nlinarith [mul_lt_mul_of_pos_left hc hn]

theorem besselSqrt_re_Ksector_strict {ξ : ℂ} (hξ : ξ ≠ 0) :
    -‖ξ^(1/2:ℂ)‖/2 < (ξ^(1/2:ℂ)).re := by
  have hh : 0 ≤ (ξ^(1/2:ℂ)).re := by
    rw [show (1/2:ℂ) = (2⁻¹:ℂ) by norm_num,Complex.cpow_inv_two_re]
    positivity
  have hn : 0 < ‖ξ^(1/2:ℂ)‖ := norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hξ))
  linarith

/-- In the central sector no shear remains in the growing column. -/
theorem besselNormalizedGrowing_eq_IArgument_central (a : ℝ) {ξ : ℂ}
    (hξ : |ξ.arg| ≤ 2*Real.pi/3) :
    besselNormalizedGrowing a ξ = besselNormalizedIArgument a (ξ^(1/2:ℂ)) := by
  have hh := abs_le.mp hξ
  have hu : ¬ 2*Real.pi/3 < ξ.arg := not_lt.mpr hh.2
  have hl : ¬ ξ.arg < -2*Real.pi/3 := by linarith [hh.1]
  unfold besselNormalizedGrowing besselNormalizedIArgument
  simp only [besselSectorShear,ite_eq_right hu,ite_eq_right hl,zero_mul,add_zero,besselSqrt_sqrt_eq_quarter]

/-- The same central-sector identity for the normalized argument derivative. -/
theorem besselNormalizedGrowingDeriv_eq_IArgument_central (a : ℝ) {ξ : ℂ}
    (hξ : |ξ.arg| ≤ 2*Real.pi/3) :
    besselNormalizedGrowingDeriv a ξ = besselNormalizedIDerivArgument a (ξ^(1/2:ℂ)) := by
  have hh := abs_le.mp hξ
  have hu : ¬ 2*Real.pi/3 < ξ.arg := not_lt.mpr hh.2
  have hl : ¬ ξ.arg < -2*Real.pi/3 := by linarith [hh.1]
  unfold besselNormalizedGrowingDeriv besselNormalizedIDerivArgument
  simp only [besselSectorShear,ite_eq_right hu,ite_eq_right hl,zero_mul,add_zero,besselSqrt_sqrt_eq_quarter]

/-- Exact conditional adapter from the four ordinary scalar sector estimates.
The only hypotheses are the normalized scalar bounds, with their common positive threshold and constant. -/
theorem besselScalarUniformExpansion_of_sector_bounds {a R C : ℝ} (ha : -1 < a)
    (hR : 0 < R) (hC : 0 < C)
    (hI : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖/2 ≤ w.re →
      ‖besselNormalizedIArgument a w-besselHankelPolynomial a (-w⁻¹)‖ ≤ C*‖w⁻¹‖^5)
    (hId : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖/2 ≤ w.re →
      ‖besselNormalizedIDerivArgument a w-besselHankelDerivativePolynomial a (-w⁻¹)‖ ≤ C*‖w⁻¹‖^5)
    (hK : ∀ w : ℂ, R ≤ ‖w‖ → -‖w‖/2 < w.re →
      ‖besselNormalizedKArgument a w-besselHankelPolynomial a w⁻¹‖ ≤ C*‖w⁻¹‖^5)
    (hKd : ∀ w : ℂ, R ≤ ‖w‖ → -‖w‖/2 < w.re →
      ‖besselNormalizedNegKDerivArgument a w-besselHankelDerivativePolynomial a w⁻¹‖ ≤ C*‖w⁻¹‖^5) :
    BesselScalarUniformExpansion a := by
  refine ⟨R^2,C,pow_pos hR 2,hC,?_⟩
  intro ξ hξ hlarge
  let w := ξ^(1/2:ℂ)
  have hw2 : w^2 = ξ := by dsimp [w]; rw [← Complex.cpow_nat_mul]; norm_num
  have hnw : ‖w‖^2 = ‖ξ‖ := by rw [← norm_pow,hw2]
  have hwR : R ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  have hnR : R ≤ ‖-w‖ := by simpa only [norm_neg] using hwR
  have hG : ‖besselNormalizedGrowing a ξ-besselHankelPolynomial a (-w⁻¹)‖ ≤ C*‖w⁻¹‖^5 ∧
      ‖besselNormalizedGrowingDeriv a ξ-besselHankelDerivativePolynomial a (-w⁻¹)‖ ≤ C*‖w⁻¹‖^5 := by
    by_cases hu : 2*Real.pi/3 < ξ.arg
    · have hgeo := besselNegSqrt_re_outer_strict hξ.1 (hu.trans_le (le_abs_self _))
      rw [besselNormalizedGrowing_eq_KArgument_upper ha hu,besselNormalizedGrowingDeriv_eq_KArgument_upper ha hu]
      simpa only [w,inv_neg,norm_neg] using And.intro (hK (-w) hnR hgeo) (hKd (-w) hnR hgeo)
    · by_cases hl : ξ.arg < -2*Real.pi/3
      · have habs : 2*Real.pi/3 < |ξ.arg| := by linarith [neg_abs_le ξ.arg]
        have hgeo := besselNegSqrt_re_outer_strict hξ.1 habs
        rw [besselNormalizedGrowing_eq_KArgument_lower ha hl,besselNormalizedGrowingDeriv_eq_KArgument_lower ha hl]
        simpa only [w,inv_neg,norm_neg] using And.intro (hK (-w) hnR hgeo) (hKd (-w) hnR hgeo)
      · have hc : |ξ.arg| ≤ 2*Real.pi/3 := abs_le.mpr ⟨by linarith,le_of_not_gt hu⟩
        rw [besselNormalizedGrowing_eq_IArgument_central a hc,besselNormalizedGrowingDeriv_eq_IArgument_central a hc]
        exact ⟨hI w hwR (besselSqrt_re_central hc),hId w hwR (besselSqrt_re_central hc)⟩
  have hk := hK w hwR (besselSqrt_re_Ksector_strict hξ.1)
  have hkd := hKd w hwR (besselSqrt_re_Ksector_strict hξ.1)
  dsimp only
  exact ⟨hG.1,by simpa only [besselNormalizedDecaying_eq_KArgument] using hk,hG.2,
    by simpa only [besselNormalizedDecayingDeriv_eq_KArgument] using hkd⟩

end PainleveOrthogonalSymplectic
