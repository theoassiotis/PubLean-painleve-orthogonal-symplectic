module

public import SineBetaBKT.SelbergContourBoundsIntegrand
public import SineBetaBKT.EndpointContourDamping

/-! The horizontal connector of the terminal rectangle has height one.
Its actual complex integral is exponentially damped, with the zero-frequency
integrand supplying the same nonoscillatory factors and an integrable majorant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter MeasureTheory Asymptotics
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

def rectangleConnector (m : ℕ) : Set (EvenCoordinates m) :=
  openUnitCube m ∩ {t | ∃ j, t j ∈ Ioo (1/3 : ℝ) (2/3)}

def connectorIntegral (m : ℕ) (x : ℝ) : ℂ :=
  ∫ t in rectangleConnector m, contourIntegrand m 1 x t ∂productVolume m

theorem isOpen_rectangleConnector (m : ℕ) : IsOpen (rectangleConnector m) := by
  apply (isOpen_openUnitCube m).inter
  have he : {t : EvenCoordinates m | ∃ j, t j ∈ Ioo (1/3 : ℝ) (2/3)} =
      ⋃ j : Fin (2*m), {t : EvenCoordinates m | t j ∈ Ioo (1/3 : ℝ) (2/3)} := by
    ext t
    simp
  rw [he]
  exact isOpen_iUnion fun j => isOpen_Ioo.preimage (continuous_apply j)

/-- The centered oscillatory phase has no imaginary contribution from its
real centering constant. One connector coordinate contributes exactly one. -/
theorem connector_height {m : ℕ} {t : EvenCoordinates m}
    (ht : t ∈ rectangleConnector m) :
    1 ≤ ((∑ j, contourPoint 1 (t j))-(m : ℂ)).im := by
  obtain ⟨hc,j,hj⟩ := ht
  have hnonneg (i : Fin (2*m)) : 0 ≤ (contourPoint 1 (t i)).im :=
    (contourPoint_bounds (by norm_num : (1 : ℝ) ∈ Icc 0 1)
      (Ioo_subset_Icc_self (mem_openUnitCube.mp hc i))).2.1
  have hheight : (contourPoint 1 (t j)).im = 1 := by
    rw [contourPoint_one, rectangle_middle hj.1.le hj.2.le]
    simp
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Fin (2*m) => (contourPoint 1 (t i)).im)
    (fun i _ => hnonneg i) (Finset.mem_univ j)
  simpa only [hheight, Complex.sub_im, Complex.im_sum, Complex.natCast_im, sub_zero] using h

/-- Exact factorization at zero frequency preserves every endpoint, gap,
and tangent factor of the actual contour integrand. -/
theorem contourIntegrand_eq_phase_mul_zero (m : ℕ) (s x : ℝ) (t : EvenCoordinates m) :
    contourIntegrand m s x t =
      Complex.exp (Complex.I*(x : ℂ)*((∑ j, contourPoint s (t j))-(m : ℂ))) *
        contourIntegrand m s 0 t := by
  simp only [contourIntegrand, contourWeight, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, one_mul]
  ring

theorem norm_contourIntegrand_eq_phase_mul_zero (m : ℕ) (s x : ℝ)
    (t : EvenCoordinates m) :
    ‖contourIntegrand m s x t‖ =
      Real.exp (-x*(∑ j, (contourPoint s (t j)).im)) * ‖contourIntegrand m s 0 t‖ := by
  rw [contourIntegrand_eq_phase_mul_zero, norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

/-- The zero-frequency majorant gives an explicit exponentially damped
bound on the connector, uniform for all nonnegative frequencies. -/
theorem norm_connectorIntegrand_le {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x)
    {t : EvenCoordinates m} (ht : t ∈ rectangleConnector m) :
    ‖contourIntegrand m 1 x t‖ ≤
      Real.exp (-x) * (contourIntegrandBound m 0 * betaProduct m t) := by
  rw [norm_contourIntegrand_eq_phase_mul_zero]
  have hh := connector_height ht
  simp only [Complex.sub_im, Complex.im_sum, Complex.natCast_im, sub_zero] at hh
  have he : Real.exp (-x*(∑ j, (contourPoint 1 (t j)).im)) ≤ Real.exp (-x) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hh hx]
  exact mul_le_mul he
    (norm_contourIntegrand_le hm (by norm_num : (1 : ℝ) ∈ Icc 0 1) 0 ht.1)
    (norm_nonneg _) (Real.exp_pos _).le

theorem integrableOn_connectorIntegrand {m : ℕ} (hm : 0 < m) (x : ℝ) :
    IntegrableOn (contourIntegrand m 1 x) (rectangleConnector m) (productVolume m) :=
  (integrableOn_contourIntegrand hm (by norm_num : (1 : ℝ) ∈ Icc 0 1) x).mono_set
    inter_subset_left

/-- Damping of the actual complex connector integral; the constant is the
finite absolute integral of its zero-frequency amplitude. -/
theorem connectorIntegral_norm_le {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    ‖connectorIntegral m x‖ ≤ Real.exp (-x) *
      ∫ t in rectangleConnector m, ‖contourIntegrand m 1 0 t‖ ∂productVolume m := by
  have h := Corners.dampedIntegral_norm_le
    (μ := (productVolume m).restrict (rectangleConnector m))
    (fun t => (∑ j, contourPoint 1 (t j))-(m : ℂ)) (contourIntegrand m 1 0)
    (integrableOn_connectorIntegrand hm 0) (R := 1) hx
    ((ae_restrict_mem (isOpen_rectangleConnector m).measurableSet).mono fun _ ht => connector_height ht)
  simpa only [one_mul, ← contourIntegrand_eq_phase_mul_zero, connectorIntegral] using h

/-- The damping constant can be expressed using the existing beta-product
majorant at zero frequency, with no frequency-dependent coefficient. -/
theorem connectorIntegral_norm_le_beta {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    ‖connectorIntegral m x‖ ≤ Real.exp (-x) * contourIntegrandBound m 0 *
      ∫ t in rectangleConnector m, betaProduct m t ∂productVolume m := by
  have hβ : IntegrableOn (betaProduct m) (rectangleConnector m) (productVolume m) :=
    (integrableOn_betaProduct hm).mono_set inter_subset_left
  have hnorm : (∫ t in rectangleConnector m, ‖contourIntegrand m 1 0 t‖ ∂productVolume m) ≤
      contourIntegrandBound m 0 * ∫ t in rectangleConnector m, betaProduct m t ∂productVolume m := by
    rw [← integral_const_mul]
    apply integral_mono_ae (integrableOn_connectorIntegrand hm 0).norm (hβ.const_mul _)
    filter_upwards [ae_restrict_mem (isOpen_rectangleConnector m).measurableSet] with t ht
    exact norm_contourIntegrand_le hm (by norm_num : (1 : ℝ) ∈ Icc 0 1) 0 ht.1
  exact (connectorIntegral_norm_le hm hx).trans
    ((mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le).trans_eq (by ring))

/-- The complete Forrester polynomial normalization still leaves the
connector negligible against every real power-law envelope. -/
theorem connectorIntegral_weighted_isLittleO {m : ℕ} (hm : 0 < m) (p : ℝ) :
    (fun x : ℝ => (x : ℂ)^(2*m)*connectorIntegral m x)
      =o[atTop] (fun x : ℝ => x^(-p)) := by
  have h := Corners.dampedIntegral_weighted_isLittleO
    (μ := (productVolume m).restrict (rectangleConnector m))
    (fun t => (∑ j, contourPoint 1 (t j))-(m : ℂ)) (contourIntegrand m 1 0)
    (integrableOn_connectorIntegrand hm 0) (R := 1) (by norm_num)
    ((ae_restrict_mem (isOpen_rectangleConnector m).measurableSet).mono fun _ ht => connector_height ht)
    ((2*m : ℕ) : ℝ) p
  simpa only [← contourIntegrand_eq_phase_mul_zero, connectorIntegral,
    Real.rpow_natCast, Complex.real_smul, Complex.ofReal_pow] using h

theorem connectorIntegral_profile_isLittleO {m : ℕ} (hm : 0 < m) :
    (fun x : ℝ => (x : ℂ)^(2*m)*connectorIntegral m x)
      =o[atTop] (fun x : ℝ => x^(-(2/(m : ℝ)))) :=
  connectorIntegral_weighted_isLittleO hm (2/(m : ℝ))

theorem connectorIntegral_weighted_re_isLittleO {m : ℕ} (hm : 0 < m) (p : ℝ) :
    (fun x : ℝ => x^(2*m)*(connectorIntegral m x).re)
      =o[atTop] (fun x : ℝ => x^(-p)) := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [(connectorIntegral_weighted_isLittleO hm p).bound hc] with x hx
  have hre : ((x : ℂ)^(2*m)*connectorIntegral m x).re =
      x^(2*m)*(connectorIntegral m x).re := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Real.norm_eq_abs, ← hre]
  exact (Complex.abs_re_le_norm _).trans hx

theorem connectorIntegral_profile_re_isLittleO {m : ℕ} (hm : 0 < m) :
    (fun x : ℝ => x^(2*m)*(connectorIntegral m x).re)
      =o[atTop] (fun x : ℝ => x^(-(2/(m : ℝ)))) :=
  connectorIntegral_weighted_re_isLittleO hm (2/(m : ℝ))

end SineBetaBKT.Selberg.Contour
