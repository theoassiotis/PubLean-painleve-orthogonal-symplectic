module

public import SineBetaBKT.SelbergContourKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

lemma betaExponent_bounds {m : ℕ} (hm : 0 < m) : -1 ≤ betaExponent m ∧ betaExponent m ≤ 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos := (one_div_pos.mpr hm').le
  have hle : 1/(m : ℝ) ≤ 1 := (div_le_one hm').mpr hm1
  unfold betaExponent
  constructor <;> linarith

lemma differenceExponent_bounds {m : ℕ} (hm : 0 < m) :
    0 ≤ differenceExponent m ∧ differenceExponent m ≤ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold differenceExponent
  constructor
  · positivity
  · apply (div_le_iff₀ hm').mpr
    linarith

/-- A negative power loses at most a factor two under the uniform endpoint
separation supplied by the contour. -/
lemma endpoint_rpow_le {a t v : ℝ} (ha : -1 ≤ a) (ha0 : a ≤ 0)
    (ht : 0 < t) (hv : t/2 ≤ v) : v^a ≤ 2*t^a := by
  have hc : (1/2 : ℝ)^a ≤ 2 := by
    have hh := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ)<1/2)
      (by norm_num : (1/2 : ℝ)≤1) ha
    norm_num at hh ⊢
    exact hh
  calc
    _ ≤ (t/2)^a := Real.rpow_le_rpow_of_nonpos (half_pos ht) hv ha0
    _ = t^a*(1/2 : ℝ)^a := by
      rw [show t/2=t*(1/2) by ring, Real.mul_rpow ht.le (by norm_num)]
    _ ≤ t^a*2 := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg ht.le _)
    _ = _ := by ring

lemma norm_contourEndpointFactor_le {m : ℕ} (hm : 0 < m) {s t : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Ioo 0 1) :
    ‖contourEndpointFactor m s t‖ ≤ 4*betaFactor m t := by
  obtain ⟨ha, ha0⟩ := betaExponent_bounds hm
  obtain ⟨hl, hr⟩ := contourEndpoint_lower hs (Ioo_subset_Icc_self ht)
  have hleft := endpoint_rpow_le ha ha0 ht.1 hl
  have hright := endpoint_rpow_le ha ha0 (sub_pos.mpr ht.2) hr
  rw [contourEndpointFactor, norm_mul, Complex.norm_cpow_real, Complex.norm_cpow_real]
  calc
    _ ≤ (2*t^betaExponent m)*(2*(1-t)^betaExponent m) :=
      mul_le_mul hleft hright (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _))
    _ = 4*betaFactor m t := by
      rw [betaFactor, Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le)]
      ring

lemma norm_contourPoint_le {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    ‖contourPoint s t‖ ≤ 2 := by
  obtain ⟨hr, hi⟩ := contourPoint_bounds hs ht
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg hr.1, abs_of_nonneg hi.1]
  linarith [hr.2, hi.2]

lemma norm_gap_le {s t u : ℝ} (hs : s ∈ Icc 0 1)
    (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1) : ‖gap s t u‖ ≤ 4 := by
  have hmax : max t u ∈ Icc 0 1 := ⟨ht.1.trans (le_max_left _ _), max_le ht.2 hu.2⟩
  have hmin : min t u ∈ Icc 0 1 := ⟨le_min ht.1 hu.1, (min_le_left _ _).trans ht.2⟩
  exact (norm_sub_le _ _).trans (by
    linarith [norm_contourPoint_le hs hmax, norm_contourPoint_le hs hmin])

lemma norm_contourGapFactor_le {m : ℕ} (hm : 0 < m) {s t u : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    ‖contourGapFactor m s t u‖ ≤ 16 := by
  obtain ⟨hg0, hg2⟩ := differenceExponent_bounds hm
  rw [contourGapFactor, Complex.norm_cpow_real]
  calc
    _ ≤ (4 : ℝ)^differenceExponent m := Real.rpow_le_rpow (norm_nonneg _) (norm_gap_le hs ht hu) hg0
    _ ≤ (4 : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hg2
    _ = 16 := by norm_num

lemma norm_contourPhase_le {m : ℕ} {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : ℝ) {t : EvenCoordinates m} (ht : t ∈ openUnitCube m) :
    ‖Complex.exp (Complex.I*(x : ℂ)*((∑ j, contourPoint s (t j))-(m : ℂ)))‖ ≤
      Real.exp (|x| *(2*m)) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have him0 : 0 ≤ ∑ j, (contourPoint s (t j)).im :=
    Finset.sum_nonneg (fun j _ => (contourPoint_bounds hs
      (Ioo_subset_Icc_self (mem_openUnitCube.mp ht j))).2.1)
  have him1 : (∑ j, (contourPoint s (t j)).im) ≤ (2*m : ℕ) := by
    calc
      _ ≤ ∑ _j : Fin (2*m), (1 : ℝ) := Finset.sum_le_sum (fun j _ =>
        (contourPoint_bounds hs (Ioo_subset_Icc_self (mem_openUnitCube.mp ht j))).2.2)
      _ = _ := by simp
  have hmul := mul_le_mul_of_nonneg_left him1 (abs_nonneg x)
  have hx : -x ≤ |x| := neg_le_abs x
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.im_sum, Complex.natCast_im,
    zero_mul, one_mul, mul_zero, zero_sub, sub_zero, zero_add] at *
  push_cast at hmul
  nlinarith [mul_le_mul_of_nonneg_right hx him0]

/-- A uniform bound on the nonsingular factors of the contour weight. -/
def contourWeightBound (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (|x| * (2*m))*4^(2*m)*16^((orderedPairs (2*m)).card)

def contourIntegrandBound (m : ℕ) (x : ℝ) : ℝ := contourWeightBound m x*3^(2*m)

lemma contourWeightBound_nonneg (m : ℕ) (x : ℝ) : 0 ≤ contourWeightBound m x := by
  unfold contourWeightBound
  positivity

lemma contourIntegrandBound_nonneg (m : ℕ) (x : ℝ) : 0 ≤ contourIntegrandBound m x :=
  mul_nonneg (contourWeightBound_nonneg m x) (by positivity)

lemma norm_contourEndpointProduct_le {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : s ∈ Icc 0 1) {t : EvenCoordinates m} (ht : t ∈ openUnitCube m) :
    ‖∏ j, contourEndpointFactor m s (t j)‖ ≤ 4^(2*m)*betaProduct m t := by
  rw [norm_prod]
  calc
    _ ≤ ∏ j, 4*betaFactor m (t j) := Finset.prod_le_prod₀
      (fun j _ => norm_nonneg _) (fun j _ => norm_contourEndpointFactor_le hm hs (mem_openUnitCube.mp ht j))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [betaProduct]

lemma norm_contourGapProduct_le {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : s ∈ Icc 0 1) {t : EvenCoordinates m} (ht : t ∈ openUnitCube m) :
    ‖∏ p ∈ orderedPairs (2*m), contourGapFactor m s (t p.1) (t p.2)‖ ≤
      16^((orderedPairs (2*m)).card) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _p ∈ orderedPairs (2*m), (16 : ℝ) := Finset.prod_le_prod₀
      (fun p _ => norm_nonneg _) (fun p _ => norm_contourGapFactor_le hm hs
        (Ioo_subset_Icc_self (mem_openUnitCube.mp ht p.1))
        (Ioo_subset_Icc_self (mem_openUnitCube.mp ht p.2)))
    _ = _ := by simp

lemma norm_contourTangentProduct_le {m : ℕ} {s : ℝ} (hs : s ∈ Icc 0 1)
    (t : EvenCoordinates m) : ‖∏ j, contourTangent s (t j)‖ ≤ 3^(2*m) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _j : Fin (2*m), (3 : ℝ) := Finset.prod_le_prod₀
      (fun j _ => norm_nonneg _) (fun j _ => contourTangent_bound hs (t j))
    _ = _ := by simp

lemma norm_contourWeight_le {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : ℝ) {t : EvenCoordinates m} (ht : t ∈ openUnitCube m) :
    ‖contourWeight m s x t‖ ≤ contourWeightBound m x*betaProduct m t := by
  rw [contourWeight, norm_mul, norm_mul]
  calc
    _ ≤ (Real.exp (|x| * (2*m))*(4^(2*m)*betaProduct m t))*
        (16^((orderedPairs (2*m)).card)) :=
      mul_le_mul (mul_le_mul (norm_contourPhase_le hs x ht)
        (norm_contourEndpointProduct_le hm hs ht) (norm_nonneg _) (Real.exp_pos _).le)
        (norm_contourGapProduct_le hm hs ht) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (betaProduct_nonneg_of_mem ht)))
    _ = _ := by unfold contourWeightBound; ring

lemma norm_contourIntegrand_le {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : ℝ) {t : EvenCoordinates m} (ht : t ∈ openUnitCube m) :
    ‖contourIntegrand m s x t‖ ≤ contourIntegrandBound m x*betaProduct m t := by
  rw [contourIntegrand, norm_mul]
  calc
    _ ≤ (contourWeightBound m x*betaProduct m t)*3^(2*m) :=
      mul_le_mul (norm_contourWeight_le hm hs x ht) (norm_contourTangentProduct_le hs t)
        (norm_nonneg _) (mul_nonneg (contourWeightBound_nonneg m x) (betaProduct_nonneg_of_mem ht))
    _ = _ := by unfold contourIntegrandBound; ring

lemma measurable_contourIntegrand (m : ℕ) (s x : ℝ) : Measurable (contourIntegrand m s x) := by
  have hrect : Measurable rectangle := continuous_rectangle.measurable
  have hslope : Measurable rectangleSlope := by
    unfold rectangleSlope
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const)
  unfold contourIntegrand contourWeight contourEndpointFactor contourGapFactor gap
    contourPoint contourTangent
  fun_prop

lemma integrableOn_contourIntegrand {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : s ∈ Icc 0 1) (x : ℝ) :
    IntegrableOn (contourIntegrand m s x) (openUnitCube m) (productVolume m) := by
  apply ((integrableOn_betaProduct hm).const_mul (contourIntegrandBound m x)).mono'
    (measurable_contourIntegrand m s x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (isOpen_openUnitCube m).measurableSet] with t ht
  exact norm_contourIntegrand_le hm hs x ht

/-- One integrable majorant controls the actual contour integrand through the
entire closed homotopy, including its terminal rectangular contour. -/
theorem exists_uniform_integrable_contourIntegrand_bound {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      IntegrableOn (fun t => C*betaProduct m t) (openUnitCube m) (productVolume m) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ openUnitCube m,
        ‖contourIntegrand m s x t‖ ≤ C*betaProduct m t := by
  refine ⟨contourIntegrandBound m x, contourIntegrandBound_nonneg m x,
    (integrableOn_betaProduct hm).const_mul _, ?_⟩
  intro s hs t ht
  exact norm_contourIntegrand_le hm hs x ht

end SineBetaBKT.Selberg.Contour
