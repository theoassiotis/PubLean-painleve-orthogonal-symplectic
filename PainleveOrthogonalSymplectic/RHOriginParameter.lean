module

public import PainleveOrthogonalSymplectic.RHOriginCauchy
public import PainleveOrthogonalSymplectic.MomentMajorants
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Derivatives in the time parameter of the scalar origin integral in RHP 2.1. -/

open Filter MeasureTheory Set
open scoped Classical Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private def inverseExponentialWeight (s b v : ℝ) : ℝ := v ^ s * Real.exp (-(b / v))

private theorem integrableOn_rpow_mul_exp_tail (s : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun v : ℝ => v ^ s * Real.exp (-v)) (Ici b) := by
  let R := max 1 b
  have hbr : b ≤ R := le_max_right _ _
  have h₁ : IntegrableOn (fun v : ℝ => v ^ s * Real.exp (-v)) (Icc b R) := by
    refine (ContinuousOn.mul ?_ (continuous_neg.rexp.continuousOn)).integrableOn_Icc
    intro v hv
    exact (Real.continuousAt_rpow_const v s (Or.inl (hb.trans_le hv.1).ne')).continuousWithinAt
  have h₂ : IntegrableOn (fun v : ℝ => v ^ s * Real.exp (-v)) (Ioi R) := by
    have hm : -1 < max s 0 := neg_one_lt_zero.trans_le (le_max_right _ _)
    have hG : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ max s 0) (Ioi (0 : ℝ)) := by
      simpa only [add_sub_cancel_right] using
        (Real.GammaIntegral_convergent (s := max s 0 + 1) (by linarith))
    have hpos : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
    refine (hG.mono_set (Ioi_subset_Ioi hpos)).mono'
      (((measurable_id.pow_const s).mul (measurable_id.neg.exp)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv₁ : 1 ≤ v := (le_max_left (1 : ℝ) b).trans (show R < v from hv).le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hv₁) _) (Real.exp_nonneg _)),
      mul_comm (v ^ s)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv₁ (le_max_left _ _))
      (Real.exp_nonneg _)
  rw [← Icc_union_Ioi_eq_Ici hbr]
  exact h₁.union h₂

private theorem inverseExponentialWeight_reciprocal_factors {s b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    |-b / t ^ 2| * inverseExponentialWeight s b (b / t) =
      b ^ (s + 1) * (t ^ (-s - 2) * Real.exp (-t)) := by
  have he : -s - 2 = -(s + 2) := by ring
  have htS := (Real.rpow_pos_of_pos ht s).ne'
  rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hb.le (sq_nonneg _)), inverseExponentialWeight,
    div_div_cancel₀ hb.ne', Real.div_rpow hb.le ht.le, Real.rpow_add_one hb.ne', he, Real.rpow_neg ht.le,
    Real.rpow_add ht s 2, Real.rpow_ofNat]
  field_simp [ht.ne', htS]

private theorem inverseExponentialWeight_change_variables (s : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (inverseExponentialWeight s b) (Ioc 0 1) ∧
      (∫ v : ℝ in Ioc 0 1, inverseExponentialWeight s b v) = b ^ (s + 1) *
        ∫ t : ℝ in Ici b, t ^ (-s - 2) * Real.exp (-t) := by
  have himage : (fun t : ℝ => b / t) '' Ici b = Ioc 0 1 := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : 0 < t := hb.trans_le ht
      exact ⟨div_pos hb ht', (div_le_one₀ ht').mpr ht⟩
    · intro hv
      have huv : b ≤ b / v := (le_div_iff₀ hv.1).mpr (mul_le_of_le_one_right hb.le hv.2)
      exact ⟨b / v, huv, div_div_cancel₀ hb.ne'⟩
  have hd : ∀ t ∈ Ici b, HasDerivWithinAt (fun t : ℝ => b / t) (-b / t ^ 2) (Ici b) t := by
    intro t ht
    simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
      ((hasDerivAt_inv (hb.trans_le ht).ne').const_mul b).hasDerivWithinAt
  have hi : InjOn (fun t : ℝ => b / t) (Ici b) := by
    intro u _ v _ he
    simpa only [div_div_cancel₀ hb.ne'] using congrArg (fun y : ℝ => b / y) he
  have hTail := integrableOn_rpow_mul_exp_tail (-s - 2) hb
  have heq (t : ℝ) (ht : t ∈ Ici b) : |-b / t ^ 2| • inverseExponentialWeight s b (b / t) =
      b ^ (s + 1) * (t ^ (-s - 2) * Real.exp (-t)) :=
    inverseExponentialWeight_reciprocal_factors hb (hb.trans_le ht)
  constructor
  · rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici hd hi]
    have hm : IntegrableOn (fun t : ℝ => b ^ (s + 1) * (t ^ (-s - 2) * Real.exp (-t))) (Ici b) :=
      hTail.const_mul _
    exact hm.congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ici
  · rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hd hi, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ici heq

private theorem rhOriginPositiveDensity_nonneg (s x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ rhOriginPositiveDensity s x v := mul_nonneg (Real.rpow_nonneg hv _) (Real.exp_nonneg _)

private theorem rhOriginPositiveDensity_le_inverse (s : ℝ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    rhOriginPositiveDensity s x v ≤ inverseExponentialWeight s x v := by
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hv.le _)
  have h := div_nonneg hx hv.le
  rw [mul_div_assoc]
  linarith

private theorem rhOriginPositiveDensity_le_tail (s : ℝ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    rhOriginPositiveDensity s x v ≤ v ^ s * Real.exp (-v) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (by positivity) hv.le)))
    (Real.rpow_nonneg hv.le _)

theorem integrableOn_rhOriginPositiveDensity_of_pos (s : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (rhOriginPositiveDensity s x) (Ioi 0) := by
  have h₀ := (inverseExponentialWeight_change_variables s hx).1
  have h₁ := (integrableOn_rpow_mul_exp_tail s (zero_lt_one : (0 : ℝ) < 1)).mono_set Ioi_subset_Ici_self
  have hM (S : Set ℝ) : AEStronglyMeasurable (rhOriginPositiveDensity s x) (volume.restrict S) :=
    (measurable_rhOriginPositiveDensity s x).aestronglyMeasurable
  have hlow : IntegrableOn (rhOriginPositiveDensity s x) (Ioc 0 1) := by
    refine h₀.mono' (hM _) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    rw [Real.norm_of_nonneg (rhOriginPositiveDensity_nonneg s x hv.1.le)]
    exact rhOriginPositiveDensity_le_inverse s hx.le hv.1
  have hhigh : IntegrableOn (rhOriginPositiveDensity s x) (Ioi 1) := by
    refine h₁.mono' (hM _) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv' : 0 < v := zero_lt_one.trans hv
    rw [Real.norm_of_nonneg (rhOriginPositiveDensity_nonneg s x hv'.le)]
    exact rhOriginPositiveDensity_le_tail s hx.le hv'
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hlow.union hhigh

private theorem rhOriginPositiveDensity_antitone (s : ℝ) {x y v : ℝ} (hv : 0 < v) (hxy : x ≤ y) :
    rhOriginPositiveDensity s y v ≤ rhOriginPositiveDensity s x v := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hv.le _)
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy zero_le_two) hv.le

private theorem hasDerivAt_rhOriginPositiveDensity (s x : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun y : ℝ => rhOriginPositiveDensity s y v) (-2 * rhOriginPositiveDensity (s - 1) x v) x := by
  have h := (((hasDerivAt_id x).const_mul 2).div_const v).const_sub (-v)
  have hd := (h.exp.const_mul (v ^ s)).congr_deriv
    (show v ^ s * (Real.exp (-v - 2 * x / v) * -(2 * 1 / v)) =
        -2 * rhOriginPositiveDensity (s - 1) x v by
      rw [rhOriginPositiveDensity, Real.rpow_sub hv, Real.rpow_one]
      ring)
  exact hd

private def rhOriginTimeIntegrand (s x : ℝ) (ξ : ℂ) (v : ℝ) : ℂ :=
  rhOriginPositiveDensity s x v • ((v : ℂ) + ξ)⁻¹

private theorem measurable_rhOriginTimeIntegrand (s x : ℝ) (ξ : ℂ) :
    Measurable (rhOriginTimeIntegrand s x ξ) :=
  (measurable_rhOriginPositiveDensity s x).smul (Complex.continuous_ofReal.measurable.add_const _).inv

private theorem norm_rhOriginTimeIntegrand_le (s x : ℝ) {ξ : ℂ} {d v : ℝ} (hd : 0 < d)
    (hv : 0 < v) (hsep : d ≤ ‖(v : ℂ) + ξ‖) :
    ‖rhOriginTimeIntegrand s x ξ v‖ ≤ rhOriginPositiveDensity s x v / d := by
  have h₀ := rhOriginPositiveDensity_nonneg s x hv.le
  rw [rhOriginTimeIntegrand, norm_smul, Real.norm_of_nonneg h₀, norm_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left h₀ hd hsep

private theorem cauchyTimeDenom_separation (ξ : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    max ξ.re |ξ.im| ≤ ‖(v : ℂ) + ξ‖ := by
  apply max_le
  · have h := (le_abs_self ((v : ℂ) + ξ).re).trans (Complex.abs_re_le_norm ((v : ℂ) + ξ))
    rw [Complex.add_re, Complex.ofReal_re] at h
    linarith
  · simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using
      (Complex.abs_im_le_norm ((v : ℂ) + ξ))

private theorem cauchyTimeDenom_pos {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) : 0 < max ξ.re |ξ.im| := by
  rcases Complex.mem_slitPlane_iff.mp hξ with hre | him
  · exact hre.trans_le (le_max_left _ _)
  · exact (abs_pos.mpr him).trans_le (le_max_right _ _)

private theorem integrableOn_rhOriginTimeIntegrand (s : ℝ) {x : ℝ} (hx : 0 < x) {ξ : ℂ}
    (hξ : ξ ∈ Complex.slitPlane) : IntegrableOn (rhOriginTimeIntegrand s x ξ) (Ioi 0) := by
  have hWeight := (integrableOn_rhOriginPositiveDensity_of_pos s hx).div_const (max ξ.re |ξ.im|)
  refine hWeight.mono' (measurable_rhOriginTimeIntegrand s x ξ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact norm_rhOriginTimeIntegrand_le s x (cauchyTimeDenom_pos hξ) hv (cauchyTimeDenom_separation ξ hv.le)

private theorem hasDerivAt_rhOriginPositiveIntegral (s : ℝ) {x : ℝ} (hx : 0 < x) {ξ : ℂ}
    (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (fun y : ℝ => rhOriginPositiveIntegral s y ξ)
      ((-2 : ℝ) • rhOriginPositiveIntegral (s - 1) x ξ) x := by
  let d := max ξ.re |ξ.im|
  have hd : 0 < d := cauchyTimeDenom_pos hξ
  let F (y v : ℝ) := rhOriginTimeIntegrand s y ξ v
  let F' (y v : ℝ) := (-2 : ℝ) • rhOriginTimeIntegrand (s - 1) y ξ v
  let B (v : ℝ) := 2 * rhOriginPositiveDensity (s - 1) (x / 2) v / d
  have hF (y : ℝ) : AEStronglyMeasurable (F y) (volume.restrict (Ioi (0 : ℝ))) :=
    (measurable_rhOriginTimeIntegrand s y ξ).aestronglyMeasurable
  have hF' : AEStronglyMeasurable (F' x) (volume.restrict (Ioi (0 : ℝ))) :=
    ((measurable_rhOriginTimeIntegrand (s - 1) x ξ).const_smul (-2 : ℝ)).aestronglyMeasurable
  have hB : IntegrableOn B (Ioi 0) :=
    ((integrableOn_rhOriginPositiveDensity_of_pos (s - 1) (half_pos hx)).const_mul 2).div_const d
  have hBound : ∀ᵐ (v : ℝ) ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ Ioi (x / 2), ‖F' y v‖ ≤ B v := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv y hy
    change 0 < v at hv
    change x / 2 < y at hy
    change ‖(-2 : ℝ) • rhOriginTimeIntegrand (s - 1) y ξ v‖ ≤
      2 * rhOriginPositiveDensity (s - 1) (x / 2) v / d
    rw [norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    exact (norm_rhOriginTimeIntegrand_le (s - 1) y hd hv (cauchyTimeDenom_separation ξ hv.le)).trans
      (div_le_div_of_nonneg_right (rhOriginPositiveDensity_antitone (s - 1) hv hy.le) hd.le)
  have hDiff : ∀ᵐ (v : ℝ) ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ Ioi (x / 2),
      HasDerivAt (fun z : ℝ => F z v) (F' y v) y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv y _
    simpa only [F, F', rhOriginTimeIntegrand, mul_smul] using
      (hasDerivAt_rhOriginPositiveDensity s y hv).smul_const (((v : ℂ) + ξ)⁻¹)
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall hF) (integrableOn_rhOriginTimeIntegrand s hx hξ) hF' hBound hB hDiff).2
  have he : (∫ v : ℝ in Ioi 0, F' x v) =
      (-2 : ℝ) • (∫ v : ℝ in Ioi 0, rhOriginTimeIntegrand (s - 1) x ξ v) := by
    dsimp only [F']
    rw [integral_smul]
  rw [he] at ht
  simpa only [rhOriginPositiveIntegral, F, rhOriginTimeIntegrand,
    Complex.real_smul, div_eq_mul_inv] using ht

/-- The explicit time jet, with each derivative contributing the factor `-2/v`. -/
def rhOriginCauchyTimeJet (a : ℝ) (k : ℕ) (x : ℝ) (ξ : ℂ) : ℂ :=
  -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I)) * (-2 : ℂ) ^ k *
    rhOriginPositiveIntegral (a - k) x ξ

theorem rhOriginCauchyTimeJet_zero (a x : ℝ) (ξ : ℂ) :
    rhOriginCauchyTimeJet a 0 x ξ = rhOriginCauchy a x ξ := by
  simp only [rhOriginCauchyTimeJet, Nat.cast_zero, sub_zero, pow_zero, mul_one,
    rhOriginCauchy_eq_positiveIntegral]

theorem hasDerivAt_rhOriginCauchyTimeJet (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) {ξ : ℂ}
    (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (fun y : ℝ => rhOriginCauchyTimeJet a k y ξ) (rhOriginCauchyTimeJet a (k + 1) x ξ) x := by
  let C := -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I)) * (-2 : ℂ) ^ k
  have h := (hasDerivAt_rhOriginPositiveIntegral (a - k) hx hξ).fun_const_smul C
  have he : C • ((-2 : ℝ) • rhOriginPositiveIntegral (a - k - 1) x ξ) = rhOriginCauchyTimeJet a (k + 1) x ξ := by
    rw [smul_eq_mul, Complex.real_smul, rhOriginCauchyTimeJet, Nat.cast_add, Nat.cast_one,
      show a - ((k : ℝ) + 1) = a - k - 1 by ring, pow_succ]
    dsimp only [C]
    push_cast
    ring
  rw [he] at h
  exact h

/-- The actual iterated derivatives of the origin Cauchy factor on positive time. -/
theorem iteratedDeriv_rhOriginCauchy_eq_timeJet (a : ℝ) (k : ℕ) {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ) x = rhOriginCauchyTimeJet a k x ξ := by
  induction k generalizing x with
  | zero => simpa only [iteratedDeriv_zero] using (rhOriginCauchyTimeJet_zero a x ξ).symm
  | succ k ih =>
    have hnear : ∀ᶠ y in 𝓝 x, 0 < y := Ioi_mem_nhds hx
    have he : iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ) =ᶠ[𝓝 x]
        fun y => rhOriginCauchyTimeJet a k y ξ :=
      hnear.mono fun _ hy => ih hy
    rw [iteratedDeriv_succ, he.deriv_eq, (hasDerivAt_rhOriginCauchyTimeJet a k hx hξ).deriv]

private theorem integrableOn_rpow_mul_exp {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun v : ℝ => v ^ s * Real.exp (-v)) (Ioi 0) := by
  simpa only [mul_comm (Real.exp _), add_sub_cancel_right] using
    (Real.GammaIntegral_convergent (s := s + 1) (by linarith))

private theorem integral_rpow_mul_exp_nonneg (s : ℝ) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ ∫ v : ℝ in Ioi c, v ^ s * Real.exp (-v) :=
  setIntegral_nonneg measurableSet_Ioi fun _ hv =>
    mul_nonneg (Real.rpow_nonneg (hc.trans (le_of_lt hv)) _) (Real.exp_nonneg _)

private theorem integral_rhOriginPositiveDensity_le_cutoff (s : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity s x v) ≤
      (∫ v : ℝ in Ioc 0 1, inverseExponentialWeight s x v) +
        ∫ v : ℝ in Ioi 1, v ^ s * Real.exp (-v) := by
  have hw := integrableOn_rhOriginPositiveDensity_of_pos s hx
  have hw₀ := hw.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  have hw₁ := hw.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
  have hsplit : (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity s x v) =
      (∫ v : ℝ in Ioc 0 1, rhOriginPositiveDensity s x v) +
        ∫ v : ℝ in Ioi 1, rhOriginPositiveDensity s x v := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact setIntegral_union (disjoint_left.mpr fun _ h₀ h₁ => (lt_irrefl 1) (h₁.trans_le h₀.2))
      measurableSet_Ioi hw₀ hw₁
  rw [hsplit]
  apply add_le_add
  · exact setIntegral_mono_on hw₀ (inverseExponentialWeight_change_variables s hx).1 measurableSet_Ioc
      fun _ hv => rhOriginPositiveDensity_le_inverse s hx.le hv.1
  · exact setIntegral_mono_on hw₁ ((integrableOn_rpow_mul_exp_tail s zero_lt_one).mono_set Ioi_subset_Ici_self)
      measurableSet_Ioi fun _ hv => rhOriginPositiveDensity_le_tail s hx.le (zero_lt_one.trans hv)

private theorem integral_inverseExponentialWeight_le_power {s x : ℝ} (hs : s < -1) (hx : 0 < x) :
    (∫ v : ℝ in Ioc 0 1, inverseExponentialWeight s x v) ≤ x ^ (s + 1) *
        ∫ v : ℝ in Ioi 0, v ^ (-s - 2) * Real.exp (-v) := by
  rw [(inverseExponentialWeight_change_variables s hx).2]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
  apply setIntegral_mono_set (integrableOn_rpow_mul_exp (by linarith : -1 < -s - 2))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hv) _) (Real.exp_nonneg _)
  · exact Eventually.of_forall fun _ hv => hx.trans_le (show x ≤ _ from hv)

private theorem integral_rpow_neg_one_exp_le_log {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    (∫ v : ℝ in Ioi x, v ^ (-1 : ℝ) * Real.exp (-v)) ≤
      |Real.log x| + ∫ v : ℝ in Ioi 1, v ^ (-1 : ℝ) * Real.exp (-v) := by
  simp only [Real.rpow_neg_one]
  let W (v : ℝ) := v⁻¹ * Real.exp (-v)
  have hw : IntegrableOn W (Ioi x) := by
    simpa only [Real.rpow_neg_one] using
      (integrableOn_rpow_mul_exp_tail (-1) hx).mono_set Ioi_subset_Ici_self
  have hw₀ := hw.mono_set (Ioc_subset_Ioi_self : Ioc x 1 ⊆ Ioi x)
  have hw₁ := hw.mono_set (Ioi_subset_Ioi hx₁)
  have hsplit : (∫ v : ℝ in Ioi x, W v) = (∫ v : ℝ in Ioc x 1, W v) + ∫ v : ℝ in Ioi 1, W v := by
    rw [← Ioc_union_Ioi_eq_Ioi hx₁]
    exact setIntegral_union (disjoint_left.mpr fun _ h₀ h₁ => (lt_irrefl 1) (h₁.trans_le h₀.2))
      measurableSet_Ioi hw₀ hw₁
  change (∫ v : ℝ in Ioi x, W v) ≤ |Real.log x| + ∫ v : ℝ in Ioi 1, W v
  rw [hsplit]
  refine add_le_add ?_ le_rfl
  have hI : IntegrableOn (fun v : ℝ => v⁻¹) (Ioc x 1) := by
    have hc : ContinuousOn (fun v : ℝ => v⁻¹) (Icc x 1) := by
      exact continuousOn_id.inv₀ fun v hv => (hx.trans_le hv.1).ne'
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (setIntegral_mono_on hw₀ hI measurableSet_Ioc fun v hv => ?_).trans_eq ?_
  · have hv' : 0 < v := hx.trans hv.1
    exact mul_le_of_le_one_right (inv_nonneg.mpr hv'.le) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv'.le))
  · rw [← intervalIntegral.integral_of_le hx₁, integral_inv_of_pos hx zero_lt_one, one_div,
      Real.log_inv, abs_of_nonpos (Real.log_nonpos hx.le hx₁)]

private theorem integral_inverseExponentialWeight_le_log {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    (∫ v : ℝ in Ioc 0 1, inverseExponentialWeight (-1) x v) ≤
      |Real.log x| + ∫ v : ℝ in Ioi 1, v ^ (-1 : ℝ) * Real.exp (-v) := by
  rw [(inverseExponentialWeight_change_variables (-1) hx).2,
    show (-1 : ℝ) + 1 = 0 by norm_num, show -(-1 : ℝ) - 2 = -1 by norm_num,
    Real.rpow_zero, one_mul, integral_Ici_eq_integral_Ioi]
  exact integral_rpow_neg_one_exp_le_log hx hx₁

private theorem isNonnegativeInteger_of_exponent_zero {a : ℝ} (ha : -1 < a) {k : ℕ}
    (h : a - (k : ℝ) = -1) : isNonnegativeInteger a := by
  cases k with
  | zero => simp only [Nat.cast_zero, sub_zero] at h; linarith
  | succ k =>
    refine ⟨k, ?_⟩
    push_cast at h
    linarith

private theorem power_le_rho {a : ℝ} (k : ℕ) {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ Real.exp (-1)) :
    x ^ ((a - (k : ℝ)) + 1) ≤ rho a k x := by
  have he : a - (k : ℝ) + 1 = a + 1 - (k : ℝ) := by ring
  rw [he]
  change x ^ (a + 1 - (k : ℝ)) ≤ 1 + x ^ (a + 1 - (k : ℝ)) *
    (if isNonnegativeInteger a then |Real.log x| else 1)
  split_ifs with h
  · have hL : 1 ≤ |Real.log x| := by
      have hl := (Real.log_le_log hx hx₁).trans_eq (Real.log_exp (-1))
      exact (by linarith : 1 ≤ -Real.log x).trans (neg_le_abs _)
    have hm := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hx.le (a + 1 - (k : ℝ)))
    rw [mul_one] at hm
    exact hm.trans (le_add_of_nonneg_left zero_le_one)
  · rw [mul_one]
    exact le_add_of_nonneg_left zero_le_one

/-- The split scalar integral has bounded, logarithmic, or power behavior at the appropriate
exponents. The paper's `rho` majorizes all three cases on this time interval. -/
theorem exists_integral_rhOriginPositiveDensity_le_rho {a : ℝ} (ha : -1 < a) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 (Real.exp (-1)),
      (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (a - k) x v) ≤ C * rho a k x := by
  let s := a - (k : ℝ)
  let T := ∫ v : ℝ in Ioi 1, v ^ s * Real.exp (-v)
  have hT : 0 ≤ T := integral_rpow_mul_exp_nonneg s 1 zero_le_one
  rcases lt_trichotomy s (-1) with hs | hs | hs
  · let G := ∫ v : ℝ in Ioi 0, v ^ (-s - 2) * Real.exp (-v)
    have hG : 0 ≤ G := integral_rpow_mul_exp_nonneg (-s - 2) 0 le_rfl
    refine ⟨G + T + 1, by positivity, fun x hx => ?_⟩
    have hρ := rho_one_le a k hx.1.le
    calc
      _ ≤ x ^ (s + 1) * G + T := (integral_rhOriginPositiveDensity_le_cutoff s hx.1).trans
        (add_le_add (integral_inverseExponentialWeight_le_power hs hx.1) le_rfl)
      _ ≤ rho a k x * G + rho a k x * T :=
        add_le_add (mul_le_mul_of_nonneg_right (power_le_rho (a := a) k hx.1 hx.2) hG)
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ hT)
      _ ≤ _ := by nlinarith [rho_nonneg a k hx.1.le]
  · refine ⟨2 * T + 1, by positivity, fun x hx => ?_⟩
    have hx₁ : x ≤ 1 := hx.2.trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hslow := integral_rhOriginPositiveDensity_le_cutoff s hx.1
    have hcut := integral_inverseExponentialWeight_le_log hx.1 hx₁
    have hT' : (∫ v : ℝ in Ioi 1, v ^ (-1 : ℝ) * Real.exp (-v)) = T := by unfold T; rw [hs]
    rw [hT'] at hcut
    have hR : rho a k x = 1 + |Real.log x| := by
      have he : a + 1 - (k : ℝ) = 0 := by change a - (k : ℝ) = -1 at hs; linarith
      change (1 + x ^ (a + 1 - (k : ℝ)) * (if isNonnegativeInteger a then |Real.log x| else 1)) = _
      rw [he, Real.rpow_zero, one_mul,
        ite_eq_left (isNonnegativeInteger_of_exponent_zero ha (k := k) hs)]
    have h := hslow.trans (add_le_add (show (∫ v : ℝ in Ioc 0 1, inverseExponentialWeight s x v) ≤
        |Real.log x| + T from hs.symm ▸ hcut) le_rfl)
    rw [hR]
    nlinarith [abs_nonneg (Real.log x), mul_nonneg hT (abs_nonneg (Real.log x))]
  · let G := ∫ v : ℝ in Ioi 0, v ^ s * Real.exp (-v)
    have hG : 0 ≤ G := integral_rpow_mul_exp_nonneg s 0 le_rfl
    refine ⟨G + 1, by positivity, fun x hx => ?_⟩
    refine (setIntegral_mono_on (integrableOn_rhOriginPositiveDensity_of_pos s hx.1)
      (integrableOn_rpow_mul_exp hs) measurableSet_Ioi
      (fun _ hv => rhOriginPositiveDensity_le_tail s hx.1.le hv)).trans ?_
    change G ≤ (G + 1) * rho a k x
    calc
      G ≤ G + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (rho_one_le a k hx.1.le) (show 0 ≤ G + 1 by positivity)

private theorem norm_rhOriginPositiveIntegral_le (s : ℝ) {x : ℝ} (hx : 0 < x) {ξ : ℂ}
    (hξ : ξ ∈ Complex.slitPlane) {d : ℝ} (hd : 0 < d) (hsep : ∀ v > (0 : ℝ), d ≤ ‖(v : ℂ) + ξ‖) :
    ‖rhOriginPositiveIntegral s x ξ‖ ≤ (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity s x v) / d := by
  have he : rhOriginPositiveIntegral s x ξ = ∫ v : ℝ in Ioi 0, rhOriginTimeIntegrand s x ξ v := by
    simp only [rhOriginPositiveIntegral, rhOriginTimeIntegrand, Complex.real_smul, div_eq_mul_inv]
  have hw := (integrableOn_rhOriginPositiveDensity_of_pos s hx).div_const d
  rw [he, ← integral_div]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (integrableOn_rhOriginTimeIntegrand s hx hξ).norm hw measurableSet_Ioi
      fun v hv => norm_rhOriginTimeIntegrand_le s x hd hv (hsep v hv))

private theorem exists_uniform_cauchyTimeDenom_separation {K : Set ℂ} (hK : IsCompact K)
    (hslit : K ⊆ Complex.slitPlane) :
    ∃ d > (0 : ℝ), ∀ ξ ∈ K, ∀ v > (0 : ℝ), d ≤ ‖(v : ℂ) + ξ‖ := by
  rcases K.eq_empty_or_nonempty with h | h
  · subst K
    exact ⟨1, zero_lt_one, by simp⟩
  let f : ℂ → ℝ := fun ξ => max ξ.re |ξ.im|
  have hF : Continuous f := Complex.continuous_re.max (continuous_abs.comp Complex.continuous_im)
  obtain ⟨ξ₀, h₀, hmin⟩ := hK.exists_isMinOn h hF.continuousOn
  exact ⟨f ξ₀, cauchyTimeDenom_pos (hslit h₀), fun ξ hξ _ hv =>
    (hmin hξ).trans (cauchyTimeDenom_separation ξ hv.le)⟩

private theorem exists_uniform_rhOriginCauchyPrefactor_bound {K : Set ℂ} (hK : IsCompact K) :
    ∃ A > (0 : ℝ), ∀ ξ ∈ K, ‖-(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I))‖ ≤ A := by
  let P : ℂ → ℂ := fun ξ => -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I))
  have hP : Continuous P := by dsimp only [P]; fun_prop
  obtain ⟨M, hM⟩ := (hK.image hP).isBounded.exists_norm_le
  exact ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), fun ξ hξ =>
    (hM _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)⟩

/-- The time jets have the paper's small-time majorant uniformly on every compact subset
of the slit plane. The constant can depend on that set's separation from the cut. -/
theorem exists_norm_iteratedDeriv_rhOriginCauchy_le_rho {a : ℝ} (ha : -1 < a) (k : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hslit : K ⊆ Complex.slitPlane) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ K, ∀ x ∈ Ioc 0 (Real.exp (-1)),
      ‖iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ) x‖ ≤ C * rho a k x := by
  obtain ⟨d, hd, hsep⟩ := exists_uniform_cauchyTimeDenom_separation hK hslit
  obtain ⟨B, hB, hweight⟩ := exists_integral_rhOriginPositiveDensity_le_rho ha k
  obtain ⟨A, hA, hAbd⟩ := exists_uniform_rhOriginCauchyPrefactor_bound hK
  let P : ℂ → ℂ := fun ξ => -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I))
  refine ⟨A * (2 : ℝ) ^ k * (B / d), by positivity, fun ξ hξ x hx => ?_⟩
  have hI := norm_rhOriginPositiveIntegral_le (a - k) hx.1 (hslit hξ) hd (hsep ξ hξ)
  have hPbd : ‖P ξ‖ ≤ A := hAbd ξ hξ
  rw [iteratedDeriv_rhOriginCauchy_eq_timeJet a k (hslit hξ) hx.1]
  calc
    _ = ‖P ξ‖ * (2 : ℝ) ^ k * ‖rhOriginPositiveIntegral (a - k) x ξ‖ := by
      simp [rhOriginCauchyTimeJet, P, norm_pow]
    _ ≤ A * (2 : ℝ) ^ k * ((∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (a - k) x v) / d) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hPbd (by positivity)) hI (norm_nonneg _) (by positivity)
    _ ≤ A * (2 : ℝ) ^ k * (B * rho a k x / d) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hweight x hx) hd.le) (by positivity)
    _ = _ := by ring

private def rhOriginTimeDensityDifference (a x v : ℝ) : ℝ :=
  rhOriginPositiveDensity a 0 v - rhOriginPositiveDensity a x v

private theorem rhOriginTimeDensityDifference_nonneg (a : ℝ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    0 ≤ rhOriginTimeDensityDifference a x v :=
  sub_nonneg.mpr (rhOriginPositiveDensity_antitone a hv hx)

private theorem integrableOn_rhOriginTimeDensityDifference {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) :
    IntegrableOn (rhOriginTimeDensityDifference a x) (Ioi 0) :=
  (integrableOn_rhOriginPositiveDensity ha le_rfl).sub (integrableOn_rhOriginPositiveDensity ha hx)

private theorem rhOriginTimeDensityDifference_le_power (a x : ℝ) {v : ℝ} (hv : 0 < v) :
    rhOriginTimeDensityDifference a x v ≤ v ^ a := by
  calc
    _ ≤ rhOriginPositiveDensity a 0 v :=
      sub_le_self _ (rhOriginPositiveDensity_nonneg a x hv.le)
    _ ≤ v ^ a * Real.exp (-v) := rhOriginPositiveDensity_le_tail a le_rfl hv
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hv.le _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le))

private theorem rhOriginTimeDensityDifference_le_linear (a : ℝ) {x v : ℝ} (hv : 0 < v) :
    rhOriginTimeDensityDifference a x v ≤ 2 * x * (v ^ (a - 1) * Real.exp (-v)) := by
  have he : rhOriginTimeDensityDifference a x v =
      (v ^ a * Real.exp (-v)) * (1 - Real.exp (-(2 * x / v))) := by
    unfold rhOriginTimeDensityDifference rhOriginPositiveDensity
    rw [mul_zero, zero_div, sub_zero, sub_eq_add_neg (-v), Real.exp_add]
    ring
  rw [he]
  calc
    _ ≤ (v ^ a * Real.exp (-v)) * (2 * x / v) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(2 * x / v))])
        (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _))
    _ = _ := by rw [Real.rpow_sub hv, Real.rpow_one]; ring

private theorem integral_rhOriginTimeDensityDifference_le_split {a x : ℝ} (ha : -1 < a) (hx : 0 < x) :
    (∫ v : ℝ in Ioi 0, rhOriginTimeDensityDifference a x v) ≤
      x ^ (a + 1) / (a + 1) + 2 * x * ∫ v : ℝ in Ioi x, v ^ (a - 1) * Real.exp (-v) := by
  have hD := integrableOn_rhOriginTimeDensityDifference ha hx.le
  have h₀ := hD.mono_set (Ioc_subset_Ioi_self : Ioc 0 x ⊆ Ioi 0)
  have h₁ := hD.mono_set (Ioi_subset_Ioi hx.le)
  have hsplit : (∫ v : ℝ in Ioi 0, rhOriginTimeDensityDifference a x v) =
      (∫ v : ℝ in Ioc 0 x, rhOriginTimeDensityDifference a x v) +
      ∫ v : ℝ in Ioi x, rhOriginTimeDensityDifference a x v := by
    rw [← Ioc_union_Ioi_eq_Ioi hx.le]
    exact setIntegral_union (disjoint_left.mpr fun _ hlo hhi => (lt_irrefl x) (hhi.trans_le hlo.2))
      measurableSet_Ioi h₀ h₁
  rw [hsplit]
  have hpow : IntegrableOn (fun v : ℝ => v ^ a) (Ioc 0 x) :=
    (intervalIntegral.intervalIntegrable_rpow' ha).1
  have hpowval : (∫ v : ℝ in Ioc 0 x, v ^ a) = x ^ (a + 1) / (a + 1) := by
    rw [← intervalIntegral.integral_of_le hx.le, integral_rpow (Or.inl ha),
      Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]
  have htail := (integrableOn_rpow_mul_exp_tail (a - 1) hx).mono_set Ioi_subset_Ici_self
  apply add_le_add
  · rw [← hpowval]
    exact setIntegral_mono_on h₀ hpow measurableSet_Ioc fun _ hv =>
      rhOriginTimeDensityDifference_le_power a x hv.1
  · rw [← integral_const_mul]
    exact setIntegral_mono_on h₁ (htail.const_mul _) measurableSet_Ioi fun _ hv =>
      rhOriginTimeDensityDifference_le_linear a (hx.trans hv)

private theorem exists_integral_rhOriginTimeDensityDifference_le_rate {a : ℝ} (ha : -1 < a) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 1, (∫ v : ℝ in Ioi 0, rhOriginTimeDensityDifference a x v) ≤
      C * (if a = 0 then x * (1 + |Real.log x|) else x ^ (min 1 (a + 1) : ℝ)) := by
  rcases lt_trichotomy a 0 with hneg | heq | hpos
  · have hpa : 0 < a + 1 := by linarith
    refine ⟨1 / (a + 1) + 2 / (-a), add_pos (one_div_pos.mpr hpa) (div_pos zero_lt_two (neg_pos.mpr hneg)),
      fun x hx => ?_⟩
    have hw := (integrableOn_rpow_mul_exp_tail (a - 1) hx.1).mono_set Ioi_subset_Ici_self
    have hp := integrableOn_Ioi_rpow_of_lt (by linarith : a - 1 < -1) hx.1
    have ht : (∫ v : ℝ in Ioi x, v ^ (a - 1) * Real.exp (-v)) ≤ -x ^ a / a := by
      calc
        _ ≤ ∫ v : ℝ in Ioi x, v ^ (a - 1) := by
          apply setIntegral_mono_on hw hp measurableSet_Ioi
          intro v hv
          have hv' : 0 < v := hx.1.trans hv
          exact mul_le_of_le_one_right (Real.rpow_nonneg hv'.le _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv'.le))
        _ = _ := by
          rw [integral_Ioi_rpow_of_lt (by linarith : a - 1 < -1) hx.1, sub_add_cancel]
    rw [ite_eq_right hneg.ne, min_eq_right (by linarith : a + 1 ≤ 1)]
    refine (integral_rhOriginTimeDensityDifference_le_split ha hx.1).trans ?_
    calc
      _ ≤ x ^ (a + 1) / (a + 1) + 2 * x * (-x ^ a / a) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (mul_nonneg zero_le_two hx.1.le))
      _ = _ := by rw [Real.rpow_add_one hx.1.ne']; ring
  · subst a
    let T := ∫ v : ℝ in Ioi 1, v ^ (-1 : ℝ) * Real.exp (-v)
    have hT : 0 ≤ T := integral_rpow_mul_exp_nonneg (-1) 1 zero_le_one
    refine ⟨3 + 2 * T, by positivity, fun x hx => ?_⟩
    have hmain := integral_rhOriginTimeDensityDifference_le_split ha hx.1
    have hlog : (∫ v : ℝ in Ioi x, v ^ (-1 : ℝ) * Real.exp (-v)) ≤ |Real.log x| + T :=
      integral_rpow_neg_one_exp_le_log hx.1 hx.2
    simp only [zero_add, zero_sub, Real.rpow_one, div_one] at hmain
    simp only [ite_true]
    refine hmain.trans ?_
    have hxm := mul_le_mul_of_nonneg_left hlog (mul_nonneg zero_le_two hx.1.le)
    refine (add_le_add le_rfl hxm).trans ?_
    apply sub_nonneg.mp
    rw [show (3 + 2 * T) * (x * (1 + |Real.log x|)) - (x + 2 * x * (|Real.log x| + T)) =
      2 * x + x * |Real.log x| + (2 * T) * (x * |Real.log x|) by ring]
    have hx0 : 0 ≤ x := hx.1.le
    positivity
  · let G := ∫ v : ℝ in Ioi 0, v ^ (a - 1) * Real.exp (-v)
    have hG : 0 ≤ G := integral_rpow_mul_exp_nonneg (a - 1) 0 le_rfl
    refine ⟨2 * G + 1, by positivity, fun x hx => ?_⟩
    have hGI := integrableOn_rpow_mul_exp (by linarith : -1 < a - 1)
    have hD := integrableOn_rhOriginTimeDensityDifference ha hx.1.le
    rw [ite_eq_right hpos.ne', min_eq_left (by linarith : 1 ≤ a + 1), Real.rpow_one]
    calc
      _ ≤ ∫ v : ℝ in Ioi 0, 2 * x * (v ^ (a - 1) * Real.exp (-v)) :=
        setIntegral_mono_on hD (hGI.const_mul _) measurableSet_Ioi
          fun _ hv => rhOriginTimeDensityDifference_le_linear a hv
      _ = 2 * x * G := integral_const_mul _ _
      _ ≤ _ := by nlinarith [hx.1.le]

private theorem norm_rhOriginPositiveIntegral_sub_zero_le {a : ℝ} (ha : -1 < a) {x : ℝ} (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ v > (0 : ℝ), d ≤ ‖(v : ℂ) + ξ‖) :
    ‖rhOriginPositiveIntegral a 0 ξ - rhOriginPositiveIntegral a x ξ‖ ≤
      (∫ v : ℝ in Ioi 0, rhOriginTimeDensityDifference a x v) / d := by
  let G (y v : ℝ) := (rhOriginPositiveDensity a y v : ℂ) / ((v : ℂ) + ξ)
  have hG₀ : IntegrableOn (G 0) (Ioi 0) := integrableOn_rhOriginPositiveCauchy ha le_rfl hξ
  have hG₁ : IntegrableOn (G x) (Ioi 0) := integrableOn_rhOriginPositiveCauchy ha hx hξ
  have hD := (integrableOn_rhOriginTimeDensityDifference ha hx).div_const d
  change ‖(∫ v : ℝ in Ioi 0, G 0 v) - (∫ v : ℝ in Ioi 0, G x v)‖ ≤ _
  rw [← integral_sub hG₀ hG₁, ← integral_div]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hG₀.sub hG₁).norm hD measurableSet_Ioi fun v hv => ?_)
  have he : G 0 v - G x v = (rhOriginTimeDensityDifference a x v : ℂ) / ((v : ℂ) + ξ) := by
    simp only [G, rhOriginTimeDensityDifference, Complex.ofReal_sub, sub_div]
  have hnonneg := rhOriginTimeDensityDifference_nonneg a hx hv
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  exact div_le_div_of_nonneg_left hnonneg hd (hsep v hv)

/-- At zero time the Cauchy factor changes by at most the power `min 1 (a+1)`, with
the logarithmic factor in the case `a=0`. The bound is uniform on compact off-cut sets. -/
theorem exists_norm_rhOriginCauchy_sub_at_zero_le_rate {a : ℝ} (ha : -1 < a)
    {K : Set ℂ} (hK : IsCompact K) (hslit : K ⊆ Complex.slitPlane) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ K, ∀ x ∈ Ioc 0 1, ‖rhOriginCauchy a x ξ - rhOriginCauchy a 0 ξ‖ ≤
      C * (if a = 0 then x * (1 + |Real.log x|) else x ^ (min 1 (a + 1) : ℝ)) := by
  obtain ⟨d, hd, hsep⟩ := exists_uniform_cauchyTimeDenom_separation hK hslit
  obtain ⟨A, hA, hAbd⟩ := exists_uniform_rhOriginCauchyPrefactor_bound hK
  obtain ⟨B, hB, hweight⟩ := exists_integral_rhOriginTimeDensityDifference_le_rate ha
  let P : ℂ → ℂ := fun ξ => -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I))
  refine ⟨A * (B / d), by positivity, fun ξ hξ x hx => ?_⟩
  rw [norm_sub_rev, rhOriginCauchy_eq_positiveIntegral a 0 ξ, rhOriginCauchy_eq_positiveIntegral a x ξ,
    ← mul_sub, norm_mul]
  change ‖P ξ‖ * ‖rhOriginPositiveIntegral a 0 ξ - rhOriginPositiveIntegral a x ξ‖ ≤ _
  calc
    _ ≤ A * ((∫ v : ℝ in Ioi 0, rhOriginTimeDensityDifference a x v) / d) :=
      mul_le_mul (hAbd ξ hξ) (norm_rhOriginPositiveIntegral_sub_zero_le ha hx.1.le (hslit hξ) hd (hsep ξ hξ))
        (norm_nonneg _) hA.le
    _ ≤ A * (B * (if a = 0 then x * (1 + |Real.log x|) else x ^ (min 1 (a + 1) : ℝ)) / d) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hweight x hx) hd.le) hA.le
    _ = _ := by ring

end

end PainleveOrthogonalSymplectic
