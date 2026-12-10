module

public import PainleveOrthogonalSymplectic.RHLaxOriginTime
import all PainleveOrthogonalSymplectic.RHOriginCauchy
import all PainleveOrthogonalSymplectic.RHOriginFlat
import all PainleveOrthogonalSymplectic.RHOriginJump
import all PainleveOrthogonalSymplectic.RHLaxOriginTime
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Spatial logarithmic derivative of the actual local factor in RHP 2.1(d). -/

open Complex Filter MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.Operator

open private cauchyDenom_separated integrable_weight_div_add
  hasDerivAt_integral_weight_div_add from PainleveOrthogonalSymplectic.RHOriginCauchy
open private hasDerivAt_rhOriginFlatDensity from PainleveOrthogonalSymplectic.RHOriginFlat
open private arg_ne_of_mem_rhDomain eventually_lt_arg_iff eventually_arg_lt_iff
  from PainleveOrthogonalSymplectic.RHOriginJump
open private originE12 rhSigma3Conjugate_upper from PainleveOrthogonalSymplectic.RHLaxOriginTime

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The density integral of a power shifted by the moment index. -/
def rhOriginSpatialMoment (a x : ℝ) (k : ℕ) : ℂ :=
  ∫ v : ℝ in Ioi 0, (rhOriginPositiveDensity (a + k) x v : ℂ)

private theorem integrableOn_rhOriginWeight {a x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => (rhOriginPositiveDensity a x v : ℂ)) (Ioi 0) :=
  (integrableOn_rhOriginPositiveDensity_of_pos a hx).ofReal

private theorem integrableOn_rhOriginResolvent {a x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (fun v : ℝ => (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + z)) (Ioi 0) := by
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hz
  refine integrable_weight_div_add (integrableOn_rhOriginWeight hx) hd ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact hsep v (le_of_lt hv)

private theorem integrableOn_rhOriginSquaredResolvent {a x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (fun v : ℝ => -(rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + z)^2)
      (Ioi 0) := by
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hz
  have hW : IntegrableOn (fun v : ℝ => (rhOriginPositiveDensity a x v : ℂ)) (Ioi 0) :=
    integrableOn_rhOriginWeight hx
  have hm : Measurable (fun v : ℝ => ((v : ℂ) + z)^2) :=
    (Complex.continuous_ofReal.measurable.add_const z).pow_const _
  refine (hW.norm.div_const (d^2)).mono'
    (hW.1.aemeasurable.neg.div hm.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  rw [norm_div, norm_neg, norm_pow]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hd)
    (pow_le_pow_left₀ hd.le (hsep v (le_of_lt hv)) 2)

/-- Exact derivative of the unnormalized origin Cauchy integral with respect to its
spectral variable, for every real shape at fixed positive time. -/
theorem hasDerivAt_rhOriginPositiveIntegral_spatial (a : ℝ) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (rhOriginPositiveIntegral a x)
      (∫ v : ℝ in Ioi 0, -(rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + z)^2) z := by
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hz
  unfold rhOriginPositiveIntegral
  refine hasDerivAt_integral_weight_div_add (integrableOn_rhOriginWeight hx) hd ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact hsep v (le_of_lt hv)

private def originSpatialPrimitive (a x : ℝ) (z : ℂ) (v : ℝ) : ℂ :=
  if 0 < v then (rhOriginPositiveDensity (a + 2) x v : ℂ) / ((v : ℂ) + z) else 0

private def originSpatialPrimitiveJet (a x : ℝ) (z : ℂ) (v : ℝ) : ℂ :=
  let W := (rhOriginPositiveDensity a x v : ℂ)
  ((a : ℂ) + 1 + z) * W - (rhOriginPositiveDensity (a + 1) x v : ℂ) +
    (-(a : ℂ) * z - z^2 + 2 * (x : ℂ)) * (W / ((v : ℂ) + z)) +
    z^2 * (-W / ((v : ℂ) + z)^2)

private theorem hasDerivAt_originSpatialPrimitive (a x : ℝ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (originSpatialPrimitive a x z) (originSpatialPrimitiveJet a x z v) v := by
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hz
  have hne : (v : ℂ) + z ≠ 0 := norm_pos_iff.mp (hd.trans_le (hsep v hv.le))
  have hcast : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 v := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id v).ofReal_comp
  have hpow := (hasDerivAt_rhOriginFlatDensity (a + 2) x hv).ofReal_comp
  have h := hpow.fun_div (hcast.add_const z) hne
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [originSpatialPrimitiveJet, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_one, show a + 2 - 1 = a + 1 by ring,
      show a + 2 - 2 = a by ring]
    have h₁ : rhOriginPositiveDensity (a + 1) x v = rhOriginPositiveDensity a x v * v := by
      unfold rhOriginPositiveDensity
      rw [Real.rpow_add_one hv.ne']
      ring
    have h₂ : rhOriginPositiveDensity (a + 2) x v = rhOriginPositiveDensity a x v * v ^ 2 := by
      unfold rhOriginPositiveDensity
      rw [Real.rpow_add hv, Real.rpow_ofNat]
      ring
    rw [h₁, h₂]
    push_cast
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hv] with w hw using ite_eq_left hw

private theorem integrableOn_originSpatialPrimitive {a x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (originSpatialPrimitive a x z) (Ioi 0) := by
  refine (integrableOn_rhOriginResolvent hx (a := a + 2) hz).congr_fun ?_ measurableSet_Ioi
  intro v hv
  exact (ite_eq_left hv).symm

private theorem integrableOn_originSpatialPrimitiveJet {a x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (originSpatialPrimitiveJet a x z) (Ioi 0) := by
  exact (((integrableOn_rhOriginWeight (a := a) hx).const_mul _).sub
    (integrableOn_rhOriginWeight (a := a + 1) hx)).add
    ((integrableOn_rhOriginResolvent hx hz).const_mul _) |>.add
      ((integrableOn_rhOriginSquaredResolvent hx hz).const_mul _)

private theorem continuousWithinAt_originSpatialPrimitive {a x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousWithinAt (originSpatialPrimitive a x z) (Ici 0) 0 := by
  have hD : Tendsto (fun v : ℝ => (v : ℂ) + z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have h : Continuous (fun v : ℝ => (v : ℂ) + z) :=
      Complex.continuous_ofReal.add continuous_const
    simpa only [Complex.ofReal_zero, zero_add] using
      ((h.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hW : Tendsto (fun v : ℝ => (rhOriginPositiveDensity (a + 2) x v : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_rhOriginPositiveDensity_zero_right _ hx)
  have hL := hW.div hD (Complex.slitPlane_ne_zero hz)
  rw [zero_div] at hL
  have hS : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
    ext v
    simp only [mem_Ici, mem_insert_iff, mem_Ioi]
    exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
  rw [hS, continuousWithinAt_insert_self]
  change Tendsto (originSpatialPrimitive a x z) (𝓝[>] (0 : ℝ))
    (𝓝 (originSpatialPrimitive a x z 0))
  simp only [originSpatialPrimitive, lt_self_iff_false, ite_false]
  apply hL.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with v hv using (ite_eq_left hv).symm

private theorem integral_originSpatialPrimitiveJet {a x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (∫ v : ℝ in Ioi 0, originSpatialPrimitiveJet a x z v) = 0 := by
  have hD (v : ℝ) (hv : v ∈ Ioi 0) := hasDerivAt_originSpatialPrimitive a x hz hv
  have hJ := integrableOn_originSpatialPrimitiveJet (a := a) hx hz
  have hTop : Tendsto (originSpatialPrimitive a x z) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hD hJ (integrableOn_originSpatialPrimitive hx hz)
  simpa only [originSpatialPrimitive, lt_self_iff_false, ite_false, sub_zero] using
    integral_Ioi_of_hasDerivAt_of_tendsto (continuousWithinAt_originSpatialPrimitive hx hz) hD hJ hTop

private theorem integralOn_add_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    (∫ v : ℝ in Ioi 0, (f + g) v) = (∫ v in Ioi 0, f v) + (∫ v in Ioi 0, g v) :=
  integral_add hf hg

private theorem integralOn_sub_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    (∫ v : ℝ in Ioi 0, (f - g) v) = (∫ v in Ioi 0, f v) - (∫ v in Ioi 0, g v) :=
  integral_sub hf hg

/-- Integration by parts of (v^2 W(v)/(v+z)) gives the exact inhomogeneous
differential equation of the Cauchy transform. -/
theorem rhOriginPositiveIntegral_spatial_ode (a : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    z^2 * deriv (rhOriginPositiveIntegral a x) z +
      (-(a : ℂ) * z - z^2 + 2 * (x : ℂ)) * rhOriginPositiveIntegral a x z =
        rhOriginSpatialMoment a x 1 - ((a : ℂ) + 1 + z) * rhOriginSpatialMoment a x 0 := by
  have h0 := integrableOn_rhOriginWeight (a := a) hx
  have h1 := integrableOn_rhOriginWeight (a := a + 1) hx
  have hJ := integrableOn_rhOriginResolvent (a := a) hx hz
  have hJ' := integrableOn_rhOriginSquaredResolvent (a := a) hx hz
  let f₀ (v : ℝ) : ℂ := ((a : ℂ) + 1 + z) * (rhOriginPositiveDensity a x v : ℂ)
  let f₁ (v : ℝ) : ℂ := rhOriginPositiveDensity (a + 1) x v
  let f₂ (v : ℝ) : ℂ := (-(a : ℂ) * z - z^2 + 2 * (x : ℂ)) *
    ((rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + z))
  let f₃ (v : ℝ) : ℂ := z^2 * (-(rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + z)^2)
  have h : (∫ v : ℝ in Ioi 0, (((f₀ - f₁) + f₂) + f₃) v) = 0 :=
    integral_originSpatialPrimitiveJet (a := a) hx hz
  have h₀ : IntegrableOn f₀ (Ioi 0) := h0.const_mul _
  have h₁ : IntegrableOn f₁ (Ioi 0) := h1
  have h₂ : IntegrableOn f₂ (Ioi 0) := hJ.const_mul _
  have h₃ : IntegrableOn f₃ (Ioi 0) := hJ'.const_mul _
  rw [integralOn_add_pi ((h₀.sub h₁).add h₂) h₃, integralOn_add_pi (h₀.sub h₁) h₂,
    integralOn_sub_pi h₀ h₁] at h
  simp only [f₀, f₁, f₂, f₃, integral_const_mul] at h
  rw [(hasDerivAt_rhOriginPositiveIntegral_spatial a hx hz).deriv]
  unfold rhOriginSpatialMoment rhOriginPositiveIntegral
  simp only [Nat.cast_one, Nat.cast_zero, add_zero]
  linear_combination h

private theorem integral_rhOriginDensityJet (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ v : ℝ in Ioi 0, (a + 1) * rhOriginPositiveDensity a x v -
      rhOriginPositiveDensity (a + 1) x v + 2 * x * rhOriginPositiveDensity (a - 1) x v) = 0 := by
  let g (v : ℝ) := if 0 < v then rhOriginPositiveDensity (a + 1) x v else 0
  let g' (v : ℝ) := (a + 1) * rhOriginPositiveDensity a x v -
    rhOriginPositiveDensity (a + 1) x v + 2 * x * rhOriginPositiveDensity (a - 1) x v
  have hd (v : ℝ) (hv : v ∈ Ioi 0) : HasDerivAt g (g' v) v := by
    have h := hasDerivAt_rhOriginFlatDensity (a + 1) x (show 0 < v from hv)
    rw [add_sub_cancel_right, show a + 1 - 2 = a - 1 by ring] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show 0 < v from hv)] with w hw using ite_eq_left hw
  have hg' : IntegrableOn g' (Ioi 0) :=
    (((integrableOn_rhOriginPositiveDensity_of_pos a hx).const_mul _).sub
      (integrableOn_rhOriginPositiveDensity_of_pos (a + 1) hx)).add
      ((integrableOn_rhOriginPositiveDensity_of_pos (a - 1) hx).const_mul _)
  have hg : IntegrableOn g (Ioi 0) := by
    refine (integrableOn_rhOriginPositiveDensity_of_pos (a + 1) hx).congr_fun ?_ measurableSet_Ioi
    intro v hv
    exact (ite_eq_left hv).symm
  have hR : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply (tendsto_rhOriginPositiveDensity_zero_right (a + 1) hx).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with v hv using (ite_eq_left hv).symm
  have hS : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
    ext v
    simp only [mem_Ici, mem_insert_iff, mem_Ioi]
    exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
  have hc : ContinuousWithinAt g (Ici 0) 0 := by
    rw [hS, continuousWithinAt_insert_self]
    change Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0))
    simpa only [g, lt_self_iff_false, ite_false] using hR
  simpa only [g, lt_self_iff_false, ite_false, sub_zero] using
    integral_Ioi_of_hasDerivAt_of_tendsto hc hd hg'
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hg' hg)

theorem rhOriginSpatialMoment_sub_eq_positiveIntegral_zero (a : ℝ) {x : ℝ} (hx : 0 < x) :
    rhOriginSpatialMoment a x 1 - ((a : ℂ) + 1) * rhOriginSpatialMoment a x 0 =
      2 * (x : ℂ) * rhOriginPositiveIntegral a x 0 := by
  have h0 := integrableOn_rhOriginPositiveDensity_of_pos a hx
  have h1 := integrableOn_rhOriginPositiveDensity_of_pos (a + 1) hx
  have hM := integrableOn_rhOriginPositiveDensity_of_pos (a - 1) hx
  let f₀ (v : ℝ) := (a + 1) * rhOriginPositiveDensity a x v
  let f₁ := rhOriginPositiveDensity (a + 1) x
  let f₂ (v : ℝ) := 2 * x * rhOriginPositiveDensity (a - 1) x v
  have h : (∫ v : ℝ in Ioi 0, ((f₀ - f₁) + f₂) v) = 0 := integral_rhOriginDensityJet a hx
  have h₀ : IntegrableOn f₀ (Ioi 0) := h0.const_mul _
  have h₁ : IntegrableOn f₁ (Ioi 0) := h1
  have h₂ : IntegrableOn f₂ (Ioi 0) := hM.const_mul _
  rw [integralOn_add_pi (h₀.sub h₁) h₂, integralOn_sub_pi h₀ h₁] at h
  simp only [f₀, f₁, f₂, integral_const_mul] at h
  rw [rhOriginSpatialMoment, rhOriginSpatialMoment, rhOriginPositiveIntegral_at_zero_eq]
  simp only [Nat.cast_one, Nat.cast_zero, add_zero]
  rw [integral_complex_ofReal, integral_complex_ofReal]
  exact_mod_cast (by linarith : (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (a + 1) x v) -
    (a + 1) * (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity a x v) =
      2 * x * (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (a - 1) x v))

/-- The coefficient in the diagonal of the scaled spatial logarithmic derivative. -/
def rhOriginSpatialDiagonal (a x : ℝ) (z : ℂ) : ℂ := (a : ℂ) * z / 2 - (x : ℂ)

/-- The entire scalar remaining after the singular Cauchy integral cancels. -/
def rhOriginSpatialRemainder (a x : ℝ) (z : ℂ) : ℂ :=
  -(Complex.exp (-z) / (2 * (Real.pi : ℂ) * Complex.I)) *
    (rhOriginSpatialMoment a x 1 - ((a : ℂ) + 1 + z) * rhOriginSpatialMoment a x 0)

private def originSpatialCauchyPrefactor (z : ℂ) : ℂ :=
  -(Complex.exp (-z) / (2 * (Real.pi : ℂ) * Complex.I))

private theorem hasDerivAt_rhOriginCauchy_spatial (a : ℝ) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    let P := originSpatialCauchyPrefactor
    let J := rhOriginPositiveIntegral a x
    HasDerivAt (rhOriginCauchy a x) ((-P z) * J z + P z * deriv J z) z := by
  dsimp only
  let P := originSpatialCauchyPrefactor
  let J := rhOriginPositiveIntegral a x
  have hP : HasDerivAt P (-P z) z := by
    change HasDerivAt (fun w : ℂ => -(Complex.exp (-w) / (2 * (Real.pi : ℂ) * Complex.I)))
      (-(-(Complex.exp (-z) / (2 * (Real.pi : ℂ) * Complex.I)))) z
    simpa only [mul_neg_one, neg_div, neg_neg] using
      ((hasDerivAt_neg' z).cexp.div_const (2 * (Real.pi : ℂ) * Complex.I)).fun_neg
  have hJ := (hasDerivAt_rhOriginPositiveIntegral_spatial a hx hz).differentiableAt.hasDerivAt
  exact (hP.fun_mul hJ).congr_of_eventuallyEq
    (Eventually.of_forall (rhOriginCauchy_eq_positiveIntegral a x))

theorem rhOriginCauchy_spatial_cancel (a : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    z^2 * deriv (rhOriginCauchy a x) z -
      2 * rhOriginSpatialDiagonal a x z * rhOriginCauchy a x z = rhOriginSpatialRemainder a x z := by
  let P := originSpatialCauchyPrefactor
  let J := rhOriginPositiveIntegral a x
  rw [(hasDerivAt_rhOriginCauchy_spatial a hx hz).deriv, rhOriginCauchy_eq_positiveIntegral]
  change z^2 * ((-P z) * J z + P z * deriv J z) -
    2 * rhOriginSpatialDiagonal a x z * (P z * J z) =
      P z * (rhOriginSpatialMoment a x 1 - ((a : ℂ) + 1 + z) * rhOriginSpatialMoment a x 0)
  unfold rhOriginSpatialDiagonal
  linear_combination P z * rhOriginPositiveIntegral_spatial_ode a hx hz

/-- The scaled logarithmic derivative of the origin factor, holomorphic through the three rays. -/
def rhOriginScaledSpatialCore (a x : ℝ) (z : ℂ) : RHMatrix :=
  rhOriginSpatialDiagonal a x z • rhSigma3 +
    rhOriginSpatialRemainder a x z • (Matrix.single 0 1 (1 : ℂ) : RHMatrix)

theorem analyticAt_rhOriginScaledSpatialCore (a x : ℝ) (z : ℂ) :
    AnalyticAt ℂ (rhOriginScaledSpatialCore a x) z := by
  unfold rhOriginScaledSpatialCore
  apply AnalyticAt.add
  · exact (show AnalyticAt ℂ (rhOriginSpatialDiagonal a x) z by
      unfold rhOriginSpatialDiagonal
      fun_prop).smul analyticAt_const
  · exact (show AnalyticAt ℂ (rhOriginSpatialRemainder a x) z by
      unfold rhOriginSpatialRemainder
      fun_prop).smul analyticAt_const

theorem rhOriginScaledSpatialCore_zero (a : ℝ) {x : ℝ} (hx : 0 < x) :
    rhOriginScaledSpatialCore a x 0 = -(x : ℂ) • rhSigma3Conjugate (rhUpper (rhOriginCauchy a x 0)) := by
  rw [rhSigma3Conjugate_upper, smul_sub, smul_smul]
  unfold rhOriginScaledSpatialCore rhOriginSpatialDiagonal rhOriginSpatialRemainder
  simp only [mul_zero, zero_div, zero_sub, add_zero, rhOriginSpatialMoment_sub_eq_positiveIntegral_zero _ hx]
  rw [rhOriginCauchy_eq_positiveIntegral]
  change _ + _ • originE12 = _
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  ring

private theorem hasDerivAt_rhOriginGauge_spatial (a x : ℝ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (rhOriginGauge a x)
      ((z^2)⁻¹ * rhOriginSpatialDiagonal a x z * rhOriginGauge a x z) z := by
  have hz₀ := Complex.slitPlane_ne_zero hz
  have hP := (Complex.hasStrictDerivAt_cpow_const (c := (a : ℂ)/2) hz).hasDerivAt
  rw [Complex.cpow_sub _ _ hz₀, Complex.cpow_one] at hP
  have hE := (((hasDerivAt_id z).inv hz₀).const_mul (x : ℂ)).cexp
  have h := hE.fun_mul hP
  simp only [Pi.inv_apply, id_eq, div_eq_mul_inv] at h
  unfold rhOriginGauge
  simp only [div_eq_mul_inv]
  refine h.congr_deriv ?_
  unfold rhOriginSpatialDiagonal
  field_simp
  ring

private theorem hasDerivAt_rhSectorFactor_spatial (a : ℝ) {z : ℂ} (hz : z ∈ rhDomain) :
    HasDerivAt (rhSectorFactor a) 0 z := by
  have hu : z.arg ≠ 2 * Real.pi / 3 := by simpa [rhRayAngle] using arg_ne_of_mem_rhDomain hz 0
  have hl : z.arg ≠ -2 * Real.pi / 3 := by simpa [rhRayAngle] using arg_ne_of_mem_rhDomain hz 2
  refine (hasDerivAt_const z (rhSectorFactor a z)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_arg_iff (slit_of_mem_rhDomain hz) hu,
    eventually_arg_lt_iff (slit_of_mem_rhDomain hz) hl] with w hU hL
  simp only [rhSectorFactor, hU, hL]

private theorem hasDerivAt_rhOriginDiagonal_spatial (a x : ℝ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    let G := rhOriginGauge a x
    let D := fun w => rhDiagonal (G w) (G w)⁻¹
    HasDerivAt D ((z^2)⁻¹ • (rhOriginSpatialDiagonal a x z • (rhSigma3 * D z))) z := by
  dsimp only
  let G := rhOriginGauge a x
  let k := (z^2)⁻¹ * rhOriginSpatialDiagonal a x z
  have hG : HasDerivAt G (k * G z) z := hasDerivAt_rhOriginGauge_spatial a x hz
  have hG₀ := rhOriginGauge_ne_zero (a := a) (x := x) (Complex.slitPlane_ne_zero hz)
  have hi : HasDerivAt (fun w => (G w)⁻¹) (-(k * (G z)⁻¹)) z := by
    refine (hG.inv hG₀).congr_deriv ?_
    field_simp
  have he (p q : ℂ) : rhDiagonal p q =
      p • Matrix.single 0 0 (1 : ℂ) + q • (Matrix.single 1 1 (1 : ℂ) : RHMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  have hfun : (fun w => rhDiagonal (G w) (G w)⁻¹) =
      fun w => G w • Matrix.single 0 0 (1 : ℂ) + (G w)⁻¹ • Matrix.single 1 1 (1 : ℂ) :=
    funext (fun w => he (G w) (G w)⁻¹)
  change HasDerivAt (fun w => rhDiagonal (G w) (G w)⁻¹) _ z
  rw [hfun]
  refine ((hG.smul_const (Matrix.single 0 0 (1 : ℂ) : RHMatrix)).fun_add
    (hi.smul_const (Matrix.single 1 1 (1 : ℂ) : RHMatrix))).congr_deriv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [k, G, rhSigma3, rhDiagonal, mul_assoc]

private theorem hasDerivAt_rhUpper_spatial {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun w => rhUpper (f w)) (f' • originE12) z := by
  have he (w : ℂ) : rhUpper w = (1 : RHMatrix) + w • originE12 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhUpper, originE12]
  simp_rw [he]
  simpa only [zero_add] using (hasDerivAt_const z (1 : RHMatrix)).fun_add (hf.smul_const originE12)

/-- The spatial derivative of the explicit factor, with the full scaled coefficient
independent of the choice of sector. -/
theorem hasDerivAt_rhOriginFactor_spatial (a : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z ∈ rhDomain) :
    HasDerivAt (rhOriginFactor a x)
      ((z^2)⁻¹ • (rhOriginScaledSpatialCore a x z * rhOriginFactor a x z)) z := by
  let f := rhOriginCauchy a x
  let G := rhOriginGauge a x
  let U := rhUpper (f z)
  let D := rhDiagonal (G z) (G z)⁻¹
  let S := rhSectorFactor a z
  let k := rhOriginSpatialDiagonal a x z
  let V := (deriv f z • originE12 + (z^2)⁻¹ • (k • (U * rhSigma3))) * D * S
  have hslit := slit_of_mem_rhDomain hz
  have hu := hasDerivAt_rhUpper_spatial
    ((hasDerivAt_rhOriginCauchy_spatial a hx hslit).differentiableAt.hasDerivAt)
  have hd := hasDerivAt_rhOriginDiagonal_spatial a x hslit
  have hs := hasDerivAt_rhSectorFactor_spatial a hz
  have hV : HasDerivAt (rhOriginFactor a x) V z := by
    have hfun := funext (rhOriginFactor_eq_gauge a x)
    rw [hfun]
    refine ((hu.fun_mul hd).fun_mul hs).congr_deriv ?_
    simp only [V, f, U, D, S, G, k, Matrix.mul_zero, add_zero, add_mul,
      smul_mul_assoc, Matrix.mul_smul, Matrix.mul_assoc]
  have hcancel := rhOriginCauchy_spatial_cancel a hx hslit
  have hcore : z^2 • (deriv f z • originE12 + (z^2)⁻¹ • (k • (U * rhSigma3))) =
      rhOriginScaledSpatialCore a x z * U := by
    rw [smul_add, smul_smul, smul_smul (z^2) ((z^2)⁻¹),
      mul_inv_cancel₀ (pow_ne_zero _ hz.1), one_smul]
    change (z^2 * deriv f z) • originE12 + k • (U * rhSigma3) =
      (k • rhSigma3 + rhOriginSpatialRemainder a x z • originE12) * U
    rw [← hcancel]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, U, k, rhSigma3, rhDiagonal, rhUpper, originE12, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hscale : z^2 • V = rhOriginScaledSpatialCore a x z * rhOriginFactor a x z := by
    dsimp only [V]
    rw [← smul_mul_assoc, ← smul_mul_assoc, hcore, rhOriginFactor_eq_gauge]
    simp only [U, f, D, G, S, Matrix.mul_assoc]
  refine hV.congr_deriv ?_
  rw [← hscale, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hz.1), one_smul]

/-- The scaled spatial logarithmic derivative on the original sectors. -/
theorem scaled_rhQuotient_rhOriginFactor_spatial (a : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z ∈ rhDomain) :
    z^2 • rhQuotient (deriv (rhOriginFactor a x) z) (rhOriginFactor a x z) =
      rhOriginScaledSpatialCore a x z := by
  rw [(hasDerivAt_rhOriginFactor_spatial a hx hz).deriv, rhQuotient,
    ← smul_mul_assoc, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hz.1), one_smul,
    Matrix.mul_assoc, Matrix.mul_adjugate, det_rhOriginFactor a x hz.1, one_smul, Matrix.mul_one]

theorem scaled_spatial_logDerivative_rhOriginFactor (a : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z ∈ rhDomain) :
    z^2 • (deriv (rhOriginFactor a x) z * (rhOriginFactor a x z)⁻¹) =
      rhOriginScaledSpatialCore a x z := by
  rw [Matrix.inv_def, det_rhOriginFactor a x hz.1, Ring.inverse_one, one_smul]
  exact scaled_rhQuotient_rhOriginFactor_spatial a hx hz

/-- The holomorphic local extension after multiplying by an analytic left prefactor. -/
def rhOriginScaledSpatialExtension (a x : ℝ) (B : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  rhQuotient (z^2 • deriv B z + B z * rhOriginScaledSpatialCore a x z) (B z)

theorem analyticAt_rhOriginScaledSpatialExtension (a x : ℝ) {B : ℂ → RHMatrix} {z : ℂ}
    (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (rhOriginScaledSpatialExtension a x B) z :=
  analyticAt_rhQuotient (((analyticAt_id.pow 2).smul hB.deriv).add
    (hB.mul (analyticAt_rhOriginScaledSpatialCore a x z))) hB

theorem analyticOnNhd_rhOriginScaledSpatialExtension (a x : ℝ) {B : ℂ → RHMatrix} {S : Set ℂ}
    (hB : AnalyticOnNhd ℂ B S) : AnalyticOnNhd ℂ (rhOriginScaledSpatialExtension a x B) S :=
  fun z hz => analyticAt_rhOriginScaledSpatialExtension a x (hB z hz)

/-- The coefficient of the double pole is the time residue multiplied by (-x). -/
theorem rhOriginScaledSpatialExtension_zero (a : ℝ) {x : ℝ} (hx : 0 < x)
    (B : ℂ → RHMatrix) :
    rhOriginScaledSpatialExtension a x B 0 =
      -(x : ℂ) • rhSigma3Conjugate (B 0 * rhUpper (rhOriginCauchy a x 0)) := by
  unfold rhOriginScaledSpatialExtension
  rw [zero_pow (by decide : 2 ≠ 0), zero_smul, zero_add, rhOriginScaledSpatialCore_zero a hx,
    rhSigma3Conjugate_mul]
  simp only [rhQuotient, Matrix.mul_smul, smul_mul_assoc]

theorem rhOriginScaledSpatialExtension_zero_eq_time (a : ℝ) {x : ℝ} (hx : 0 < x)
    (B Bx : ℂ → RHMatrix) :
    rhOriginScaledSpatialExtension a x B 0 = -(x : ℂ) • rhOriginScaledTimeExtension a x B Bx 0 := by
  rw [rhOriginScaledSpatialExtension_zero a hx B, rhOriginScaledTimeExtension_zero]

/-- The exact left-prefactor formula in the local sectors. -/
theorem scaled_rhQuotient_mul_rhOriginFactor_spatial {a x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z ∈ rhDomain) {B : ℂ → RHMatrix} (hB : DifferentiableAt ℂ B z) :
    z^2 • rhQuotient (deriv (fun w => B w * rhOriginFactor a x w) z)
      (B z * rhOriginFactor a x z) = rhOriginScaledSpatialExtension a x B z := by
  let F := rhOriginFactor a x z
  let K := rhOriginScaledSpatialCore a x z
  have hD := hB.hasDerivAt.fun_mul (hasDerivAt_rhOriginFactor_spatial a hx hz)
  rw [hD.deriv]
  change z^2 • rhQuotient (deriv B z * F + B z * ((z^2)⁻¹ • (K * F))) (B z * F) = _
  have hprod : deriv B z * F + B z * ((z^2)⁻¹ • (K * F)) =
      (deriv B z + (z^2)⁻¹ • (B z * K)) * F := by
    simp only [add_mul, Matrix.mul_smul, smul_mul_assoc, Matrix.mul_assoc]
  rw [hprod, rhQuotient_mul_right _ _ _ (det_rhOriginFactor a x hz.1)]
  unfold rhOriginScaledSpatialExtension rhQuotient
  change z^2 • ((deriv B z + (z^2)⁻¹ • (B z * K)) * (B z).adjugate) =
    (z^2 • deriv B z + B z * K) * (B z).adjugate
  rw [← smul_mul_assoc, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hz.1), one_smul]

/-- The scaled logarithmic derivative converges uniformly through the sectorial approaches to zero. -/
theorem tendsto_scaled_rhQuotient_rhOriginFactor_spatial {a x : ℝ} (hx : 0 < x)
    {B : ℂ → RHMatrix} (hB : AnalyticAt ℂ B 0) :
    Tendsto (fun z => z^2 • rhQuotient (deriv (fun w => B w * rhOriginFactor a x w) z)
      (B z * rhOriginFactor a x z)) (𝓝[rhDomain] (0 : ℂ))
        (𝓝 (-(x : ℂ) • rhSigma3Conjugate (B 0 * rhUpper (rhOriginCauchy a x 0)))) := by
  have he := (analyticAt_rhOriginScaledSpatialExtension a x hB).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := rhDomain))
  rw [rhOriginScaledSpatialExtension_zero a hx B] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin (s := rhDomain),
    hB.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds (s := rhDomain))] with z hz ha
  exact (scaled_rhQuotient_mul_rhOriginFactor_spatial hx hz ha.differentiableAt).symm

end PainleveOrthogonalSymplectic
