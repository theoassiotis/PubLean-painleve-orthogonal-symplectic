module

public import PainleveOrthogonalSymplectic.RHMatchingGlobalTime
import all PainleveOrthogonalSymplectic.RHOriginCircle
import all PainleveOrthogonalSymplectic.RHOriginParameter
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.Prod
import all PainleveOrthogonalSymplectic.RHMatchingCircle
import Mathlib.Tactic

/-! Complex positive-half-plane time for the matching-circle defect.

The positive real part of time gives an integrable majorant at the origin.
Subtracting the density at the center of the local spatial interval controls
the Cauchy integral uniformly as the argument approaches the cut. This gives
holomorphic matrix L∞ data in complex time by uniform Cauchy estimates and
therefore real analytic matching data on the positive time axis.
-/

open Complex Filter MeasureTheory Set
open scoped Classical ENNReal Topology Matrix Matrix.Norms.Operator

open private cauchyTimeDenom_pos cauchyTimeDenom_separation rhOriginPositiveDensity_antitone
  rhOriginPositiveDensity_nonneg exists_uniform_cauchyTimeDenom_separation
  exists_uniform_rhOriginCauchyPrefactor_bound from PainleveOrthogonalSymplectic.RHOriginParameter
open private norm_shiftedResolvent_integral_symmetric sphere_far_subset_slit
  from PainleveOrthogonalSymplectic.RHOriginCircle

open private norm_rhEntry_le from PainleveOrthogonalSymplectic.RHMatchingCircle

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The positive-axis density in the origin Cauchy integral at complex time. -/
def rhOriginComplexTimeDensity (a : ℝ) (τ : ℂ) (v : ℝ) : ℂ :=
  (v ^ a : ℝ) * Complex.exp (-(v : ℂ) - 2 * τ / (v : ℂ))

private theorem measurable_rhOriginComplexTimeDensity (s : ℝ) (τ : ℂ) :
    Measurable (rhOriginComplexTimeDensity s τ) := by
  unfold rhOriginComplexTimeDensity
  exact (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const s)).mul
    (Complex.continuous_exp.measurable.comp
      (Complex.continuous_ofReal.measurable.neg.sub
        (measurable_const.div Complex.continuous_ofReal.measurable)))

theorem norm_rhOriginComplexTimeDensity (s : ℝ) (τ : ℂ) {v : ℝ} (hv : 0 < v) :
    ‖rhOriginComplexTimeDensity s τ v‖ = rhOriginPositiveDensity s τ.re v := by
  rw [rhOriginComplexTimeDensity, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hv.le _),
    Complex.norm_exp, rhOriginPositiveDensity]
  congr 2
  simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]

theorem rhOriginComplexTimeDensity_ofReal (s x v : ℝ) :
    rhOriginComplexTimeDensity s (x : ℂ) v = (rhOriginPositiveDensity s x v : ℂ) := by
  unfold rhOriginComplexTimeDensity rhOriginPositiveDensity
  push_cast
  rfl

private theorem hasDerivAt_rhOriginComplexTimeDensity (s : ℝ) {v : ℝ} (hv : 0 < v) (τ : ℂ) :
    HasDerivAt (fun w => rhOriginComplexTimeDensity s w v)
      ((-2 : ℂ) * rhOriginComplexTimeDensity (s - 1) τ v) τ := by
  have h := ((((hasDerivAt_id τ).const_mul (2 : ℂ)).div_const (v : ℂ)).const_sub
    (-(v : ℂ))).cexp.const_mul ((v ^ s : ℝ) : ℂ)
  have hPow : ((v ^ (s - 1) : ℝ) : ℂ) = ((v ^ s : ℝ) : ℂ) / (v : ℂ) := by
    rw [Real.rpow_sub hv, Real.rpow_one, Complex.ofReal_div]
  convert h using 1
  · rfl
  · simp only [rhOriginComplexTimeDensity, hPow, mul_one, id_eq]
    ring

private def complexWeightResolvent (W : ℝ → ℂ) (ξ : ℂ) (v : ℝ) : ℂ :=
  W v / ((v : ℂ) + ξ)

private theorem integrableOn_complexWeightResolvent_of_separated {W : ℝ → ℂ}
    (hW : IntegrableOn W (Ioi 0)) {ξ : ℂ} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ v > (0 : ℝ), d ≤ ‖(v : ℂ) + ξ‖) :
    IntegrableOn (complexWeightResolvent W ξ) (Ioi 0) := by
  have hM : AEStronglyMeasurable (complexWeightResolvent W ξ) (volume.restrict (Ioi 0)) :=
    (hW.aemeasurable.div (Complex.continuous_ofReal.measurable.add_const ξ).aemeasurable).aestronglyMeasurable
  refine (hW.norm.div_const d).mono' hM ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  rw [complexWeightResolvent, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hd (hsep v hv)

private theorem integral_complexWeightResolvent_norm_le_of_separated {W : ℝ → ℂ}
    (hW : IntegrableOn W (Ioi 0)) {ξ : ℂ} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ v > (0 : ℝ), d ≤ ‖(v : ℂ) + ξ‖) :
    ‖∫ v : ℝ in Ioi 0, complexWeightResolvent W ξ v‖ ≤ ((∫ v : ℝ in Ioi 0, ‖W v‖) / d) := by
  rw [← integral_div]
  apply (norm_integral_le_integral_norm _).trans
  refine setIntegral_mono_on (integrableOn_complexWeightResolvent_of_separated hW hd hsep).norm
    (hW.norm.div_const d) measurableSet_Ioi fun v hv => ?_
  rw [complexWeightResolvent, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hd (hsep v hv)

private theorem integrableOn_rhOriginComplexTimeDensity {τ : ℂ} (hτ : 0 < τ.re) (s : ℝ) :
    IntegrableOn (rhOriginComplexTimeDensity s τ) (Ioi 0) := by
  apply (integrable_norm_iff (measurable_rhOriginComplexTimeDensity s τ).aestronglyMeasurable).mp
  apply (integrableOn_rhOriginPositiveDensity_of_pos s hτ).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact (norm_rhOriginComplexTimeDensity s τ hv).symm

/-- The origin integral, without its spectral prefactor, at complex time. -/
def rhOriginComplexTimeIntegral (a : ℝ) (τ ξ : ℂ) : ℂ :=
  ∫ v : ℝ in Ioi 0, rhOriginComplexTimeDensity a τ v / ((v : ℂ) + ξ)

/-- The actual time jets at complex time, with the same spectral normalization
as the real-time origin integral. -/
def rhOriginCauchyComplexTimeJet (a : ℝ) (k : ℕ) (τ ξ : ℂ) : ℂ :=
  -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I)) * (-2 : ℂ) ^ k *
    rhOriginComplexTimeIntegral (a - k) τ ξ

theorem rhOriginCauchyComplexTimeJet_ofReal (a : ℝ) (k : ℕ) (x : ℝ) (ξ : ℂ) :
    rhOriginCauchyComplexTimeJet a k (x : ℂ) ξ = rhOriginCauchyTimeJet a k x ξ := by
  simp only [rhOriginCauchyComplexTimeJet, rhOriginCauchyTimeJet, rhOriginComplexTimeIntegral,
    rhOriginPositiveIntegral, rhOriginComplexTimeDensity_ofReal]

private theorem hasDerivAt_rhOriginComplexTimeIntegral (s : ℝ) {τ ξ : ℂ} (hτ : 0 < τ.re)
    (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (fun w => rhOriginComplexTimeIntegral s w ξ)
      ((-2 : ℂ) * rhOriginComplexTimeIntegral (s - 1) τ ξ) τ := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let lo := τ.re / 2
  let d := max ξ.re |ξ.im|
  let F (w : ℂ) := complexWeightResolvent (rhOriginComplexTimeDensity s w) ξ
  let G (w : ℂ) (v : ℝ) := (-2 : ℂ) * complexWeightResolvent (rhOriginComplexTimeDensity (s - 1) w) ξ v
  let S : Set ℂ := {w | lo < w.re}
  let B (v : ℝ) := 2 * rhOriginPositiveDensity (s - 1) lo v / d
  have hlo : 0 < lo := half_pos hτ
  have hd : 0 < d := cauchyTimeDenom_pos hξ
  have hsep (v : ℝ) (hv : 0 < v) : d ≤ ‖(v : ℂ) + ξ‖ := cauchyTimeDenom_separation ξ hv.le
  have hS : S ∈ 𝓝 τ := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hτ)
  have hF (w : ℂ) {hRe : 0 < w.re} : Integrable (F w) μ :=
    integrableOn_complexWeightResolvent_of_separated (integrableOn_rhOriginComplexTimeDensity hRe s) hd hsep
  have hG : AEStronglyMeasurable (G τ) μ :=
    ((integrableOn_complexWeightResolvent_of_separated
      (integrableOn_rhOriginComplexTimeDensity hτ (s - 1)) hd hsep).const_mul _).aestronglyMeasurable
  have hB : Integrable B μ := ((integrableOn_rhOriginPositiveDensity_of_pos (s - 1) hlo).const_mul 2).div_const d
  have hBd : ∀ᵐ v ∂μ, ∀ w ∈ S, ‖G w v‖ ≤ B v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    intro w hw
    change lo < w.re at hw
    have hN := norm_rhOriginComplexTimeDensity (s - 1) w hv
    change ‖(-2 : ℂ) * complexWeightResolvent (rhOriginComplexTimeDensity (s - 1) w) ξ v‖ ≤
      2 * rhOriginPositiveDensity (s - 1) lo v / d
    rw [complexWeightResolvent, norm_mul, norm_div, hN, norm_neg, Complex.norm_ofNat, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (div_le_div_of_nonneg_left (rhOriginPositiveDensity_nonneg _ _ hv.le) hd (hsep v hv)).trans
      (div_le_div_of_nonneg_right (rhOriginPositiveDensity_antitone _ hv hw.le) hd.le)
  have hDeriv : ∀ᵐ v ∂μ, ∀ w ∈ S, HasDerivAt (F · v) (G w v) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    intro w _
    simpa only [F, G, complexWeightResolvent, div_eq_mul_inv, mul_assoc] using
      (hasDerivAt_rhOriginComplexTimeDensity s hv w).div_const ((v : ℂ) + ξ)
  have hMeas : ∀ᶠ w in 𝓝 τ, AEStronglyMeasurable (F w) μ := by
    filter_upwards [hS] with w hw
    exact (hF w (hRe := hlo.trans hw)).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hS hMeas (hF τ (hRe := hτ)) hG hBd hB hDeriv).2
  rw [show (∫ v, G τ v ∂μ) = (-2 : ℂ) * rhOriginComplexTimeIntegral (s - 1) τ ξ by
    simp only [G, integral_const_mul, rhOriginComplexTimeIntegral, complexWeightResolvent, μ]] at h
  simpa only [rhOriginComplexTimeIntegral, F, complexWeightResolvent, μ] using h

theorem hasDerivAt_rhOriginCauchyComplexTimeJet (a : ℝ) (k : ℕ)
    {τ ξ : ℂ} (hτ : 0 < τ.re) (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (fun w => rhOriginCauchyComplexTimeJet a k w ξ)
      (rhOriginCauchyComplexTimeJet a (k + 1) τ ξ) τ := by
  let p := -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I))
  have h := (hasDerivAt_rhOriginComplexTimeIntegral (a - k) hτ hξ).const_mul (p * (-2 : ℂ) ^ k)
  convert h using 1
  · rfl
  · simp only [rhOriginCauchyComplexTimeJet, Nat.cast_add, Nat.cast_one, pow_succ, p]
    rw [show a - ((k : ℝ) + 1) = a - k - 1 by ring]
    ring

private theorem norm_complexWeightResolvent_integral_middle_le {W : ℝ → ℂ}
    (hW : IntegrableOn W (Ioi 0)) {ξ : ℂ} (hξ : ξ.im ≠ 0)
    {r d L B : ℝ} (hr : r = -ξ.re) (hd : 0 < d) (hp : 0 ≤ r - d) (hL₀ : 0 ≤ L)
    (hL : ∀ v ∈ Ioc (r - d) (r + d), ‖W v - W r‖ ≤ L * |v - r|) (hB : ‖W r‖ ≤ B) :
    ‖∫ v : ℝ in Ioc (r - d) (r + d), complexWeightResolvent W ξ v‖ ≤
      2 * d * L + (2 * Real.pi) * B := by
  let S := Ioc (r - d) (r + d)
  let F := complexWeightResolvent W ξ
  let V (v : ℝ) := ((v : ℂ) + ξ)⁻¹
  let A (v : ℝ) := (W v - W r) / ((v : ℂ) + ξ)
  have hF : IntegrableOn F S :=
    (integrableOn_complexWeightResolvent_of_separated hW (abs_pos.mpr hξ) (fun v _ => by
      simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using
        Complex.abs_im_le_norm ((v : ℂ) + ξ))).mono_set (fun v hv => hp.trans_lt hv.1)
  have hV : IntegrableOn V S := by
    have hc : Continuous V := (Complex.continuous_ofReal.add continuous_const).inv₀ fun v =>
      Complex.slitPlane_ne_zero (Or.inr (by simpa using hξ))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (v : ℝ) : A v = F v - W r * V v := by
    simp only [A, F, V, complexWeightResolvent, div_eq_mul_inv, sub_mul]
  have hA : IntegrableOn A S :=
    (hF.sub (hV.const_mul _)).congr_fun (fun v _ => (he v).symm) measurableSet_Ioc
  have hSplit : (∫ v in S, F v) = (∫ v in S, A v) + W r * ∫ v in S, V v := by
    rw [← integral_const_mul, ← integral_add hA (hV.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioc fun v _ => by rw [he, sub_add_cancel]
  have hAL : ‖∫ v in S, A v‖ ≤ 2 * d * L := by
    have hfinite : volume S ≠ ⊤ := by dsimp only [S]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hpoint (v : ℝ) (hv : v ∈ S) : ‖A v‖ ≤ L := by
      have hsep := Complex.abs_re_le_norm ((v : ℂ) + ξ)
      have hre : v + ξ.re = v - r := by rw [hr]; ring
      rw [Complex.add_re, Complex.ofReal_re, hre] at hsep
      have hIm : |ξ.im| ≤ ‖(v : ℂ) + ξ‖ := by simpa using Complex.abs_im_le_norm ((v : ℂ) + ξ)
      have hpos := (abs_pos.mpr hξ).trans_le hIm
      dsimp only [A]
      rw [norm_div, div_le_iff₀ hpos]
      exact (hL v hv).trans (mul_le_mul_of_nonneg_left hsep hL₀)
    calc
      _ ≤ ∫ v in S, ‖A v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _v : ℝ in S, L := setIntegral_mono_on hA.norm (integrableOn_const hfinite) measurableSet_Ioc hpoint
      _ = _ := by
        rw [setIntegral_const]
        change volume.real (Ioc (r - d) (r + d)) • L = _
        rw [Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ r + d - (r - d)), smul_eq_mul]
        ring
  have hVL := norm_shiftedResolvent_integral_symmetric hξ hr hd
  change ‖∫ v in S, F v‖ ≤ _
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add hAL ?_)
  rw [norm_mul, mul_comm (2 * Real.pi) B]
  exact mul_le_mul hB hVL (norm_nonneg _) ((norm_nonneg _).trans hB)

private theorem norm_complexWeightResolvent_near_le {W : ℝ → ℂ}
    (hW : IntegrableOn W (Ioi 0)) {ξ : ℂ} (hξ : ξ.im ≠ 0)
    {r d L B : ℝ} (hr : r = -ξ.re) (hd : 0 < d) (hp : 0 ≤ r - d) (hL₀ : 0 ≤ L)
    (hL : ∀ v ∈ Ioc (r - d) (r + d), ‖W v - W r‖ ≤ L * |v - r|) (hB : ‖W r‖ ≤ B) :
    ‖∫ v : ℝ in Ioi 0, complexWeightResolvent W ξ v‖ ≤
      ((∫ v : ℝ in Ioi 0, ‖W v‖) / d) + (2 * d * L + (2 * Real.pi) * B) := by
  let S := Ioc (r - d) (r + d)
  let F := complexWeightResolvent W ξ
  have hS : S ⊆ Ioi (0 : ℝ) := fun v hv => hp.trans_lt hv.1
  have hF : IntegrableOn F (Ioi 0) :=
    integrableOn_complexWeightResolvent_of_separated hW (abs_pos.mpr hξ)
      (fun v _ => by simpa using Complex.abs_im_le_norm ((v : ℂ) + ξ))
  have hOuter : ‖∫ v : ℝ in Ioi 0 \ S, F v‖ ≤ ((∫ v : ℝ in Ioi 0, ‖W v‖) / d) := by
    rw [← integral_div]
    apply (norm_integral_le_integral_norm _).trans
    have hFn : IntegrableOn (fun v => ‖F v‖) (Ioi 0) := hF.norm
    have hW' : IntegrableOn (fun v => ‖W v‖ / d) (Ioi 0) := hW.norm.div_const d
    apply (setIntegral_mono_on (hFn.mono_set sdiff_subset) (hW'.mono_set sdiff_subset)
      (measurableSet_Ioi.diff measurableSet_Ioc) ?_).trans
      (setIntegral_mono_set hW' (ae_of_all _ fun _ => div_nonneg (norm_nonneg _) hd.le)
        (ae_of_all _ fun _ h => h.1))
    intro v hv
    have hsep : d ≤ ‖(v : ℂ) + ξ‖ := by
      have habs : |v - r| ≤ ‖(v : ℂ) + ξ‖ := by
        have h := Complex.abs_re_le_norm ((v : ℂ) + ξ)
        rw [Complex.add_re, Complex.ofReal_re, show v + ξ.re = v - r by rw [hr]; ring] at h
        exact h
      refine le_trans ?_ habs
      by_contra! hh
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hh
      exact hv.2 ⟨by linarith, by linarith⟩
    simp only [F, complexWeightResolvent, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd hsep
  have he : (∫ v in Ioi 0, F v) = (∫ v in Ioi 0 \ S, F v) + ∫ v in S, F v := by
    calc
      _ = ∫ v in (Ioi 0 \ S) ∪ S, F v := by rw [sdiff_union_of_subset hS]
      _ = _ := setIntegral_union disjoint_sdiff_left measurableSet_Ioc
        (hF.mono_set sdiff_subset) (hF.mono_set hS)
  change ‖∫ v in Ioi 0, F v‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hOuter
    (norm_complexWeightResolvent_integral_middle_le hW hξ hr hd hp hL₀ hL hB))

private theorem norm_complexWeightResolvent_near_on_circle {R : ℝ} (hR : 0 < R) {ξ : ℂ}
    (hξ : ξ ∈ Metric.sphere 0 R) (hslit : ξ ∈ Complex.slitPlane) (hre : ξ.re < -(3 * R / 4))
    {W : ℝ → ℂ} (hW : IntegrableOn W (Ioi 0)) {L B : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ v ∈ Icc (R / 2) (3 * R / 2), ∀ w ∈ Icc (R / 2) (3 * R / 2),
      ‖W v - W w‖ ≤ L * |v - w|) (hB : ∀ v ∈ Icc (R / 2) (3 * R / 2), ‖W v‖ ≤ B) :
    ‖∫ v : ℝ in Ioi 0, complexWeightResolvent W ξ v‖ ≤
      (∫ v : ℝ in Ioi 0, ‖W v‖) / (R / 4) + (2 * (R / 4) * L + (2 * Real.pi) * B) := by
  have hnorm : ‖ξ‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hξ
  have him : ξ.im ≠ 0 := (Complex.mem_slitPlane_iff.mp hslit).resolve_left (by linarith)
  let r := -ξ.re
  have hr₀ : 3 * R / 4 ≤ r := by dsimp only [r]; linarith
  have hr₁ : r ≤ R := (neg_le_abs ξ.re).trans ((Complex.abs_re_le_norm ξ).trans hnorm.le)
  have hp : 0 ≤ r - R / 4 := by linarith
  have hrI : r ∈ Icc (R / 2) (3 * R / 2) := ⟨by linarith, by linarith⟩
  have hSI : Ioc (r - R / 4) (r + R / 4) ⊆ Icc (R / 2) (3 * R / 2) := by
    intro v hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  exact norm_complexWeightResolvent_near_le hW him (r := r) (d := R / 4)
    rfl (by positivity) hp hL₀ (fun v hv => hL v (hSI hv) r hrI) (hB r hrI)

private def originComplexDensitySpaceDerivative (s : ℝ) (τ : ℂ) (v : ℝ) : ℂ :=
  ((s : ℂ) * (v ^ (s - 1) : ℝ) + (v ^ s : ℝ) * (-1 + 2 * τ / (v : ℂ) ^ 2)) *
    Complex.exp (-(v : ℂ) - 2 * τ / (v : ℂ))

private theorem hasDerivAt_originComplexDensity_space (s : ℝ) (τ : ℂ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (rhOriginComplexTimeDensity s τ) (originComplexDensitySpaceDerivative s τ v) v := by
  have hE : HasDerivAt (fun w : ℂ => -w - 2 * τ / w) (-1 + 2 * τ / (v : ℂ) ^ 2) (v : ℂ) := by
    have he := (hasDerivAt_neg' (v : ℂ)).fun_sub
      ((hasDerivAt_inv (Complex.ofReal_ne_zero.mpr hv.ne')).const_mul (2 * τ))
    simpa only [div_eq_mul_inv, mul_neg, sub_neg_eq_add] using he
  have hP := (Real.hasDerivAt_rpow_const (p := s) (Or.inl hv.ne')).ofReal_comp
  convert hP.fun_mul hE.comp_ofReal.cexp using 1
  · rfl
  · simp only [originComplexDensitySpaceDerivative, Complex.ofReal_mul]
    ring

private theorem exists_originComplexDensity_local_bounds (s : ℝ) {M b c : ℝ} (hb : 0 < b) :
    ∃ L > (0 : ℝ), ∀ τ : ℂ, ‖τ‖ ≤ M →
      (∀ v ∈ Icc b c, ‖rhOriginComplexTimeDensity s τ v‖ ≤ L) ∧
      ∀ v ∈ Icc b c, ∀ w ∈ Icc b c,
        ‖rhOriginComplexTimeDensity s τ v - rhOriginComplexTimeDensity s τ w‖ ≤ L * |v - w| := by
  let K : Set (ℂ × ℝ) := Metric.closedBall 0 M ×ˢ Icc b c
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hV : ContinuousOn (fun p : ℂ × ℝ => (p.2 : ℂ)) K :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn
  have hX : ContinuousOn (fun p : ℂ × ℝ => p.1) K := continuous_fst.continuousOn
  have hV₀ (p : ℂ × ℝ) (hp : p ∈ K) : 0 < p.2 := hb.trans_le hp.2.1
  have hVN (p : ℂ × ℝ) (hp : p ∈ K) : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hV₀ p hp).ne'
  have hPow (q : ℝ) : ContinuousOn (fun p : ℂ × ℝ => ((p.2 ^ q : ℝ) : ℂ)) K := by
    apply Complex.continuous_ofReal.comp_continuousOn
    intro p hp
    exact ((Real.continuousAt_rpow_const p.2 q (Or.inl (hV₀ p hp).ne')).comp
      continuous_snd.continuousAt).continuousWithinAt
  have hE : ContinuousOn (fun p : ℂ × ℝ => Complex.exp (-(p.2 : ℂ) - 2 * p.1 / (p.2 : ℂ))) K :=
    Complex.continuous_exp.comp_continuousOn (hV.neg.sub ((hX.const_mul 2).div hV hVN))
  have hF : ContinuousOn (fun p : ℂ × ℝ => rhOriginComplexTimeDensity s p.1 p.2) K :=
    (hPow s).mul hE
  have hA : ContinuousOn (fun p : ℂ × ℝ => -1 + 2 * p.1 / (p.2 : ℂ) ^ 2) K :=
    ((hX.const_mul 2).div (hV.pow 2) (fun p hp => pow_ne_zero _ (hVN p hp))).const_add (-1)
  have hD : ContinuousOn (fun p : ℂ × ℝ => originComplexDensitySpaceDerivative s p.1 p.2) K :=
    (((hPow (s - 1)).const_mul (s : ℂ)).add ((hPow s).mul hA)).mul hE
  obtain ⟨L₀, hL₀⟩ := ((hK.image_of_continuousOn hF).isBounded).exists_norm_le
  obtain ⟨L₁, hL₁⟩ := ((hK.image_of_continuousOn hD).isBounded).exists_norm_le
  let L := max (max L₀ L₁) 1
  refine ⟨L, zero_lt_one.trans_le (le_max_right _ _), fun τ hτ => ⟨?_, ?_⟩⟩
  · intro v hv
    have hIn : (τ, v) ∈ K := ⟨by simpa using hτ, hv⟩
    exact (hL₀ _ ⟨(τ, v), hIn, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro v hv w hw
    have hDiff (u : ℝ) (hu : u ∈ Icc b c) :
        HasDerivWithinAt (rhOriginComplexTimeDensity s τ) (originComplexDensitySpaceDerivative s τ u)
          (Icc b c) u :=
      (hasDerivAt_originComplexDensity_space s τ (hb.trans_le hu.1)).hasDerivWithinAt
    have hBd (u : ℝ) (hu : u ∈ Icc b c) : ‖originComplexDensitySpaceDerivative s τ u‖ ≤ L := by
      have hIn : (τ, u) ∈ K := ⟨by simpa using hτ, hu⟩
      exact (hL₁ _ ⟨(τ, u), hIn, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    simpa only [Real.norm_eq_abs] using
      (convex_Icc b c).norm_image_sub_le_of_norm_hasDerivWithin_le hDiff hBd hw hv

/-- Uniform complex time-jet bounds on a fixed slit circle for bounded time
bounded away from the imaginary axis. No angular margin at the cut is required. -/
theorem exists_norm_rhOriginCauchyComplexTimeJet_le_on_circle (a : ℝ) (k : ℕ)
    {R lo M : ℝ} (hR : 0 < R) (hlo : 0 < lo) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ τ : ℂ, lo ≤ τ.re → ‖τ‖ ≤ M → ‖rhOriginCauchyComplexTimeJet a k τ ξ‖ ≤ C := by
  let K := Metric.sphere (0 : ℂ) R ∩ {z : ℂ | -(3 * R / 4) ≤ z.re}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨d, hd, hsep⟩ := exists_uniform_cauchyTimeDenom_separation hK (sphere_far_subset_slit hR)
  obtain ⟨A, hA, hAbd⟩ := exists_uniform_rhOriginCauchyPrefactor_bound (isCompact_sphere (0 : ℂ) R)
  obtain ⟨L, hL, hLoc⟩ := exists_originComplexDensity_local_bounds (a - k)
    (M := M) (b := R / 2) (c := 3 * R / 2) (half_pos hR)
  let B := ‖∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (a - k) lo v‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let N := B / (R / 4) + (2 * (R / 4) * L + (2 * Real.pi) * L)
  let C := A * (2 : ℝ) ^ k * max (B / d) N
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (mul_pos hA (by positivity)) ((div_pos hB hd).trans_le (le_max_left _ _))
  refine ⟨C, hC, fun ξ hξ hslit τ hτ hM => ?_⟩
  let W := rhOriginComplexTimeDensity (a - k) τ
  have hW : IntegrableOn W (Ioi 0) := integrableOn_rhOriginComplexTimeDensity (hlo.trans_le hτ) _
  have hWnorm : IntegrableOn (fun v => ‖W v‖) (Ioi 0) := hW.norm
  have hMass : (∫ v : ℝ in Ioi 0, ‖W v‖) ≤ B := by
    have hMono := setIntegral_mono_on hWnorm (integrableOn_rhOriginPositiveDensity_of_pos (a - k) hlo)
      measurableSet_Ioi (fun v hv => by
        rw [show ‖W v‖ = rhOriginPositiveDensity (a - k) τ.re v from norm_rhOriginComplexTimeDensity _ _ hv]
        exact rhOriginPositiveDensity_antitone (a - k) hv hτ)
    exact hMono.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hRes : ‖rhOriginComplexTimeIntegral (a - k) τ ξ‖ ≤ max (B / d) N := by
    change ‖∫ v : ℝ in Ioi 0, complexWeightResolvent W ξ v‖ ≤ _
    by_cases hFar : -(3 * R / 4) ≤ ξ.re
    · exact (integral_complexWeightResolvent_norm_le_of_separated hW hd (hsep ξ ⟨hξ, hFar⟩)).trans
        ((div_le_div_of_nonneg_right hMass hd.le).trans (le_max_left _ _))
    · obtain ⟨hVal, hLip⟩ := hLoc τ hM
      have hNear := norm_complexWeightResolvent_near_on_circle hR hξ hslit (lt_of_not_ge hFar)
        hW hL.le hLip hVal
      exact hNear.trans ((add_le_add (div_le_div_of_nonneg_right hMass (by positivity : 0 ≤ R / 4))
        le_rfl).trans (le_max_right _ _))
  calc
    _ = ‖-(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I))‖ * (2 : ℝ) ^ k *
        ‖rhOriginComplexTimeIntegral (a - k) τ ξ‖ := by simp [rhOriginCauchyComplexTimeJet, norm_pow]
    _ ≤ C := mul_le_mul (mul_le_mul_of_nonneg_right (hAbd ξ hξ) (by positivity)) hRes
      (norm_nonneg _) (by positivity)

private theorem measurable_rhOriginCauchyComplexTimeJet (a : ℝ) (k : ℕ) (τ : ℂ) :
    Measurable (rhOriginCauchyComplexTimeJet a k τ) := by
  have hM : Measurable (fun p : ℂ × ℝ => rhOriginComplexTimeDensity (a - k) τ p.2 /
      ((p.2 : ℂ) + p.1)) :=
    ((measurable_rhOriginComplexTimeDensity (a - k) τ).comp measurable_snd).div
      ((Complex.continuous_ofReal.measurable.comp measurable_snd).add measurable_fst)
  have hI : Measurable (rhOriginComplexTimeIntegral (a - k) τ) :=
    (hM.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
  have hP : Continuous (fun ξ : ℂ => -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (-2 : ℂ) ^ k) := by fun_prop
  exact hP.measurable.mul hI

/-- The cutoff angular perturbation with complex time. Its value at the
excluded cut point is fixed, as for the real-time representative. -/
def relativeCircleComplexTimeJump {T : ℝ} (A : ℂ → RHMatrix) (a R : ℝ)
    (τ : ℂ) (t : AddCircle T) : RHMatrix :=
  let z := circleRadialPoint R t
  if z ∈ Metric.ball 0 1 ∩ Complex.slitPlane then
    A z * rhMatchingCore (rhOriginCauchy a 0 z) (rhOriginCauchyComplexTimeJet a 0 τ z) (τ / z) *
      (A z).adjugate - 1
  else 0

theorem relativeCircleComplexTimeJump_ofReal {T : ℝ} (A : ℂ → RHMatrix) (a R x : ℝ)
    (t : AddCircle T) : relativeCircleComplexTimeJump A a R (x : ℂ) t = relativeCircleJump A a x R t := by
  unfold relativeCircleComplexTimeJump relativeCircleJump
  dsimp only
  split_ifs with hz
  · rw [rhOriginCauchyComplexTimeJet_ofReal, rhOriginCauchyTimeJet_zero,
      rhLocalTheta_jump_eq_conj a x (Complex.slitPlane_ne_zero hz.2)]
  · rfl

private theorem measurable_relativeCircleComplexTimeJump_entry {T : ℝ} {A : ℂ → RHMatrix}
    {a R : ℝ} (ha : -1 < a) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (τ : ℂ) (i j : Fin 2) :
    Measurable (fun t : AddCircle T => relativeCircleComplexTimeJump A a R τ t i j) := by
  let U := Metric.ball (0 : ℂ) 1 ∩ Complex.slitPlane
  have hU : MeasurableSet U := (Metric.isOpen_ball.inter Complex.isOpen_slitPlane).measurableSet
  let f : U → ℂ := fun z => rhOriginCauchy a 0 (z : ℂ)
  let g : U → ℂ := fun z => rhOriginCauchyComplexTimeJet a 0 τ (z : ℂ)
  let w : U → ℂ := fun z => τ / (z : ℂ)
  have hf : Measurable f :=
    ((analyticOnNhd_rhOriginCauchy ha le_rfl).continuousOn.mono
      (inter_subset_right : U ⊆ Complex.slitPlane)).domRestrict.measurable
  have hg : Measurable g := (measurable_rhOriginCauchyComplexTimeJet a 0 τ).comp measurable_subtype_coe
  have hw : Measurable w := measurable_const.div measurable_subtype_coe
  let Q (z : U) := rhMatchingCore (f z) (g z) (w z)
  have hQ (l m : Fin 2) : Measurable (fun z => Q z l m) := by
    have hp := Complex.continuous_exp.measurable.comp hw
    have hm := Complex.continuous_exp.measurable.comp hw.neg
    fin_cases l <;> fin_cases m <;> simp only [Q, rhMatchingCore, Matrix.of_apply]
    · exact hp
    · exact (hg.mul hm).sub (hf.mul hp)
    · exact measurable_const
    · exact hm
  have hAc : Continuous (fun z : U => A z) := (hA.continuousOn.mono inter_subset_left).domRestrict
  have hAdj : Continuous (fun z : U => (A z).adjugate) := continuous_id.matrix_adjugate.comp hAc
  have hAij (l m : Fin 2) : Measurable (fun z : U => A z l m) :=
    ((rhEntryCLM l m).continuous.comp hAc).measurable
  have hAdjij (l m : Fin 2) : Measurable (fun z : U => (A z).adjugate l m) :=
    ((rhEntryCLM l m).continuous.comp hAdj).measurable
  let P (z : U) := (A z * Q z * (A z).adjugate - 1) i j
  have hP : Measurable P := by
    simp only [P, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    exact (((((hAij i 0).mul (hQ 0 0)).add ((hAij i 1).mul (hQ 1 0))).mul (hAdjij 0 j)).add
      ((((hAij i 0).mul (hQ 0 1)).add ((hAij i 1).mul (hQ 1 1))).mul (hAdjij 1 j))).sub measurable_const
  let F : ℂ → ℂ := Function.extend (Subtype.val : U → ℂ) P (fun _ => 0)
  have hF : Measurable F := (MeasurableEmbedding.subtype_coe hU).measurable_extend hP measurable_const
  convert hF.comp (continuous_circleRadialPoint R (T := T)).measurable using 1
  funext t
  let z := circleRadialPoint R t
  change relativeCircleComplexTimeJump A a R τ t i j = F z
  by_cases hz : z ∈ U
  · rw [show F z = P ⟨z, hz⟩ from Subtype.val_injective.extend_apply P _ ⟨z, hz⟩]
    simp only [relativeCircleComplexTimeJump, ← show z = circleRadialPoint R t from rfl,
      ite_eq_left (show z ∈ Metric.ball 0 1 ∩ Complex.slitPlane from hz)]
    rfl
  · have hh : ¬ ∃ y : U, (y : ℂ) = z := by rintro ⟨y, hy⟩; exact hz (hy ▸ y.2)
    rw [show F z = 0 from Function.extend_apply' P (fun _ => 0) z hh]
    simp only [relativeCircleComplexTimeJump, ← show z = circleRadialPoint R t from rfl,
      ite_eq_right (show z ∉ Metric.ball 0 1 ∩ Complex.slitPlane from hz), Matrix.zero_apply]

private theorem analyticAt_relativeCircleComplexTimeJump_entry {T : ℝ}
    (A : ℂ → RHMatrix) (a R : ℝ) (t : AddCircle T) (i j : Fin 2) {τ : ℂ} (hτ : 0 < τ.re) :
    AnalyticAt ℂ (fun w => relativeCircleComplexTimeJump A a R w t i j) τ := by
  let z := circleRadialPoint R t
  by_cases hz : z ∈ Metric.ball 0 1 ∩ Complex.slitPlane
  · have hF : AnalyticAt ℂ (fun w => rhOriginCauchyComplexTimeJet a 0 w z) τ := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hτ] with w hw
      exact (hasDerivAt_rhOriginCauchyComplexTimeJet a 0 hw hz.2).differentiableAt
    have hdiv : AnalyticAt ℂ (fun w : ℂ => w / z) τ :=
      analyticAt_id.div analyticAt_const (Complex.slitPlane_ne_zero hz.2)
    have hp : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w / z)) τ := hdiv.cexp
    have hm : AnalyticAt ℂ (fun w : ℂ => Complex.exp (-(w / z))) τ := hdiv.neg.cexp
    have hQ : AnalyticAt ℂ (fun w => rhMatchingCore (rhOriginCauchy a 0 z)
        (rhOriginCauchyComplexTimeJet a 0 w z) (w / z)) τ := by
      simp only [rhMatchingCore_eq_basis]
      exact ((hp.smul (analyticAt_const (v := (Matrix.single 0 0 1 : RHMatrix)))).add
        (((hF.mul hm).sub (analyticAt_const.mul hp)).smul
          (analyticAt_const (v := (Matrix.single 0 1 1 : RHMatrix))))).add
        (hm.smul (analyticAt_const (v := (Matrix.single 1 1 1 : RHMatrix))))
    have hA : AnalyticAt ℂ (fun w : ℂ =>
      A z * rhMatchingCore (rhOriginCauchy a 0 z) (rhOriginCauchyComplexTimeJet a 0 w z) (w / z) *
        (A z).adjugate - 1) τ :=
      ((analyticAt_const.mul hQ).mul analyticAt_const).sub analyticAt_const
    have he : (fun w => relativeCircleComplexTimeJump A a R w t i j) =
        fun w => (A z * rhMatchingCore (rhOriginCauchy a 0 z)
          (rhOriginCauchyComplexTimeJet a 0 w z) (w / z) * (A z).adjugate - 1) i j := by
      funext w
      simp only [relativeCircleComplexTimeJump, z, ite_eq_left hz]
    rw [he]
    exact (rhEntryCLM i j).analyticAt _ |>.comp hA
  · have he : (fun w => relativeCircleComplexTimeJump A a R w t i j) = fun _ => (0 : ℂ) := by
      funext w
      simp only [relativeCircleComplexTimeJump, z, ite_eq_right hz, Matrix.zero_apply]
    rw [he]
    exact analyticAt_const

private theorem exists_norm_relativeCircleComplexTimeJump_le {T : ℝ} {a R lo M : ℝ}
    {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hlo : 0 < lo)
    (hA : ContinuousOn A (Metric.sphere 0 R)) :
    ∃ C > (0 : ℝ), ∀ τ : ℂ, lo ≤ τ.re → ‖τ‖ ≤ M →
      ∀ t : AddCircle T, ∀ i j : Fin 2, ‖relativeCircleComplexTimeJump A a R τ t i j‖ ≤ C := by
  have hAdj : ContinuousOn (fun z => (A z).adjugate) (Metric.sphere 0 R) :=
    continuous_id.matrix_adjugate.comp_continuousOn hA
  have hSphere : IsCompact (Metric.sphere (0 : ℂ) R) := isCompact_sphere _ _
  obtain ⟨B, hB⟩ := (hSphere.image_of_continuousOn hA).isBounded.exists_norm_le
  obtain ⟨D, hD⟩ := (hSphere.image_of_continuousOn hAdj).isBounded.exists_norm_le
  obtain ⟨C₀, hC₀, hZero⟩ := exists_norm_rhOriginCauchy_zero_le_on_circle ha hR
  obtain ⟨C₁, hC₁, hJet⟩ := exists_norm_rhOriginCauchyComplexTimeJet_le_on_circle a 0 hR hlo (M := M)
  let E := Real.exp (M / R)
  let e₀ : RHMatrix := Matrix.single 0 0 1
  let e₁ : RHMatrix := Matrix.single 0 1 1
  let e₂ : RHMatrix := Matrix.single 1 1 1
  let P := E * ‖e₀‖ + ((C₁ + C₀) * E) * ‖e₁‖ + E * ‖e₂‖
  have hP : 0 ≤ P := by dsimp [P, E]; positivity
  refine ⟨max B 1 * P * max D 1 + 1, by positivity, fun τ hτ hM t i j => ?_⟩
  let z := circleRadialPoint R t
  by_cases hz : z ∈ Metric.ball 0 1 ∩ Complex.slitPlane
  · have hzN : ‖z‖ = R := by simp [z, norm_circleRadialPoint, abs_of_pos hR]
    have hzS : z ∈ Metric.sphere (0 : ℂ) R := by rwa [Metric.mem_sphere, dist_zero_right]
    have hE₀ : ‖Complex.exp (τ / z)‖ ≤ E := by
      apply (Complex.norm_exp_le_exp_norm _).trans
      apply Real.exp_le_exp.mpr
      rw [norm_div, hzN]
      exact div_le_div_of_nonneg_right hM hR.le
    have hE₁ : ‖Complex.exp (-(τ / z))‖ ≤ E := by
      apply (Complex.norm_exp_le_exp_norm _).trans
      apply Real.exp_le_exp.mpr
      rw [norm_neg, norm_div, hzN]
      exact div_le_div_of_nonneg_right hM hR.le
    have hUpper :
        ‖rhOriginCauchyComplexTimeJet a 0 τ z * Complex.exp (-(τ / z)) -
          rhOriginCauchy a 0 z * Complex.exp (τ / z)‖ ≤ (C₁ + C₀) * E := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, add_mul]
      exact add_le_add (mul_le_mul (hJet z hzS hz.2 τ hτ hM) hE₁ (norm_nonneg _) hC₁.le)
        (mul_le_mul (hZero z hzS hz.2) hE₀ (norm_nonneg _) hC₀.le)
    have hCore : ‖rhMatchingCore (rhOriginCauchy a 0 z) (rhOriginCauchyComplexTimeJet a 0 τ z)
        (τ / z)‖ ≤ P := by
      rw [rhMatchingCore_eq_basis]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_smul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hE₀ (norm_nonneg e₀))
        (mul_le_mul_of_nonneg_right hUpper (norm_nonneg e₁)))
        (mul_le_mul_of_nonneg_right hE₁ (norm_nonneg e₂))
    have hA₀ : ‖A z‖ ≤ max B 1 := (hB _ ⟨z, hzS, rfl⟩).trans (le_max_left _ _)
    have hA₁ : ‖(A z).adjugate‖ ≤ max D 1 := (hD _ ⟨z, hzS, rfl⟩).trans (le_max_left _ _)
    simp only [relativeCircleComplexTimeJump, ← show z = circleRadialPoint R t from rfl, ite_eq_left hz]
    refine (norm_rhEntry_le _ i j).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_one]
    apply add_le_add _ le_rfl
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul hA₀ hCore (norm_nonneg _) (by positivity)))
      hA₁ (norm_nonneg _) (by positivity))
  · simp only [relativeCircleComplexTimeJump, ← show z = circleRadialPoint R t from rfl,
      ite_eq_right hz, Matrix.zero_apply, norm_zero]
    positivity

/-- Pointwise Cauchy estimates on a common disk in complex time. The
radius and constant are uniform in the angular variable and the entry. -/
theorem exists_uniform_complex_time_matching_jets {T : ℝ} {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hA : ContinuousOn A (Metric.sphere 0 R))
    {τ : ℂ} (hτ : 0 < τ.re) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (Metric.closedBall τ r ⊆ {w : ℂ | 0 < w.re}) ∧
      ∀ w ∈ Metric.closedBall τ r, ∀ t : AddCircle T, ∀ i j : Fin 2, ∀ n : ℕ,
        ‖iteratedDeriv n (fun u => relativeCircleComplexTimeJump A a R u t i j) w‖ ≤
          n.factorial * C / r ^ n := by
  let r := τ.re / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hBounds (v : ℂ) (hv : dist v τ ≤ 2 * r) :
      τ.re / 2 ≤ v.re ∧ ‖v‖ ≤ ‖τ‖ + 2 * r := by
    have hnorm : ‖v - τ‖ ≤ 2 * r := by simpa only [dist_eq_norm] using hv
    have hsep : |v.re - τ.re| ≤ 2 * r := by
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (v - τ)).trans hnorm
    refine ⟨?_, ?_⟩
    · dsimp [r] at hsep
      linarith [(abs_le.mp hsep).1]
    · calc
        ‖v‖ = ‖τ + (v - τ)‖ := by rw [add_comm τ, sub_add_cancel]
        _ ≤ ‖τ‖ + ‖v - τ‖ := norm_add_le _ _
        _ ≤ ‖τ‖ + 2 * r := add_le_add_right hnorm _
  obtain ⟨C, hC, hUnif⟩ := exists_norm_relativeCircleComplexTimeJump_le (T := T)
    (M := ‖τ‖ + 2 * r) ha hR (half_pos hτ) hA
  refine ⟨r, C, hr, hC, ?_, ?_⟩
  · intro v hv
    exact (half_pos hτ).trans_le (hBounds v ((Metric.mem_closedBall.mp hv).trans (by linarith))).1
  · intro w hw t i j n
    let F (v : ℂ) := relativeCircleComplexTimeJump A a R v t i j
    have hLocal (v : ℂ) (hv : v ∈ Metric.closedBall w r) :
        τ.re / 2 ≤ v.re ∧ ‖v‖ ≤ ‖τ‖ + 2 * r := by
      apply hBounds
      have hv' := Metric.mem_closedBall.mp hv
      have hw' := Metric.mem_closedBall.mp hw
      exact (dist_triangle v w τ).trans (by linarith)
    have hA' (v : ℂ) (hv : v ∈ Metric.closedBall w r) : AnalyticAt ℂ F v :=
      analyticAt_relativeCircleComplexTimeJump_entry A a R t i j ((half_pos hτ).trans_le (hLocal v hv).1)
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
      ⟨fun v hv => (hA' v (Metric.ball_subset_closedBall hv)).differentiableAt.differentiableWithinAt,
        fun v hv => (hA' v (Metric.closure_ball_subset_closedBall hv)).continuousAt.continuousWithinAt⟩
      (fun v hv => hUnif v (hLocal v (Metric.sphere_subset_closedBall hv)).1
        (hLocal v (Metric.sphere_subset_closedBall hv)).2 t i j)

private theorem aestronglyMeasurable_deriv_relativeCircleComplexTimeJump_entry {T : ℝ}
    [Fact (0 < T)] {A : ℂ → RHMatrix} {a R : ℝ} (ha : -1 < a)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) {τ : ℂ} (hτ : 0 < τ.re) (i j : Fin 2) :
    AEStronglyMeasurable (fun t : AddCircle T => deriv
      (fun w => relativeCircleComplexTimeJump A a R w t i j) τ) AddCircle.haarAddCircle := by
  let e (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have ht₀ : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht : Tendsto e atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht₀, Eventually.of_forall fun n =>
      Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 / ((n : ℝ) + 1)).ne'⟩
  let F (w : ℂ) (t : AddCircle T) := relativeCircleComplexTimeJump A a R w t i j
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n t => (e n)⁻¹ • (F (τ + e n) t - F τ t))
  · intro n
    exact (((measurable_relativeCircleComplexTimeJump_entry ha hA (τ + e n) i j).sub
      (measurable_relativeCircleComplexTimeJump_entry ha hA τ i j)).const_smul
      ((e n)⁻¹ : ℂ)).aestronglyMeasurable
  · apply ae_of_all
    intro t
    have hD := (analyticAt_relativeCircleComplexTimeJump_entry A a R t i j hτ).differentiableAt.hasDerivAt
    simpa only [Function.comp_def, F] using hD.tendsto_slope_zero.comp ht

private theorem norm_complexTimeTaylor_remainder_le_sq {F : ℂ → ℂ} {s : Set ℂ} {x y : ℂ}
    {C : ℝ} (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) (hC : 0 ≤ C)
    (hF : ∀ v ∈ s, AnalyticAt ℂ F v) (hb : ∀ v ∈ s, ‖iteratedDeriv 2 F v‖ ≤ C) :
    ‖F y - F x - (y - x) • deriv F x‖ ≤ C * ‖y - x‖ ^ 2 := by
  let S := segment ℝ x y
  have hS : S ⊆ s := hs.segment_subset hx hy
  have hd (v : ℂ) (hv : v ∈ S) : HasDerivAt (deriv F) (iteratedDeriv 2 F v) v := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hF v (hS hv)).deriv.differentiableAt.hasDerivAt
  have hdiff (v : ℂ) (hv : v ∈ S) : ‖deriv F v - deriv F x‖ ≤ C * ‖v - x‖ :=
    (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hd w hw).hasDerivWithinAt) (fun w hw => hb w (hS hw))
      (left_mem_segment ℝ x y) hv
  let G (v : ℂ) := F v - F x - (v - x) • deriv F x
  have hG (v : ℂ) (hv : v ∈ S) : HasDerivAt G (deriv F v - deriv F x) v := by
    have h := (((hF v (hS hv)).differentiableAt.hasDerivAt.sub_const (F x))).fun_sub
      (((hasDerivAt_id v).sub_const x).smul_const (deriv F x))
    simpa only [G, Pi.sub_apply, id_eq, one_smul] using h
  have hB (v : ℂ) (hv : v ∈ S) : ‖deriv F v - deriv F x‖ ≤ C * ‖y - x‖ :=
    (hdiff v hv).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hv) hC)
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (hG v hv).hasDerivWithinAt) hB
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [G, sub_self, zero_smul, sub_zero, pow_two, mul_assoc] using h

variable {T : ℝ} [Fact (0 < T)]

private theorem memLp_relativeCircleComplexTimeJump_entry
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) {τ : ℂ} (hτ : 0 < τ.re) (i j : Fin 2) :
    MemLp (fun t : AddCircle T => relativeCircleComplexTimeJump A a R τ t i j)
      ∞ AddCircle.haarAddCircle := by
  have hS : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro ξ hξ
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hξ]
  obtain ⟨C, _, h⟩ := exists_norm_relativeCircleComplexTimeJump_le (T := T)
    (M := ‖τ‖) ha hR hτ (hA.continuousOn.mono hS)
  exact MemLp.of_bound (measurable_relativeCircleComplexTimeJump_entry ha hA τ i j).aestronglyMeasurable
    C (ae_of_all _ fun t => h τ le_rfl le_rfl t i j)

private def relativeCircleComplexTimeJumpLInf
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (τ : ℂ) : MatrixCircleLInf (Fin 2) T :=
  if hτ : 0 < τ.re then fun i j => (memLp_relativeCircleComplexTimeJump_entry ha hR hR₁ hA hτ i j).toLp _
  else 0

private theorem coeFn_relativeCircleComplexTimeJumpLInf
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) {τ : ℂ} (hτ : 0 < τ.re) (i j : Fin 2) :
    (relativeCircleComplexTimeJumpLInf (T := T) ha hR hR₁ hA τ i j : AddCircle T → ℂ)
      =ᵐ[AddCircle.haarAddCircle] fun t => relativeCircleComplexTimeJump A a R τ t i j := by
  simpa only [relativeCircleComplexTimeJumpLInf, dite_eq_left hτ] using
    (memLp_relativeCircleComplexTimeJump_entry (T := T) ha hR hR₁ hA hτ i j).coeFn_toLp

private theorem analyticOnNhd_relativeCircleComplexTimeJumpLInf
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (relativeCircleComplexTimeJumpLInf (T := T) ha hR hR₁ hA)
      {τ : ℂ | 0 < τ.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro τ hτ
  change 0 < τ.re at hτ
  have hS : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro z hz
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hz]
  obtain ⟨r, C, hr, hC, hSub, hBd⟩ := exists_uniform_complex_time_matching_jets (T := T)
    ha hR (hA.continuousOn.mono hS) hτ
  have hτc : τ ∈ Metric.closedBall τ r := Metric.mem_closedBall_self hr.le
  let F (t : AddCircle T) (i j : Fin 2) (w : ℂ) := relativeCircleComplexTimeJump A a R w t i j
  have hDerivLp (i j : Fin 2) : MemLp (fun t : AddCircle T => deriv (F t i j) τ) ∞
      AddCircle.haarAddCircle :=
    MemLp.of_bound (aestronglyMeasurable_deriv_relativeCircleComplexTimeJump_entry ha hA hτ i j)
      (C / r) (ae_of_all _ fun t => by simpa [F, iteratedDeriv_one] using hBd τ hτc t i j 1)
  let D : MatrixCircleLInf (Fin 2) T := fun i j => (hDerivLp i j).toLp _
  let Δ := relativeCircleComplexTimeJumpLInf (T := T) ha hR hR₁ hA
  have hD (i j : Fin 2) : (D i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => deriv (F t i j) τ := (hDerivLp i j).coeFn_toLp
  have hΔ : HasDerivAt Δ D τ := by
    apply HasDerivAt.of_isLittleO
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let B := 2 * C / r ^ 2
    have hB : 0 < B := by dsimp [B]; positivity
    have hWindow : Metric.closedBall τ (min r (ε / B)) ∈ 𝓝 τ :=
      Metric.closedBall_mem_nhds τ (lt_min hr (div_pos hε hB))
    filter_upwards [hWindow] with w hw
    have hw' : w ∈ Metric.closedBall τ r := Metric.closedBall_subset_closedBall (min_le_left _ _) hw
    have hw₀ : 0 < w.re := hSub hw'
    have hwsmall : ‖w - τ‖ ≤ ε / B := by
      rw [← dist_eq_norm]
      exact (Metric.mem_closedBall.mp hw).trans (min_le_right _ _)
    refine norm_matrixCircleLInf_le_of_ae_bound (mul_nonneg hε.le (norm_nonneg _)) fun i j => ?_
    filter_upwards [coeFn_relativeCircleComplexTimeJumpLInf (T := T) ha hR hR₁ hA hw₀ i j,
      coeFn_relativeCircleComplexTimeJumpLInf (T := T) ha hR hR₁ hA hτ i j, hD i j,
      Lp.coeFn_sub (Δ w i j - Δ τ i j) ((w - τ) • D i j),
      Lp.coeFn_sub (Δ w i j) (Δ τ i j), Lp.coeFn_smul (w - τ) (D i j)]
      with t hwF hτF htD ho hi hm
    change ‖((Δ w i j - Δ τ i j) - (w - τ) • D i j) t‖ ≤ ε * ‖w - τ‖
    rw [ho, Pi.sub_apply, hi, Pi.sub_apply, hm, Pi.smul_apply, hwF, hτF, htD]
    have hT := norm_complexTimeTaylor_remainder_le_sq (F := F t i j) (convex_closedBall τ r)
      hτc hw' hB.le (fun z hz => analyticAt_relativeCircleComplexTimeJump_entry A a R t i j (hSub hz))
      (fun z hz => by simpa [F, B] using hBd z hz t i j 2)
    refine hT.trans ?_
    have hMul : B * ‖w - τ‖ ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hB).mp hwsmall
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMul (norm_nonneg _)
  exact hΔ.differentiableAt.differentiableWithinAt

/-- The actual positive-time defect is real analytic in the matrix L∞ norm.
The proof restricts the holomorphic matrix L∞ lift of the complex matching
problem to the positive real time axis. -/
theorem analyticOnNhd_matrixCircleLInf_actualMatchingDefect {a R : ℝ} {A : ℂ → RHMatrix}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    AnalyticOnNhd ℝ Δ (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  let F := relativeCircleComplexTimeJumpLInf (T := T) ha hR hR₁ hA
  have hF : AnalyticAt ℂ F (x : ℂ) :=
    analyticOnNhd_relativeCircleComplexTimeJumpLInf ha hR hR₁ hA _ (by simpa using hx')
  have hReal : AnalyticAt ℝ (fun y : ℝ => F (y : ℂ)) x :=
    hF.restrictScalars.comp (Complex.ofRealCLM.analyticAt x)
  apply hReal.congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hy' : 0 < y := hy
  funext i j
  apply Lp.ext
  have hRep' := hRep y hy' i j
  have hRel := relativeCircleJump_ae_eq_rhMatchingExtension_entry (T := T) ha hy'.le hR hR₁ hA i j
  have hComp := coeFn_relativeCircleComplexTimeJumpLInf (T := T) ha hR hR₁ hA
    (τ := (y : ℂ)) (by simpa using hy') i j
  filter_upwards [hRep', hRel, hComp] with t ht hr hc
  rw [ht, hc, relativeCircleComplexTimeJump_ofReal, hr]

/-- The actual full matching symbol is real analytic in matrix L∞ at every
positive time. -/
theorem analyticOnNhd_matrixCircleLInf_actualMatchingSymbol {a R : ℝ} {A : ℂ → RHMatrix}
    {J : ℝ → MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hRep : ∀ x > 0, ∀ i j, (J x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => rhMatchingExtension A a x (circleRadialPoint R t) i j) :
    AnalyticOnNhd ℝ J (Ioi 0) := by
  let I : MatrixCircleLInf (Fin 2) T := fun i j =>
    ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := T)) ℂ
      (ContinuousMap.const (AddCircle T) ((1 : RHMatrix) i j))
  have hI (i j : Fin 2) : (I i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun _ => (1 : RHMatrix) i j :=
    ContinuousMap.coeFn_toLp _ _ (p := ∞) (𝕜 := ℂ)
  let Δ (x : ℝ) := J x - I
  have hD : AnalyticOnNhd ℝ Δ (Ioi 0) := by
    apply analyticOnNhd_matrixCircleLInf_actualMatchingDefect ha hR hR₁ hA
    intro x hx i j
    filter_upwards [Lp.coeFn_sub (J x i j) (I i j), hRep x hx i j, hI i j] with t hSub hJ hI'
    simpa only [Δ, Pi.sub_apply, Matrix.sub_apply, hJ, hI'] using hSub
  intro x hx
  simpa only [Δ, Pi.add_def, sub_add_cancel] using (hD x hx).add (analyticAt_const (v := I))

end PainleveOrthogonalSymplectic
