module

public import PainleveOrthogonalSymplectic.RHOriginCircle
import all PainleveOrthogonalSymplectic.RHOriginCircle
import all PainleveOrthogonalSymplectic.RHOriginParameter
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Uniform bounds on the origin Cauchy time jets on compact positive time
intervals, up to both sides of the cut on a fixed circle. -/

open Filter MeasureTheory Set
open scoped Topology

open private weightResolvent norm_weightResolvent_integral_near_on_circle
  axis_weightedMass_le_mass sphere_far_subset_slit from PainleveOrthogonalSymplectic.RHOriginCircle
open private rhOriginPositiveDensity_nonneg rhOriginPositiveDensity_antitone
  norm_rhOriginPositiveIntegral_le exists_uniform_cauchyTimeDenom_separation
  exists_uniform_rhOriginCauchyPrefactor_bound from PainleveOrthogonalSymplectic.RHOriginParameter

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private def originPositiveDensitySpaceDerivative (s x v : ℝ) : ℝ :=
  (s * v ^ (s - 1) + v ^ s * (-1 + 2 * x / v ^ 2)) * Real.exp (-v - 2 * x / v)

private theorem hasDerivAt_originPositiveDensity_space (s x : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (rhOriginPositiveDensity s x) (originPositiveDensitySpaceDerivative s x v) v := by
  have hE : HasDerivAt (fun w : ℝ => -w - 2 * x / w) (-1 + 2 * x / v ^ 2) v := by
    have he := (hasDerivAt_neg' v).fun_sub ((hasDerivAt_inv hv.ne').const_mul (2 * x))
    simpa only [div_eq_mul_inv, mul_neg, sub_neg_eq_add] using he
  have hP := Real.hasDerivAt_rpow_const (p := s) (Or.inl hv.ne')
  convert hP.fun_mul hE.exp using 1
  · rfl
  · unfold originPositiveDensitySpaceDerivative
    ring

private theorem exists_originPositiveDensity_local_bounds_on_time_Icc
    (s : ℝ) {x₀ x₁ b c : ℝ} (hb : 0 < b) :
    ∃ B > (0 : ℝ), ∀ x ∈ Icc x₀ x₁,
      (∀ v ∈ Icc b c, |rhOriginPositiveDensity s x v| ≤ B) ∧
      ∀ v ∈ Icc b c, ∀ w ∈ Icc b c,
        |rhOriginPositiveDensity s x v - rhOriginPositiveDensity s x w| ≤ B * |v - w| := by
  let K : Set (ℝ × ℝ) := Icc x₀ x₁ ×ˢ Icc b c
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hV : ContinuousOn (fun p : ℝ × ℝ => p.2) K := continuous_snd.continuousOn
  have hX : ContinuousOn (fun p : ℝ × ℝ => p.1) K := continuous_fst.continuousOn
  have hV₀ (p : ℝ × ℝ) (hp : p ∈ K) : 0 < p.2 := hb.trans_le hp.2.1
  have hPow (q : ℝ) : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ q) K := by
    intro p hp
    exact ((Real.continuousAt_rpow_const p.2 q (Or.inl (hV₀ p hp).ne')).comp
      continuous_snd.continuousAt).continuousWithinAt
  have hE : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-p.2 - 2 * p.1 / p.2)) K :=
    (hV.neg.sub ((hX.const_mul 2).div hV (fun p hp => (hV₀ p hp).ne'))).rexp
  have hF : ContinuousOn (fun p : ℝ × ℝ => rhOriginPositiveDensity s p.1 p.2) K :=
    (hPow s).mul hE
  have hA : ContinuousOn (fun p : ℝ × ℝ => -1 + 2 * p.1 / p.2 ^ 2) K :=
    ((hX.const_mul 2).div (hV.pow 2) (fun p hp => pow_ne_zero _ (hV₀ p hp).ne')).const_add (-1)
  have hD : ContinuousOn (fun p : ℝ × ℝ => originPositiveDensitySpaceDerivative s p.1 p.2) K :=
    (((hPow (s - 1)).const_mul s).add ((hPow s).mul hA)).mul hE
  obtain ⟨B₀, hB₀⟩ := ((hK.image_of_continuousOn hF).isBounded).exists_norm_le
  obtain ⟨B₁, hB₁⟩ := ((hK.image_of_continuousOn hD).isBounded).exists_norm_le
  let B := max (max B₀ B₁) 1
  refine ⟨B, zero_lt_one.trans_le (le_max_right _ _), fun x hx => ⟨?_, ?_⟩⟩
  · intro v hv
    rw [← Real.norm_eq_abs]
    exact (hB₀ _ ⟨(x, v), ⟨hx, hv⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro v hv w hw
    have hDiff (u : ℝ) (hu : u ∈ Icc b c) :
        HasDerivWithinAt (rhOriginPositiveDensity s x) (originPositiveDensitySpaceDerivative s x u)
          (Icc b c) u :=
      (hasDerivAt_originPositiveDensity_space s x (hb.trans_le hu.1)).hasDerivWithinAt
    have hBd (u : ℝ) (hu : u ∈ Icc b c) : ‖originPositiveDensitySpaceDerivative s x u‖ ≤ B :=
      (hB₁ _ ⟨(x, u), ⟨hx, hu⟩, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    simpa only [Real.norm_eq_abs] using
      (convex_Icc b c).norm_image_sub_le_of_norm_hasDerivWithin_le hDiff hBd hw hv

/-- Uniform time-jet bound on a fixed circle through either approach to the
negative cut, for every compact positive interval of time. -/
theorem exists_norm_rhOriginCauchyTimeJet_le_on_circle_Icc (a : ℝ) (k : ℕ)
    {R x₀ x₁ : ℝ} (hR : 0 < R) (hx₀ : 0 < x₀) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ x ∈ Icc x₀ x₁, ‖rhOriginCauchyTimeJet a k x ξ‖ ≤ C := by
  let K := Metric.sphere (0 : ℂ) R ∩ {z : ℂ | -(3 * R / 4) ≤ z.re}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨d, hd, hsep⟩ := exists_uniform_cauchyTimeDenom_separation hK (sphere_far_subset_slit hR)
  obtain ⟨A, hA, hAbd⟩ := exists_uniform_rhOriginCauchyPrefactor_bound (isCompact_sphere (0 : ℂ) R)
  obtain ⟨L, hL, hLoc⟩ := exists_originPositiveDensity_local_bounds_on_time_Icc (a - k)
    (x₀ := x₀) (x₁ := x₁) (b := R / 2) (c := 3 * R / 2) (half_pos hR)
  let B := ‖∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (a - k) x₀ v‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let N := (1 + (1 + R) / (R / 4)) * B + (2 * (R / 4) * L + (2 * Real.pi) * L)
  let C := A * (2 : ℝ) ^ k * max (B / d) N
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (mul_pos hA (by positivity)) ((div_pos hB hd).trans_le (le_max_left _ _))
  refine ⟨C, hC, fun ξ hξ hslit x hx => ?_⟩
  let W := rhOriginPositiveDensity (a - k) x
  have hx' : 0 < x := hx₀.trans_le hx.1
  have hW : IntegrableOn W (Ioi 0) := integrableOn_rhOriginPositiveDensity_of_pos _ hx'
  have hW₀ (v : ℝ) (hv : 0 < v) : 0 ≤ W v := rhOriginPositiveDensity_nonneg _ _ hv.le
  have hMass : (∫ v : ℝ in Ioi 0, W v) ≤ B := by
    have hMono := setIntegral_mono_on hW (integrableOn_rhOriginPositiveDensity_of_pos (a - k) hx₀)
      measurableSet_Ioi (fun _ hv => rhOriginPositiveDensity_antitone (a - k) hv hx.1)
    exact hMono.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hRes : ‖rhOriginPositiveIntegral (a - k) x ξ‖ ≤ max (B / d) N := by
    by_cases hFar : -(3 * R / 4) ≤ ξ.re
    · exact (norm_rhOriginPositiveIntegral_le (a - k) hx' hslit hd (hsep ξ ⟨hξ, hFar⟩)).trans
        ((div_le_div_of_nonneg_right hMass hd.le).trans (le_max_left _ _))
    · obtain ⟨hVal, hLip⟩ := hLoc x hx
      have hNear := norm_weightResolvent_integral_near_on_circle hR hξ hslit (lt_of_not_ge hFar)
        hW hW₀ hLip hVal
      have hWt := (axis_weightedMass_le_mass hW hW₀).trans hMass
      have hJ : 0 ≤ 1 + (1 + R) / (R / 4) := by positivity
      have hNear' : ‖rhOriginPositiveIntegral (a - k) x ξ‖ ≤ N := by
        simpa only [rhOriginPositiveIntegral, weightResolvent, W, N] using hNear.trans
          (add_le_add (mul_le_mul_of_nonneg_left hWt hJ) le_rfl)
      exact hNear'.trans (le_max_right _ _)
  calc
    _ = ‖-(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I))‖ * (2 : ℝ) ^ k *
        ‖rhOriginPositiveIntegral (a - k) x ξ‖ := by simp [rhOriginCauchyTimeJet, norm_pow]
    _ ≤ C := mul_le_mul (mul_le_mul_of_nonneg_right (hAbd ξ hξ) (by positivity)) hRes
      (norm_nonneg _) (by positivity)

/-- The same global circle estimate for the actual iterated time derivative. -/
theorem exists_norm_iteratedDeriv_rhOriginCauchy_le_on_circle_Icc (a : ℝ) (k : ℕ)
    {R x₀ x₁ : ℝ} (hR : 0 < R) (hx₀ : 0 < x₀) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ x ∈ Icc x₀ x₁, ‖iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ) x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_norm_rhOriginCauchyTimeJet_le_on_circle_Icc a k hR hx₀
    (x₁ := x₁)
  refine ⟨C, hC, fun ξ hξ hslit x hx => ?_⟩
  rw [iteratedDeriv_rhOriginCauchy_eq_timeJet a k hslit (hx₀.trans_le hx.1)]
  exact h ξ hξ hslit x hx

/-- Every time jet is Lipschitz in time uniformly up to the two sides of the
negative cut on a fixed circle and a compact positive time interval. -/
theorem exists_norm_rhOriginCauchyTimeJet_sub_le_on_circle_Icc (a : ℝ) (k : ℕ)
    {R x₀ x₁ : ℝ} (hR : 0 < R) (hx₀ : 0 < x₀) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc x₀ x₁,
        ‖rhOriginCauchyTimeJet a k y ξ - rhOriginCauchyTimeJet a k x ξ‖ ≤ C * |y - x| := by
  obtain ⟨C, hC, h⟩ := exists_norm_rhOriginCauchyTimeJet_le_on_circle_Icc a (k + 1) hR hx₀
    (x₁ := x₁)
  refine ⟨C, hC, fun ξ hξ hslit x hx y hy => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc x₀ x₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hasDerivAt_rhOriginCauchyTimeJet a k (hx₀.trans_le ht.1) hslit).hasDerivWithinAt)
      (h ξ hξ hslit) hx hy


/-- The uniform quadratic remainder uses the next jet as the time derivative.
This estimate holds throughout the compact positive time interval. -/
theorem exists_norm_rhOriginCauchyTimeJet_taylor_le_on_circle_Icc (a : ℝ) (k : ℕ)
    {R x₀ x₁ : ℝ} (hR : 0 < R) (hx₀ : 0 < x₀) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc x₀ x₁,
        ‖rhOriginCauchyTimeJet a k y ξ - rhOriginCauchyTimeJet a k x ξ -
          (y - x) • rhOriginCauchyTimeJet a (k + 1) x ξ‖ ≤ C * |y - x| ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_norm_rhOriginCauchyTimeJet_sub_le_on_circle_Icc a (k + 1) hR hx₀
    (x₁ := x₁)
  refine ⟨C, hC, fun ξ hξ hslit x hx y hy => ?_⟩
  let S := segment ℝ x y
  have hS : S ⊆ Icc x₀ x₁ := (convex_Icc x₀ x₁).segment_subset hx hy
  let F (t : ℝ) := rhOriginCauchyTimeJet a k t ξ
  let D (t : ℝ) := rhOriginCauchyTimeJet a (k + 1) t ξ
  let G (t : ℝ) := F t - F x - (t - x) • D x
  have hD (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt G (D t - D x) S t := by
    have ht₀ : 0 < t := hx₀.trans_le (hS ht).1
    have ht' := ((hasDerivAt_rhOriginCauchyTimeJet a k ht₀ hslit).sub_const (F x)).fun_sub
      (((hasDerivAt_id t).sub_const x).smul_const (D x))
    simpa only [G, F, D, Pi.sub_apply, id_eq, one_smul] using ht'.hasDerivWithinAt
  have hB (t : ℝ) (ht : t ∈ S) : ‖D t - D x‖ ≤ C * |y - x| :=
    (h ξ hξ hslit x hx t (hS ht)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using norm_sub_le_of_mem_segment ht) hC.le)
  have hG := (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [G, F, D, sub_self, zero_smul, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using hG

end PainleveOrthogonalSymplectic
