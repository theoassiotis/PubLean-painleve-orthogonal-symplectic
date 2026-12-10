module

public import PainleveOrthogonalSymplectic.RHUniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Piecewise
import Mathlib.Tactic

/-!
The upper-half-plane integral and Hermitian positivity in the vanishing
argument of Xu, Dai and Zhao, arXiv:1309.4354v2, (2.26)–(2.29).
-/

public section

open Complex Filter Matrix MeasureTheory Set
open scoped Topology ComplexConjugate Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The jump on the negative real axis in the Hermitian vanishing argument. -/
@[expose] def rhVanishingNegativeJump (q : ℂ) : RHMatrix := !![1, -q⁻¹; q, 0]

/-- The skew-Hermitian jump on the positive real axis. -/
@[expose] def rhVanishingPositiveJump : RHMatrix := !![0, -1; 1, 0]

private theorem inv_eq_conj_of_norm_one {q : ℂ} (hq : ‖q‖ = 1) :
    q⁻¹ = conj q := by
  have hmul : q * conj q = 1 := by
    rw [Complex.mul_conj', hq]
    norm_num
  exact inv_eq_of_mul_eq_one_right hmul

private theorem re_negJump_gram (A : RHMatrix) {q : ℂ} (hq : ‖q‖ = 1) (i : Fin 2) :
    ((A * rhVanishingNegativeJump q * Aᴴ) i i).re = ‖A i 0‖ ^ 2 := by
  let a := A i 0
  let b := A i 1
  have hEntry : (A * rhVanishingNegativeJump q * Aᴴ) i i =
      a * conj a + b * q * conj a - conj (b * q * conj a) := by
    simp [a, b, rhVanishingNegativeJump, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, inv_eq_conj_of_norm_one hq, map_mul]
    ring
  rw [hEntry, sub_re, add_re, conj_re]
  rw [Complex.mul_conj']
  simp [a, ← Complex.ofReal_pow]

private theorem re_posJump_gram (A : RHMatrix) (i : Fin 2) :
    ((A * rhVanishingPositiveJump * Aᴴ) i i).re = 0 := by
  let a := A i 0
  let b := A i 1
  have hEntry : (A * rhVanishingPositiveJump * Aᴴ) i i =
      b * conj a - conj (b * conj a) := by
    simp [a, b, rhVanishingPositiveJump, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, map_mul]
    ring
  rw [hEntry, sub_re, conj_re, sub_self]

private theorem posCol_of_negJump (A : RHMatrix) (q : ℂ) (i : Fin 2) :
    (A * rhVanishingNegativeJump q) i 1 = -q⁻¹ * A i 0 := by
  simp [rhVanishingNegativeJump, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem ae_real_ne_zero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  exact ae_iff.mpr (by simp)

/-- Vanishing of the first lower-side column and the second upper-side column
on the negative axis, from the boundary integral and the real-axis jumps. -/
theorem rhVanishing_columns_of_hermitianIntegral
    (Fplus Fminus H : ℝ → RHMatrix) (q : ℝ → ℂ)
    (hUnit : ∀ x < 0, ‖q x‖ = 1)
    (hNeg : ∀ x < 0, Fplus x = Fminus x * rhVanishingNegativeJump (q x))
    (hPos : ∀ x > 0, Fplus x = Fminus x * rhVanishingPositiveJump)
    (hH : ∀ x ≠ 0, H x = Fplus x * (Fminus x)ᴴ)
    (hCont : ∀ i : Fin 2, ContinuousOn (fun x => Fminus x i 0) (Iio 0))
    (hInt : ∀ i : Fin 2, Integrable (fun x => H x i i))
    (hZero : ∀ i : Fin 2, (∫ x, H x i i) = 0) :
    ∀ x < 0, ∀ i : Fin 2, Fminus x i 0 = 0 ∧ Fplus x i 1 = 0 := by
  have hNegative (i : Fin 2) {x : ℝ} (hx : x < 0) :
      (H x i i).re = ‖Fminus x i 0‖ ^ 2 := by
    rw [hH x hx.ne, hNeg x hx, re_negJump_gram _ (hUnit x hx)]
  have hPositive (i : Fin 2) {x : ℝ} (hx : 0 < x) :
      (H x i i).re = 0 := by
    rw [hH x hx.ne', hPos x hx, re_posJump_gram]
  have hLowerZero (i : Fin 2) : EqOn (fun x => Fminus x i 0) 0 (Iio 0) := by
    have hNonneg : ∀ᵐ x : ℝ ∂volume, 0 ≤ (H x i i).re := by
      filter_upwards [ae_real_ne_zero] with x hx
      rcases lt_or_gt_of_ne hx with h | h
      · rw [hNegative i h]
        positivity
      · rw [hPositive i h]
    have hIntRe : Integrable (fun x => (H x i i).re) := (hInt i).re
    have hZeroRe : (∫ x, (H x i i).re) = 0 := by
      have he := Complex.reCLM.integral_comp_comm (hInt i)
      change (∫ x, (H x i i).re) = (∫ x, H x i i).re at he
      rw [he, hZero i, Complex.zero_re]
    have hAE := (integral_eq_zero_iff_of_nonneg_ae hNonneg hIntRe).mp hZeroRe
    apply (volume : Measure ℝ).eqOn_open_of_ae_eq _ isOpen_Iio (hCont i) continuousOn_const
    have hRestricted := ae_restrict_of_ae (s := Iio 0) hAE
    filter_upwards [hRestricted, ae_restrict_mem measurableSet_Iio] with x hx hxmem
    change (H x i i).re = 0 at hx
    rw [hNegative i hxmem] at hx
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Fminus x i 0)])
  intro x hx i
  have hzero := hLowerZero i hx
  change Fminus x i 0 = 0 at hzero
  exact ⟨hzero, by rw [hNeg x hx, posCol_of_negJump, hzero, mul_zero]⟩

section UpperHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def upperHorizontal (y x : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

private theorem upperHorizontal_re (y x : ℝ) : (upperHorizontal y x).re = x := by
  simp [upperHorizontal, Complex.mul_re]

private theorem upperHorizontal_im (y x : ℝ) : (upperHorizontal y x).im = y := by
  simp [upperHorizontal, Complex.mul_im]

private theorem upperHorizontal_zero (x : ℝ) : upperHorizontal 0 x = (x : ℂ) := by
  simp [upperHorizontal]

private theorem continuous_upperHorizontal (y : ℝ) : Continuous (upperHorizontal y) :=
  continuous_ofReal.add continuous_const

private theorem continuous_upperVertical (x : ℝ) : Continuous (fun y => upperHorizontal y x) :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

private theorem abs_le_norm_upperHorizontal (y x : ℝ) : |x| ≤ ‖upperHorizontal y x‖ := by
  simpa only [upperHorizontal_re] using Complex.abs_re_le_norm (upperHorizontal y x)

private theorem abs_le_norm_upperVertical (x y : ℝ) : |y| ≤ ‖upperHorizontal y x‖ := by
  simpa only [upperHorizontal_im] using Complex.abs_im_le_norm (upperHorizontal y x)

private theorem upperHorizontal_ne_zero (x : ℝ) {y : ℝ} (hy : 0 < y) :
    upperHorizontal y x ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [upperHorizontal_im, Complex.zero_im] at him
  exact hy.ne' him

omit [NormedSpace ℂ E] in
private theorem exists_upperHalfPlane_global_decay {H : ℂ → E} {p : ℝ} (hp : 1 < p)
    (hc : ContinuousOn H {z | 0 ≤ z.im ∧ z ≠ 0})
    (hOrigin : ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → ‖z‖ < δ → ‖H z‖ ≤ M)
    (hInfinity : ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖H z‖ ≤ C * ‖z‖ ^ (-p)) :
    ∃ D ≥ (0 : ℝ), ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ D * (1 + ‖z‖) ^ (-p) := by
  obtain ⟨δ, hδ, M, hM, hNear⟩ := hOrigin
  obtain ⟨R, hR, C, hC, hFar⟩ := hInfinity
  let R₀ := max (1 : ℝ) R
  let K := Metric.closedBall (0 : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im ∧ δ ≤ ‖z‖}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) R₀).inter_right
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_const continuous_norm))
  have hKsub : K ⊆ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
    intro z hz
    exact ⟨hz.2.1, norm_pos_iff.mp (hδ.trans_le hz.2.2)⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKsub)
  let A := ‖H 0‖ + M + max B 0
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hBound (z : ℂ) (hz : 0 ≤ z.im) (hsmall : ‖z‖ ≤ R₀) : ‖H z‖ ≤ A := by
    by_cases hz₀ : z = 0
    · subst z
      dsimp [A]
      linarith [le_max_right B 0]
    by_cases hδz : ‖z‖ < δ
    · have h := hNear z hz hz₀ hδz
      dsimp [A]
      linarith [le_max_right B 0, norm_nonneg (H 0)]
    have h := hB z ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hsmall, hz, le_of_not_gt hδz⟩
    dsimp [A]
    linarith [le_max_left B 0, norm_nonneg (H 0)]
  let D := A * (1 + R₀) ^ p + C * (2 : ℝ) ^ p
  have hR₀ : 1 ≤ R₀ := le_max_left 1 R
  have hR₀pos : 0 < 1 + R₀ := by linarith
  have hpneg : -p ≤ 0 := by linarith
  have hD₁ : A * (1 + R₀) ^ p ≤ D := le_add_of_nonneg_right (by positivity)
  have hD₂ : C * (2 : ℝ) ^ p ≤ D := le_add_of_nonneg_left (by positivity)
  refine ⟨D, (mul_nonneg hA (Real.rpow_nonneg hR₀pos.le _)).trans hD₁, fun z hz => ?_⟩
  have hzpos : 0 < 1 + ‖z‖ := by positivity
  by_cases hs : ‖z‖ ≤ R₀
  · calc
      ‖H z‖ ≤ A := hBound z hz hs
      _ = (A * (1 + R₀) ^ p) * (1 + R₀) ^ (-p) := by
        rw [mul_assoc, ← Real.rpow_add hR₀pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (A * (1 + R₀) ^ p) * (1 + ‖z‖) ^ (-p) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hzpos (by linarith) hpneg) (by positivity)
      _ ≤ D * (1 + ‖z‖) ^ (-p) :=
        mul_le_mul_of_nonneg_right hD₁ (Real.rpow_nonneg hzpos.le _)
  · have hnorm : 1 ≤ ‖z‖ := hR₀.trans (le_of_not_ge hs)
    calc
      ‖H z‖ ≤ C * ‖z‖ ^ (-p) := hFar z hz ((le_max_right 1 R).trans (le_of_not_ge hs))
      _ = (C * (2 : ℝ) ^ p) * (2 * ‖z‖) ^ (-p) := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg z), mul_assoc C, ← mul_assoc ((2 : ℝ) ^ p),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (C * (2 : ℝ) ^ p) * (1 + ‖z‖) ^ (-p) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hzpos (by linarith) hpneg)
          (by positivity)
      _ ≤ D * (1 + ‖z‖) ^ (-p) :=
        mul_le_mul_of_nonneg_right hD₂ (Real.rpow_nonneg hzpos.le _)

private theorem integrable_upperMajorant {p : ℝ} (hp : 1 < p) (D : ℝ) :
    Integrable (fun x : ℝ => D * (1 + ‖x‖) ^ (-p)) := by
  have h : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-p)) := by
    apply integrable_one_add_norm
    simpa using hp
  exact h.const_mul D

omit [NormedSpace ℂ E] in
private theorem norm_upperHorizontal_le_majorant {H : ℂ → E} {p D : ℝ}
    (hp : 1 < p) (hD : 0 ≤ D)
    (hDecay : ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ D * (1 + ‖z‖) ^ (-p)) {y : ℝ}
    (hy : 0 ≤ y) (x : ℝ) :
    ‖H (upperHorizontal y x)‖ ≤ D * (1 + ‖x‖) ^ (-p) := by
  refine (hDecay _ (by rwa [upperHorizontal_im])).trans ?_
  apply mul_le_mul_of_nonneg_left _ hD
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  simpa only [add_le_add_iff_left, Real.norm_eq_abs] using abs_le_norm_upperHorizontal y x

omit [NormedSpace ℂ E] in
private theorem continuous_upperHorizontal_comp {H : ℂ → E}
    (hc : ContinuousOn H {z | 0 ≤ z.im ∧ z ≠ 0}) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x => H (upperHorizontal y x)) := by
  apply continuousOn_univ.mp
  exact hc.comp (continuous_upperHorizontal y).continuousOn
    (fun x _ => ⟨by rw [upperHorizontal_im]; exact hy.le, upperHorizontal_ne_zero x hy⟩)

omit [NormedSpace ℂ E] in
private theorem integrable_upperHorizontal {H : ℂ → E} {p D : ℝ}
    (hp : 1 < p) (hD : 0 ≤ D)
    (hc : ContinuousOn H {z | 0 ≤ z.im ∧ z ≠ 0})
    (hDecay : ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ D * (1 + ‖z‖) ^ (-p)) {y : ℝ}
    (hy : 0 < y) :
    Integrable (fun x => H (upperHorizontal y x)) :=
  (integrable_upperMajorant hp D).mono'
    (continuous_upperHorizontal_comp hc hy).aestronglyMeasurable
    (ae_of_all _ (norm_upperHorizontal_le_majorant hp hD hDecay hy.le))

omit [NormedSpace ℂ E] in
private theorem aestronglyMeasurable_upperBoundary {H : ℂ → E}
    (hc : ContinuousOn H {z | 0 ≤ z.im ∧ z ≠ 0}) :
    AEStronglyMeasurable (fun x : ℝ => H (x : ℂ)) volume := by
  have hc' : ContinuousOn (fun x : ℝ => H (x : ℂ)) ({0}ᶜ : Set ℝ) :=
    hc.comp continuous_ofReal.continuousOn (fun x hx =>
      ⟨by simp, ofReal_ne_zero.mpr (by simpa using hx)⟩)
  have hAE := hc'.aestronglyMeasurable (μ := volume) (measurableSet_singleton 0).compl
  have hmem : ∀ᵐ x : ℝ ∂volume, x ∈ ({0}ᶜ : Set ℝ) := by
    simpa using ae_real_ne_zero
  rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hAE

private theorem norm_integral_upperRectangle_base_le {H : ℂ → E} {p D : ℝ}
    (hp : 1 < p) (hD : 0 ≤ D)
    (hd : DifferentiableOn ℂ H {z | 0 < z.im})
    (hDecay : ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ D * (1 + ‖z‖) ^ (-p))
    {y A : ℝ} (hy : 0 < y) (hyA : y ≤ A) :
    ‖∫ x : ℝ in -A..A, H (upperHorizontal y x)‖ ≤ (4 * D) * A ^ (1 - p) := by
  have hA : 0 < A := hy.trans_le hyA
  have hNegA : -A ≤ A := by linarith
  have hC := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn H
    (upperHorizontal y (-A)) (upperHorizontal A A)
  simp only [upperHorizontal_re, upperHorizontal_im] at hC
  have hRect := hC
    (hd.continuousOn.mono (fun z hz => by
      change 0 < z.im
      change z.re ∈ uIcc (-A) A ∧ z.im ∈ uIcc y A at hz
      have hzIm := hz.2
      rw [uIcc_of_le hyA] at hzIm
      exact hy.trans_le hzIm.1))
    (hd.mono (fun z hz => by
      change 0 < z.im
      change z.re ∈ Ioo (min (-A) A) (max (-A) A) ∧ z.im ∈ Ioo (min y A) (max y A) at hz
      exact hy.trans (by simpa only [min_eq_left hyA] using hz.2.1)))
  change (∫ x in -A..A, H (upperHorizontal y x)) -
    (∫ x in -A..A, H (upperHorizontal A x)) +
    I • (∫ t in y..A, H (upperHorizontal t A)) -
    I • (∫ t in y..A, H (upperHorizontal t (-A))) = 0 at hRect
  let base := ∫ x in -A..A, H (upperHorizontal y x)
  let top := ∫ x in -A..A, H (upperHorizontal A x)
  let right := ∫ t in y..A, H (upperHorizontal t A)
  let left := ∫ t in y..A, H (upperHorizontal t (-A))
  change base - top + I • right - I • left = 0 at hRect
  have hEq : base = top - I • right + I • left := by
    calc
      base = (base - top + I • right - I • left) + (top - I • right + I • left) := by abel
      _ = _ := by rw [hRect, zero_add]
  have hBound (z : ℂ) (hz : 0 ≤ z.im) (hzNorm : A ≤ ‖z‖) :
      ‖H z‖ ≤ D * A ^ (-p) := by
    refine (hDecay z hz).trans (mul_le_mul_of_nonneg_left ?_ hD)
    apply Real.rpow_le_rpow_of_nonpos hA _ (by linarith)
    linarith
  have ht : ‖top‖ ≤ (D * A ^ (-p)) * (2 * A) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -A) (b := A) (f := fun x => H (upperHorizontal A x))
      (C := D * A ^ (-p)) (fun x _ => hBound _ (by rw [upperHorizontal_im]; exact hA.le)
        (by simpa only [abs_of_pos hA] using abs_le_norm_upperVertical x A))
    rw [abs_of_nonneg (sub_nonneg.mpr hNegA)] at hh
    simpa only [sub_neg_eq_add, two_mul] using hh
  have hside (x : ℝ) (hx : |x| = A) :
      ‖∫ t in y..A, H (upperHorizontal t x)‖ ≤ (D * A ^ (-p)) * A := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := y) (b := A) (f := fun t => H (upperHorizontal t x))
      (C := D * A ^ (-p)) (fun t ht => by
        rw [uIoc_of_le hyA] at ht
        exact hBound _ (by rw [upperHorizontal_im]; exact hy.le.trans ht.1.le)
          (by simpa only [hx] using abs_le_norm_upperHorizontal t x))
    refine hh.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hyA)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hy.le)
      (mul_nonneg hD (Real.rpow_nonneg hA.le _))
  have hr : ‖right‖ ≤ (D * A ^ (-p)) * A := hside A (abs_of_pos hA)
  have hl : ‖left‖ ≤ (D * A ^ (-p)) * A := hside (-A) (by simp [abs_of_pos hA])
  change ‖base‖ ≤ _
  rw [hEq]
  calc
    _ ≤ ‖top - I • right‖ + ‖I • left‖ := norm_add_le _ _
    _ ≤ ‖top‖ + ‖I • right‖ + ‖I • left‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (D * A ^ (-p)) * (2 * A) + (D * A ^ (-p)) * A + (D * A ^ (-p)) * A := by
      simp only [norm_smul, Complex.norm_I, one_mul]
      exact add_le_add (add_le_add ht hr) hl
    _ = (4 * D) * A ^ (1 - p) := by
      rw [sub_eq_add_neg, Real.rpow_add hA, Real.rpow_one]
      ring

private theorem integral_upperHorizontal_eq_zero [CompleteSpace E] {H : ℂ → E} {p D : ℝ}
    (hp : 1 < p) (hD : 0 ≤ D)
    (hd : DifferentiableOn ℂ H {z | 0 < z.im})
    (hc : ContinuousOn H {z | 0 ≤ z.im ∧ z ≠ 0})
    (hDecay : ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ D * (1 + ‖z‖) ^ (-p))
    {y : ℝ} (hy : 0 < y) :
    (∫ x, H (upperHorizontal y x)) = 0 := by
  have hInt := integrable_upperHorizontal hp hD hc hDecay hy
  have hConv := intervalIntegral_tendsto_integral hInt tendsto_neg_atTop_atBot tendsto_id
  have h0 : Tendsto (fun A : ℝ => ∫ x in -A..A, H (upperHorizontal y x)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have hlim : Tendsto (fun A : ℝ => (4 * D) * A ^ (1 - p)) atTop (𝓝 0) := by
      have hpower := tendsto_rpow_neg_atTop (y := p - 1) (by linarith : 0 < p - 1)
      simpa only [neg_sub, mul_zero] using hpower.const_mul (4 * D)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
    filter_upwards [eventually_ge_atTop y] with A hA
    exact norm_integral_upperRectangle_base_le hp hD hd hDecay hy hA
  exact tendsto_nhds_unique hConv h0

omit [NormedSpace ℂ E] in
private theorem tendsto_upperHorizontal_boundary {H : ℂ → E}
    (hc : ContinuousOn H {z | 0 ≤ z.im ∧ z ≠ 0}) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun y => H (upperHorizontal y x)) (𝓝[>] (0 : ℝ)) (𝓝 (H (x : ℂ))) := by
  have hxmem : (x : ℂ) ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} :=
    ⟨by simp, ofReal_ne_zero.mpr hx⟩
  apply (hc (x : ℂ) hxmem).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := ((continuous_upperVertical x).continuousAt (x := (0 : ℝ))).tendsto
    simpa only [upperHorizontal_zero] using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    exact ⟨by rw [upperHorizontal_im]; exact hy.le, upperHorizontal_ne_zero x hy⟩

/-- Cauchy-Goursat on rectangles above the real axis, followed by dominated
convergence down to the boundary. A bounded isolated boundary point is harmless
and uniform decay of order `p > 1` suffices at infinity. -/
theorem integrable_and_integral_eq_zero_of_upperHalfPlane [CompleteSpace E]
    {H : ℂ → E} {p : ℝ} (hp : 1 < p)
    (hd : DifferentiableOn ℂ H {z | 0 < z.im})
    (hc : ContinuousOn H {z | 0 ≤ z.im ∧ z ≠ 0})
    (hOrigin : ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → ‖z‖ < δ → ‖H z‖ ≤ M)
    (hInfinity : ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖H z‖ ≤ C * ‖z‖ ^ (-p)) :
    Integrable (fun x : ℝ => H (x : ℂ)) ∧ (∫ x : ℝ, H (x : ℂ)) = 0 := by
  obtain ⟨D, hD, hDecay⟩ := exists_upperHalfPlane_global_decay hp hc hOrigin hInfinity
  have hI := integrable_upperMajorant hp D
  refine ⟨hI.mono' (aestronglyMeasurable_upperBoundary hc) (ae_of_all _ fun x => ?_), ?_⟩
  · simpa only [upperHorizontal_zero] using norm_upperHorizontal_le_majorant hp hD hDecay
      (y := 0) le_rfl x
  have hLim : Tendsto (fun y => ∫ x : ℝ, H (upperHorizontal y x))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : ℝ, H (x : ℂ))) := by
    have hMeas : ∀ᶠ y in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (fun x => H (upperHorizontal y x)) volume := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
      exact (continuous_upperHorizontal_comp hc hy).aestronglyMeasurable
    have hBound : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ ∂volume,
        ‖H (upperHorizontal y x)‖ ≤ D * (1 + ‖x‖) ^ (-p) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
      exact ae_of_all _ (norm_upperHorizontal_le_majorant hp hD hDecay hy.le)
    have hPointwise : ∀ᵐ x : ℝ ∂volume,
        Tendsto (fun y => H (upperHorizontal y x)) (𝓝[>] (0 : ℝ)) (𝓝 (H (x : ℂ))) := by
      filter_upwards [ae_real_ne_zero] with x hx
      exact tendsto_upperHorizontal_boundary hc hx
    exact tendsto_integral_filter_of_dominated_convergence _ hMeas hBound hI hPointwise
  have hZero : Tendsto (fun y => ∫ x : ℝ, H (upperHorizontal y x))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
    refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : E)) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    exact (integral_upperHorizontal_eq_zero hp hD hd hc hDecay hy).symm
  exact tendsto_nhds_unique hLim hZero

end UpperHalfPlane

private def vanishingDiagonalCLM (i : Fin 2) : RHMatrix →L[ℂ] ℂ where
  toFun M := M i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

private def vanishingFirstColumnCLM (i : Fin 2) : RHMatrix →L[ℂ] ℂ where
  toFun M := M i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

/-- Equations (2.26)–(2.27) and the vanishing boundary columns used in
(2.28)–(2.29). The contour integral is zero and the Hermitian parts of the
two real jumps isolate the negative-axis columns. -/
theorem rhVanishing_columns_of_upperHalfPlane
    (Fplus Fminus : ℝ → RHMatrix) (H : ℂ → RHMatrix) (q : ℝ → ℂ)
    {p : ℝ} (hp : 1 < p)
    (hAnalytic : DifferentiableOn ℂ H {z | 0 < z.im})
    (hContinuous : ContinuousOn H {z | 0 ≤ z.im ∧ z ≠ 0})
    (hOrigin : ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → ‖z‖ < δ → ‖H z‖ ≤ M)
    (hInfinity : ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖H z‖ ≤ C * ‖z‖ ^ (-p))
    (hUnit : ∀ x < 0, ‖q x‖ = 1)
    (hNeg : ∀ x < 0, Fplus x = Fminus x * rhVanishingNegativeJump (q x))
    (hPos : ∀ x > 0, Fplus x = Fminus x * rhVanishingPositiveJump)
    (hH : ∀ x : ℝ, x ≠ 0 → H (x : ℂ) = Fplus x * (Fminus x)ᴴ)
    (hTrace : ContinuousOn Fminus (Iio 0)) :
    ∀ x < 0, ∀ i : Fin 2, Fminus x i 0 = 0 ∧ Fplus x i 1 = 0 := by
  obtain ⟨hIntegrable, hIntegral⟩ :=
    integrable_and_integral_eq_zero_of_upperHalfPlane hp hAnalytic hContinuous hOrigin hInfinity
  apply rhVanishing_columns_of_hermitianIntegral Fplus Fminus (fun x => H (x : ℂ)) q
    hUnit hNeg hPos hH
  · intro i
    exact (vanishingFirstColumnCLM i).continuous.comp_continuousOn hTrace
  · intro i
    exact (vanishingDiagonalCLM i).integrable_comp hIntegrable
  · intro i
    have h := (vanishingDiagonalCLM i).integral_comp_comm hIntegrable
    rw [hIntegral] at h
    change (∫ x : ℝ, H (x : ℂ) i i) = (0 : RHMatrix) i i at h
    simpa only [Matrix.zero_apply] using h

/-- A holomorphic lower-half-plane function with full continuous traces and
zero trace on the negative real axis vanishes in the lower half-plane. Extend
by zero into the upper-left quadrant and apply horizontal Morera gluing and
the identity principle. This promotes the boundary vanishing in (2.29). -/
theorem eqOn_lowerHalfPlane_zero_of_negative_boundary {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {g : ℂ → E}
    (hd : DifferentiableOn ℂ g {z | z.im < 0})
    (hc : ContinuousOn g {z | z.im ≤ 0 ∧ z ≠ 0})
    (hNeg : ∀ x : ℝ, x < 0 → g (x : ℂ) = 0) :
    EqOn g 0 {z | z.im < 0} := by
  let lower : Set ℂ := {z | z.im < 0}
  let left : Set ℂ := {z | z.re < 0}
  let U := lower ∪ left
  let f := fun z : ℂ => if z.im ≤ 0 then g z else 0
  have hOpenLower : IsOpen lower := isOpen_lt Complex.continuous_im continuous_const
  have hOpenLeft : IsOpen left := isOpen_lt Complex.continuous_re continuous_const
  have hOpen : IsOpen U := hOpenLower.union hOpenLeft
  have hZeroOff : (0 : ℂ) ∉ U := by simp [U, lower, left]
  have hClosed : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le Complex.continuous_im continuous_const
  have hfCont : ContinuousOn f U := by
    apply ContinuousOn.if
    · intro z hz
      have him : z.im = 0 := frontier_le_subset_eq Complex.continuous_im continuous_const hz.2
      have hre : z.re < 0 := hz.1.resolve_left (by
        change ¬z.im < 0
        rw [him]
        exact lt_irrefl 0)
      have hzRe : (z.re : ℂ) = z := by
        simpa only [him, Complex.ofReal_zero, zero_mul, add_zero] using Complex.re_add_im z
      rw [← hzRe]
      exact hNeg z.re hre
    · apply hc.mono
      intro z hz
      rw [hClosed.closure_eq] at hz
      exact ⟨hz.2, fun he => hZeroOff (he ▸ hz.1)⟩
    · exact continuousOn_const
  have hfDiff : DifferentiableOn ℂ f U := by
    refine differentiableOn_of_continuousOn_off_horizontal hOpen hfCont 0 (fun z _ hz => ?_)
    rcases lt_or_gt_of_ne hz with hz | hz
    · apply (hd.differentiableAt (hOpenLower.mem_nhds hz)).congr_of_eventuallyEq
      filter_upwards [hOpenLower.mem_nhds hz] with v hv
      change (if v.im ≤ 0 then g v else 0) = g v
      exact ite_eq_left hv.le
    · apply (differentiableAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with v hv
      change (if v.im ≤ 0 then g v else 0) = 0
      exact ite_eq_right (not_le.mpr hv)
  have hInter : (upperHorizontal (-1) (-1)) ∈ lower ∩ left := by
    simp [lower, left, upperHorizontal_re, upperHorizontal_im]
  have hPre : IsPreconnected U := IsPreconnected.union' ⟨_, hInter⟩
    (convex_halfSpace_im_lt 0).isPreconnected (convex_halfSpace_re_lt 0).isPreconnected
  let z₀ := upperHorizontal 1 (-1)
  have hz₀left : z₀ ∈ left := by simp [z₀, left, upperHorizontal_re]
  have hz₀up : 0 < z₀.im := by simp [z₀, upperHorizontal_im]
  have hEq : f =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀up] with v hv
    change (if v.im ≤ 0 then g v else 0) = 0
    exact ite_eq_right (not_le.mpr hv)
  have hAll := (hfDiff.analyticOnNhd hOpen).eqOn_zero_of_preconnected_of_eventuallyEq_zero hPre
    (show z₀ ∈ U from Or.inr hz₀left) hEq
  intro z hz
  have he := hAll (show z ∈ U from Or.inl hz)
  change (if z.im ≤ 0 then g z else 0) = 0 at he
  rwa [ite_eq_left hz.le] at he

end

end PainleveOrthogonalSymplectic
