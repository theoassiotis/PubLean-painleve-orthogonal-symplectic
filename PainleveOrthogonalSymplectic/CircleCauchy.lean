module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Function.Holder
public import PainleveOrthogonalSymplectic.RHSmallNorm
import Mathlib.Tactic

/-!
The scalar `L²` Cauchy boundary operators on the clockwise matching circle of
Section 3 of arXiv:2610.29947v1. The positive side is the exterior. The counterclockwise
Mathlib circle integral acquires a minus sign. Normalized Haar measure on the parameter
circle is normalized arclength on the contour. Fourier modes give the exact contour
formulas, norm bounds, and strong radial limits for arbitrary `L²` densities.
-/

open MeasureTheory
open scoped ENNReal Topology

public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- Scalar `L²` on the parameter circle of period `T`, with normalized Haar measure. -/
abbrev CircleL2 (T : ℝ) [hT : Fact (0 < T)] :=
  Lp ℂ 2 (@AddCircle.haarAddCircle T hT)

section FourierProjections

variable (T : ℝ) [Fact (0 < T)]

private def modeMaskLinear (p : ℤ → Prop) [DecidablePred p] :
    lp (fun _ : ℤ => ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ => ℂ) 2 where
  toFun f := ⟨fun n => if p n then f n else 0, (lp.memℓp f).mono' (fun n => by
    split_ifs <;> simp)⟩
  map_add' f g := lp.ext (funext fun n => by
    change (if p n then (f + g) n else 0) =
      (if p n then f n else 0) + (if p n then g n else 0)
    rw [lp.coeFn_add, Pi.add_apply]
    split_ifs <;> simp)
  map_smul' c f := lp.ext (funext fun n => by
    change (if p n then (c • f) n else 0) = c • (if p n then f n else 0)
    rw [lp.coeFn_smul, Pi.smul_apply]
    split_ifs <;> simp)

private theorem norm_modeMaskLinear_le (p : ℤ → Prop) [DecidablePred p]
    (f : lp (fun _ : ℤ => ℂ) 2) : ‖modeMaskLinear p f‖ ≤ ‖f‖ := by
  apply lp.norm_mono (by norm_num)
  intro n
  change ‖if p n then f n else 0‖ ≤ ‖f n‖
  split_ifs <;> simp

private def modeMask (p : ℤ → Prop) [DecidablePred p] :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  (modeMaskLinear p).mkContinuous 1 fun f => by simpa using norm_modeMaskLinear_le p f

private def circleFourierMask (p : ℤ → Prop) [DecidablePred p] :
    CircleL2 T →L[ℂ] CircleL2 T :=
  let e := (fourierBasis (T := T)).repr
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((modeMask p).comp e.toLinearIsometry.toContinuousLinearMap)

private theorem repr_circleFourierMask (p : ℤ → Prop) [DecidablePred p] (f : CircleL2 T)
    (n : ℤ) :
    (fourierBasis (T := T)).repr (circleFourierMask T p f) n =
      if p n then (fourierBasis (T := T)).repr f n else 0 := by
  change (fourierBasis (T := T)).repr
    ((fourierBasis (T := T)).repr.symm (modeMask p ((fourierBasis (T := T)).repr f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem norm_circleFourierMask_le (p : ℤ → Prop) [DecidablePred p] :
    ‖circleFourierMask T p‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖(fourierBasis (T := T)).repr.symm
    (modeMask p ((fourierBasis (T := T)).repr f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, one_mul]
  exact (norm_modeMaskLinear_le p ((fourierBasis (T := T)).repr f)).trans_eq (by simp)

/-- The exterior (`+`) trace operator for a clockwise circle. -/
def circleCauchyPlus : CircleL2 T →L[ℂ] CircleL2 T :=
  circleFourierMask T (fun n => n < 0)

/-- The interior (`−`) trace operator for a clockwise circle. -/
def circleCauchyMinus : CircleL2 T →L[ℂ] CircleL2 T :=
  -circleFourierMask T (fun n => 0 ≤ n)

theorem fourierCoeff_circleCauchyPlus (f : CircleL2 T) (n : ℤ) :
    fourierCoeff (circleCauchyPlus T f) n = if n < 0 then fourierCoeff f n else 0 := by
  simp only [← fourierBasis_repr]
  exact repr_circleFourierMask T (fun k => k < 0) f n

theorem fourierCoeff_circleCauchyMinus (f : CircleL2 T) (n : ℤ) :
    fourierCoeff (circleCauchyMinus T f) n = if 0 ≤ n then -fourierCoeff f n else 0 := by
  simp only [← fourierBasis_repr, circleCauchyMinus, neg_apply, map_neg,
    lp.coeFn_neg, Pi.neg_apply, repr_circleFourierMask]
  split_ifs <;> simp

theorem circleCauchyPlus_sub_circleCauchyMinus :
    circleCauchyPlus T - circleCauchyMinus T = ContinuousLinearMap.id ℂ (CircleL2 T) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (fourierBasis (T := T)).repr.injective
  apply lp.ext
  funext n
  simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
    fourierBasis_repr, fourierCoeff_circleCauchyPlus, fourierCoeff_circleCauchyMinus]
  by_cases h : n < 0
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

theorem norm_circleCauchyPlus_le : ‖circleCauchyPlus T‖ ≤ 1 :=
  norm_circleFourierMask_le T (fun n => n < 0)

theorem norm_circleCauchyMinus_le : ‖circleCauchyMinus T‖ ≤ 1 := by
  simpa only [circleCauchyMinus, norm_neg] using norm_circleFourierMask_le T (fun n => 0 ≤ n)

private theorem circleFourierMask_apply_fourierLp (p : ℤ → Prop) [DecidablePred p]
    (n : ℤ) :
    circleFourierMask T p (fourierLp 2 n) = if p n then fourierLp 2 n else 0 := by
  have hrepr : (fourierBasis (T := T)).repr (fourierLp 2 n) = lp.single 2 n 1 := by
    rw [← coe_fourierBasis, HilbertBasis.repr_self]
  apply (fourierBasis (T := T)).repr.injective
  apply lp.ext
  funext k
  rw [repr_circleFourierMask]
  by_cases hk : k = n
  · subst k
    by_cases hn : p n <;> simp [hn]
  · have hzero : (fourierBasis (T := T)).repr (fourierLp 2 n) k = 0 := by
      rw [hrepr, lp.single_apply_ne _ _ _ hk]
    by_cases hn : p n <;> by_cases hpk : p k <;> simp [hn, hpk, hzero]

theorem circleCauchyPlus_apply_fourierLp (n : ℤ) :
    circleCauchyPlus T (fourierLp 2 n) = if n < 0 then fourierLp 2 n else 0 :=
  circleFourierMask_apply_fourierLp T (fun k => k < 0) n

theorem circleCauchyMinus_apply_fourierLp (n : ℤ) :
    circleCauchyMinus T (fourierLp 2 n) = if 0 ≤ n then -fourierLp 2 n else 0 := by
  rw [circleCauchyMinus, neg_apply, circleFourierMask_apply_fourierLp]
  split_ifs <;> simp

private theorem dense_circleModes {T : ℝ} [Fact (0 < T)] :
    Dense (Submodule.span ℂ (Set.range (fourierLp (T := T) 2)) : Set (CircleL2 T)) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    span_fourierLp_closure_eq_top (by simp), Submodule.top_coe]

/-- A bounded linear operator on circle `L²` is determined by its action on the
Laurent modes. Consequently the contour formulas characterize the bounded extensions. -/
theorem circleL2_operator_ext (A B : CircleL2 T →L[ℂ] CircleL2 T)
    (h : ∀ n : ℤ, A (fourierLp 2 n) = B (fourierLp 2 n)) : A = B := by
  apply ContinuousLinearMap.ext_on dense_circleModes
  rintro _ ⟨n, rfl⟩
  exact h n

theorem circleCauchyPlus_comp_self :
    (circleCauchyPlus T).comp (circleCauchyPlus T) = circleCauchyPlus T := by
  apply circleL2_operator_ext
  intro n
  simp only [ContinuousLinearMap.comp_apply]
  by_cases hn : n < 0 <;> simp [circleCauchyPlus_apply_fourierLp, hn]

theorem circleCauchyMinus_comp_self :
    (circleCauchyMinus T).comp (circleCauchyMinus T) = -circleCauchyMinus T := by
  apply circleL2_operator_ext
  intro n
  simp only [ContinuousLinearMap.comp_apply]
  by_cases hn : 0 ≤ n <;> simp [circleCauchyMinus_apply_fourierLp, hn]

end FourierProjections

section LaurentIntegrals

open Complex Metric Set
open scoped Real

private theorem two_pi_I_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

/-- The clockwise normalized Cauchy transform of the Laurent mode `w ^ n`. Mathlib's
`circleIntegral` uses the counterclockwise orientation, so we use a leading minus sign. -/
@[expose] def clockwiseLaurentCauchy (R : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  -(2 * Real.pi * I : ℂ)⁻¹ * (∮ w in C(0, R), w ^ n / (w - z))

private theorem circleIntegrable_laurent {R : ℝ} (hR : 0 < R) (n : ℤ) :
    CircleIntegrable (fun w : ℂ => w ^ n) 0 R :=
  (continuousOn_id.zpow₀ n fun w hw => Or.inl (by
    apply ne_of_mem_of_not_mem hw
    simpa [mem_sphere_iff_norm] using hR.ne)).circleIntegrable hR.le

private theorem circleIntegrable_laurentDiv {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : ‖z‖ ≠ R) (n : ℤ) :
    CircleIntegrable (fun w : ℂ => w ^ n / (w - z)) 0 R := by
  apply ContinuousOn.circleIntegrable hR.le
  apply ContinuousOn.div
  · exact continuousOn_id.zpow₀ n fun w hw => Or.inl (by
      apply ne_of_mem_of_not_mem hw
      simpa [mem_sphere_iff_norm] using hR.ne)
  · exact continuousOn_id.sub continuousOn_const
  · intro w hw
    apply sub_ne_zero.mpr
    exact ne_of_mem_of_not_mem hw (by simpa [mem_sphere_iff_norm] using hz)

private theorem integral_laurent {R : ℝ} (hR : 0 < R) (n : ℤ) :
    (∮ w in C(0, R), (w : ℂ) ^ n) = if n = -1 then (2 * Real.pi * I : ℂ) else 0 := by
  split_ifs with h
  · subst n
    simpa [zpow_neg_one] using circleIntegral.integral_sub_inv_of_mem_ball
      (show (0 : ℂ) ∈ ball 0 R by simpa)
  · simpa using circleIntegral.integral_sub_zpow_of_ne h (0 : ℂ) 0 R

private theorem clockwiseLaurentCauchy_next {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : ‖z‖ ≠ R) (n : ℤ) :
    clockwiseLaurentCauchy R (n + 1) z =
      z * clockwiseLaurentCauchy R n z - if n = -1 then 1 else 0 := by
  have heq : (∮ w in C(0, R), w ^ (n + 1) / (w - z)) =
      (∮ w in C(0, R), z * (w ^ n / (w - z)) + w ^ n) := by
    apply circleIntegral.integral_congr hR.le
    intro w hw
    have hw₀ : w ≠ 0 := ne_of_mem_of_not_mem hw (by simpa [mem_sphere_iff_norm] using hR.ne)
    have hwz : w ≠ z :=
      ne_of_mem_of_not_mem hw (by simpa [mem_sphere_iff_norm] using hz)
    dsimp
    rw [zpow_add₀ hw₀, zpow_one]
    field_simp
    ring
  have hmul : CircleIntegrable (fun w : ℂ => z * (w ^ n / (w - z))) 0 R :=
    (circleIntegrable_laurentDiv hR hz n).const_smul
  rw [clockwiseLaurentCauchy, heq,
    circleIntegral.integral_add hmul
      (circleIntegrable_laurent hR n),
    circleIntegral.integral_const_mul, integral_laurent hR, clockwiseLaurentCauchy]
  split_ifs <;> field_simp [two_pi_I_ne_zero] <;> ring

private theorem clockwiseLaurentCauchy_zero_inside {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    clockwiseLaurentCauchy R 0 z = -1 := by
  simp only [clockwiseLaurentCauchy, zpow_zero, one_div]
  rw [circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr hz),
    neg_mul, inv_mul_cancel₀ two_pi_I_ne_zero]

private theorem clockwiseLaurentCauchy_zero_outside {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : R < ‖z‖) :
    clockwiseLaurentCauchy R 0 z = 0 := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => (w - z)⁻¹) (closedBall 0 R) := by
    apply (differentiableOn_id.sub_const z).inv
    intro w hw
    apply sub_ne_zero.mpr
    intro h
    change w = z at h
    subst w
    exact (not_le.mpr hz) (mem_closedBall_zero_iff.mp hw)
  rw [clockwiseLaurentCauchy]
  simp only [zpow_zero, one_div]
  rw [(hdiff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le, mul_zero]

private theorem clockwiseLaurentCauchy_at_center {R : ℝ} (hR : 0 < R) (n : ℤ) :
    clockwiseLaurentCauchy R n 0 = if n = 0 then -1 else 0 := by
  have heq : (∮ w in C(0, R), w ^ n / (w - 0)) = (∮ w in C(0, R), w ^ (n - 1)) := by
    apply circleIntegral.integral_congr hR.le
    intro w hw
    have hw₀ : w ≠ 0 := ne_of_mem_of_not_mem hw (by simpa [mem_sphere_iff_norm] using hR.ne)
    dsimp
    rw [sub_zero, zpow_sub₀ hw₀, zpow_one]
  rw [clockwiseLaurentCauchy, heq, integral_laurent hR]
  by_cases hn : n = 0
  · subst n
    simp only [zero_sub, ite_true, neg_mul]
    rw [inv_mul_cancel₀ two_pi_I_ne_zero]
  · have hprev : n - 1 ≠ -1 := by omega
    simp [hn, hprev]

private theorem int_rec_eq {z : ℂ} (hz : z ≠ 0) {f g : ℤ → ℂ} (h0 : f 0 = g 0)
    (hf : ∀ n, f (n + 1) = z * f n - if n = -1 then 1 else 0)
    (hg : ∀ n, g (n + 1) = z * g n - if n = -1 then 1 else 0) :
    ∀ n, f n = g n := by
  intro n
  induction n using Int.inductionOn' (b := 0) with
  | zero => exact h0
  | succ k _ ih => rw [hf, hg, ih]
  | pred k _ ih =>
    have hnext : k - 1 + 1 = k := by omega
    have heq := (hf (k - 1)).symm.trans
      ((by simpa only [hnext] using ih : f (k - 1 + 1) = g (k - 1 + 1)).trans (hg (k - 1)))
    exact mul_left_cancel₀ hz (sub_left_inj.mp heq)

/-- On the interior of a clockwise circle the Cauchy transform is the negative of the
nonnegative Laurent modes. Negative modes have zero interior transform. -/
theorem clockwiseLaurentCauchy_inside {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) (n : ℤ) :
    clockwiseLaurentCauchy R n z = if 0 ≤ n then -(z ^ n) else 0 := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hz
  rcases eq_or_ne z 0 with rfl | hz₀
  · rw [clockwiseLaurentCauchy_at_center hR]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · by_cases hnonneg : 0 ≤ n <;> simp [hn, hnonneg, zero_zpow _ hn]
  refine int_rec_eq hz₀ (f := fun k => clockwiseLaurentCauchy R k z)
    (g := fun k => if 0 ≤ k then -(z ^ k) else 0)
    ?_ (clockwiseLaurentCauchy_next hR hz.ne) ?_ n
  · simpa using clockwiseLaurentCauchy_zero_inside hz
  · intro k
    rcases eq_or_ne k (-1) with rfl | hk
    · norm_num
    · by_cases h : k < -1
      · have h' : k + 1 < 0 := by omega
        simp [hk, not_le.mpr h', show ¬0 ≤ k by omega]
      · have h' : 0 ≤ k := by omega
        have h'' : 0 ≤ k + 1 := by omega
        simp [hk, h', h'', zpow_add₀ hz₀, mul_comm]

/-- On the exterior of a clockwise circle the Cauchy transform preserves the negative
Laurent modes and vanishes on the nonnegative modes. -/
theorem clockwiseLaurentCauchy_outside {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : R < ‖z‖) (n : ℤ) :
    clockwiseLaurentCauchy R n z = if n < 0 then z ^ n else 0 := by
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hR.trans hz)
  refine int_rec_eq hz₀ (f := fun k => clockwiseLaurentCauchy R k z)
    (g := fun k => if k < 0 then z ^ k else 0)
    ?_ (clockwiseLaurentCauchy_next hR hz.ne') ?_ n
  · simpa using clockwiseLaurentCauchy_zero_outside hR hz
  · intro k
    rcases eq_or_ne k (-1) with rfl | hk
    · simp [mul_inv_cancel₀ hz₀]
    · by_cases h : k < -1
      · have h' : k + 1 < 0 := by omega
        simp [hk, h', show k < 0 by omega, zpow_add₀ hz₀, mul_comm]
      · have h' : 0 ≤ k := by omega
        have h'' : 0 ≤ k + 1 := by omega
        simp [hk, not_lt.mpr h', not_lt.mpr h'']

end LaurentIntegrals

section RadialTraces

open Complex Set Filter
open scoped Real

variable {T : ℝ}

/-- Radius `r` and angular parameter `x` on the circle of period `T`. -/
@[expose] def circleRadialPoint (r : ℝ) (x : AddCircle T) : ℂ :=
  (r : ℂ) * fourier 1 x

theorem continuous_circleRadialPoint (r : ℝ) :
    Continuous (circleRadialPoint (T := T) r) :=
  continuous_const.mul (fourier (T := T) 1).continuous

theorem norm_circleRadialPoint (r : ℝ) (x : AddCircle T) :
    ‖circleRadialPoint r x‖ = |r| := by
  rw [circleRadialPoint, fourier_one, norm_mul, Circle.norm_coe, mul_one, norm_real,
    Real.norm_eq_abs]

private theorem circleRadialPoint_pow (r : ℝ) (x : AddCircle T) (n : ℤ) :
    (circleRadialPoint r x) ^ n = (r : ℂ) ^ n * fourier n x := by
  rw [circleRadialPoint, mul_zpow, fourier_one, fourier_apply, AddCircle.toCircle_zsmul,
    Circle.coe_zpow]

/-- The actual integral of the normalized Laurent mode `(w / R) ^ n`. -/
def clockwiseNormalizedLaurentCauchy (R : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  -(2 * Real.pi * I : ℂ)⁻¹ * (∮ w in C(0, R), (w / (R : ℂ)) ^ n / (w - z))

private theorem clockwiseNormalizedLaurentCauchy_eq (R : ℝ) (n : ℤ) (z : ℂ) :
    clockwiseNormalizedLaurentCauchy R n z = ((R : ℂ) ^ n)⁻¹ * clockwiseLaurentCauchy R n z := by
  have hEq : (fun w : ℂ => (w / (R : ℂ)) ^ n / (w - z)) =
      (fun w : ℂ => ((R : ℂ) ^ n)⁻¹ * (w ^ n / (w - z))) := by
    funext w
    rw [div_zpow]
    ring
  rw [clockwiseNormalizedLaurentCauchy, hEq, circleIntegral.integral_const_mul,
    clockwiseLaurentCauchy]
  ring

private theorem continuousAt_circleRadialPoint_pow {R : ℝ} (hR : 0 < R)
    (x : AddCircle T) (n : ℤ) :
    ContinuousAt (fun r : ℝ => (circleRadialPoint r x) ^ n) R := by
  have hne : circleRadialPoint R x ≠ 0 := by
    apply norm_pos_iff.mp
    simpa [norm_circleRadialPoint, abs_of_pos hR] using hR
  have hcont : ContinuousAt (fun r : ℝ => circleRadialPoint r x) R :=
    (continuous_ofReal.mul continuous_const).continuousAt
  exact ContinuousAt.comp (f := fun r : ℝ => circleRadialPoint r x) (x := R)
    (continuousAt_zpow₀ _ n (Or.inl hne)) hcont

theorem tendsto_clockwiseNormalizedLaurentCauchy_exterior {R : ℝ} (hR : 0 < R)
    (n : ℤ) (x : AddCircle T) :
    Tendsto (fun r => clockwiseNormalizedLaurentCauchy R n (circleRadialPoint r x))
      (𝓝[>] R) (𝓝 (if n < 0 then fourier n x else 0)) := by
  have hlim : Tendsto (fun r => if n < 0 then ((R : ℂ) ^ n)⁻¹ * (circleRadialPoint r x) ^ n else 0)
      (𝓝[>] R) (𝓝 (if n < 0 then fourier n x else 0)) := by
    split_ifs with hn
    · have hRn : (R : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (ofReal_ne_zero.mpr hR.ne')
      simpa [circleRadialPoint_pow, ← mul_assoc, inv_mul_cancel₀ hRn] using
        ((continuousAt_circleRadialPoint_pow hR x n).const_mul
          (((R : ℂ) ^ n)⁻¹)).continuousWithinAt.tendsto
    · exact tendsto_const_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi R)] with r hr
  have hzr : R < ‖circleRadialPoint r x‖ := by
    rwa [norm_circleRadialPoint, abs_of_pos (hR.trans hr)]
  rw [clockwiseNormalizedLaurentCauchy_eq, clockwiseLaurentCauchy_outside hR hzr]
  split_ifs <;> simp

theorem tendsto_clockwiseNormalizedLaurentCauchy_interior {R : ℝ} (hR : 0 < R)
    (n : ℤ) (x : AddCircle T) :
    Tendsto (fun r => clockwiseNormalizedLaurentCauchy R n (circleRadialPoint r x))
      (𝓝[<] R) (𝓝 (if 0 ≤ n then -fourier n x else 0)) := by
  have hlim : Tendsto
      (fun r => if 0 ≤ n then ((R : ℂ) ^ n)⁻¹ * -(circleRadialPoint r x) ^ n else 0)
      (𝓝[<] R) (𝓝 (if 0 ≤ n then -fourier n x else 0)) := by
    split_ifs with hn
    · have hRn : (R : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (ofReal_ne_zero.mpr hR.ne')
      simpa [circleRadialPoint_pow, ← mul_assoc, inv_mul_cancel₀ hRn] using
        (((continuousAt_circleRadialPoint_pow hR x n).neg).const_mul
          (((R : ℂ) ^ n)⁻¹)).continuousWithinAt.tendsto
    · exact tendsto_const_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio R), mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR)]
    with r hr hr₀
  have hzr : ‖circleRadialPoint r x‖ < R := by rwa [norm_circleRadialPoint, abs_of_pos hr₀]
  rw [clockwiseNormalizedLaurentCauchy_eq, clockwiseLaurentCauchy_inside hzr]
  split_ifs <;> simp

variable [Fact (0 < T)]

/-- On each Fourier mode, the exterior trace of the contour integral agrees almost
everywhere with the bounded `C₊` operator on the parameter circle. -/
theorem ae_tendsto_clockwiseNormalizedLaurentCauchy_plus {R : ℝ} (hR : 0 < R) (n : ℤ) :
    ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      Tendsto (fun r => clockwiseNormalizedLaurentCauchy R n (circleRadialPoint r x))
        (𝓝[>] R) (𝓝 (circleCauchyPlus T (fourierLp 2 n) x)) := by
  rw [circleCauchyPlus_apply_fourierLp]
  split_ifs with hn
  · filter_upwards [coeFn_fourierLp 2 n] with x hx
    rw [hx]
    simpa [hn] using tendsto_clockwiseNormalizedLaurentCauchy_exterior hR n x
  · filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := @AddCircle.haarAddCircle T _)] with x hx
    rw [hx]
    simpa [hn] using tendsto_clockwiseNormalizedLaurentCauchy_exterior hR n x

/-- On each Fourier mode, the interior trace of the contour integral agrees almost
everywhere with the bounded `C₋` operator on the parameter circle. -/
theorem ae_tendsto_clockwiseNormalizedLaurentCauchy_minus {R : ℝ} (hR : 0 < R) (n : ℤ) :
    ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      Tendsto (fun r => clockwiseNormalizedLaurentCauchy R n (circleRadialPoint r x))
        (𝓝[<] R) (𝓝 (circleCauchyMinus T (fourierLp 2 n) x)) := by
  rw [circleCauchyMinus_apply_fourierLp]
  split_ifs with hn
  · filter_upwards [coeFn_fourierLp 2 n, Lp.coeFn_neg (fourierLp 2 n)] with x hx hx'
    rw [hx', Pi.neg_apply, hx]
    simpa [hn] using tendsto_clockwiseNormalizedLaurentCauchy_interior hR n x
  · filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := @AddCircle.haarAddCircle T _)] with x hx
    rw [hx]
    simpa [hn] using tendsto_clockwiseNormalizedLaurentCauchy_interior hR n x

end RadialTraces

section CircleKernel

open Complex Set Filter
open scoped Real

variable {T : ℝ} [Fact (0 < T)]

local notation "μ" => (@AddCircle.haarAddCircle T _)

private theorem circleL2_integrable (f : CircleL2 T) : Integrable f μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))

private theorem integral_norm_le_circleL2_norm (f : CircleL2 T) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  have hf := circleL2_integrable f
  rw [← L1.norm_of_fun_eq_integral_norm hf, Lp.norm_def, Lp.norm_def]
  rw [eLpNorm_congr_ae hf.coeFn_toL1]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private theorem norm_circleKernel_curry_le (K : C(AddCircle T × AddCircle T, ℂ))
    (y : AddCircle T) : ‖K.curry y‖ ≤ ‖K‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x
  exact ContinuousMap.norm_coe_le_norm K (y, x)

private theorem integrable_circleKernel_integrand (K : C(AddCircle T × AddCircle T, ℂ))
    (f : CircleL2 T) :
    Integrable (fun y => f y • K.curry y) μ :=
  (circleL2_integrable f).smul_bdd ‖K‖ K.curry.continuous.aestronglyMeasurable
    (ae_of_all μ (norm_circleKernel_curry_le K))

private def circleKernelLinear (K : C(AddCircle T × AddCircle T, ℂ)) :
    CircleL2 T →ₗ[ℂ] C(AddCircle T, ℂ) where
  toFun f := ∫ y, f y • K.curry y ∂μ
  map_add' f g := by
    change (∫ y, (f + g) y • K.curry y ∂μ) =
      (∫ y, f y • K.curry y ∂μ) + (∫ y, g y • K.curry y ∂μ)
    rw [← integral_add (integrable_circleKernel_integrand K f)
      (integrable_circleKernel_integrand K g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply, add_smul]
  map_smul' c f := by
    change (∫ y, (c • f) y • K.curry y ∂μ) = c • (∫ y, f y • K.curry y ∂μ)
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_smul]
    rfl

private theorem norm_circleKernelLinear_le (K : C(AddCircle T × AddCircle T, ℂ))
    (f : CircleL2 T) : ‖circleKernelLinear K f‖ ≤ ‖K‖ * ‖f‖ := by
  change ‖∫ y, f y • K.curry y ∂μ‖ ≤ _
  calc
    _ ≤ ∫ y, ‖f y • K.curry y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖K‖ * ‖f y‖ ∂μ := by
      apply integral_mono (integrable_circleKernel_integrand K f).norm
        ((circleL2_integrable f).norm.const_mul ‖K‖)
      intro y
      change ‖f y • K.curry y‖ ≤ ‖K‖ * ‖f y‖
      rw [norm_smul, mul_comm ‖f y‖]
      exact mul_le_mul_of_nonneg_right (norm_circleKernel_curry_le K y) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_norm_le_circleL2_norm f) (norm_nonneg _)

private def circleKernelCLM (K : C(AddCircle T × AddCircle T, ℂ)) :
    CircleL2 T →L[ℂ] C(AddCircle T, ℂ) :=
  (circleKernelLinear K).mkContinuous ‖K‖ (norm_circleKernelLinear_le K)

private theorem circleKernelCLM_apply_apply (K : C(AddCircle T × AddCircle T, ℂ))
    (f : CircleL2 T) (x : AddCircle T) :
    circleKernelCLM K f x = ∫ y, f y * K (y, x) ∂μ := by
  change (ContinuousMap.evalCLM (R := ℂ) x)
    (∫ y, f y • K.curry y ∂μ) = _
  rw [← (ContinuousMap.evalCLM (R := ℂ) x).integral_comp_comm
    (integrable_circleKernel_integrand K f)]
  rfl

private def circleCauchyKernel {R r : ℝ} (hR : 0 < R) (hr : |r| ≠ R) :
    C(AddCircle T × AddCircle T, ℂ) where
  toFun p := -(circleRadialPoint R p.1 / (circleRadialPoint R p.1 - circleRadialPoint r p.2))
  continuous_toFun := by
    apply Continuous.neg
    apply Continuous.div
    · exact (continuous_const.mul (fourier (T := T) 1).continuous).comp continuous_fst
    · exact ((continuous_const.mul (fourier (T := T) 1).continuous).comp continuous_fst).sub
        ((continuous_const.mul (fourier (T := T) 1).continuous).comp continuous_snd)
    · intro p
      apply sub_ne_zero.mpr
      intro h
      have hnorm := congrArg norm h
      rw [norm_circleRadialPoint, norm_circleRadialPoint, abs_of_pos hR] at hnorm
      exact hr hnorm.symm

/-- The clockwise Cauchy transform evaluated on the circle of radius `r`.
For `0 < R` and `|r| ≠ R`, this acts by the contour kernel, pulled back to
normalized angular measure. It is extended by zero at the excluded radii. -/
def circleCauchyAtRadius (T : ℝ) [Fact (0 < T)] (R r : ℝ) :
    CircleL2 T →L[ℂ] CircleL2 T :=
  if h : 0 < R ∧ |r| ≠ R then
    (ContinuousMap.toLp 2 (@AddCircle.haarAddCircle T _) ℂ).comp
      (circleKernelCLM (circleCauchyKernel h.1 h.2))
  else 0

/-- With normalized angular measure, the contour Jacobian is the numerator
`circleRadialPoint R y` and clockwise orientation gives the leading minus. -/
theorem coeFn_circleCauchyAtRadius {R r : ℝ} (hR : 0 < R) (hr : |r| ≠ R)
    (f : CircleL2 T) :
    circleCauchyAtRadius T R r f =ᵐ[μ] fun x =>
      ∫ y, f y * -(circleRadialPoint R y / (circleRadialPoint R y - circleRadialPoint r x)) ∂μ := by
  rw [circleCauchyAtRadius, dite_eq_left ⟨hR, hr⟩, ContinuousLinearMap.comp_apply]
  have h := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ
    (circleKernelCLM (circleCauchyKernel hR hr) f)
  filter_upwards [h] with x hx
  rw [hx, circleKernelCLM_apply_apply]
  rfl

private theorem integral_circleAngular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : AddCircle T → E) :
    (∫ x, F x ∂μ) = (2 * π)⁻¹ •
      (∫ θ in (0 : ℝ)..2 * π, F ((T / (2 * π) * θ : ℝ) : AddCircle T)) := by
  have hT : 0 < T := Fact.out
  have hπ : 0 < 2 * π := by positivity
  have hratio : T / (2 * π) ≠ 0 := div_ne_zero hT.ne' hπ.ne'
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0, zero_add]
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => F (x : AddCircle T)) hratio,
    mul_zero, div_mul_cancel₀ _ hπ.ne', smul_smul]
  congr 1
  field_simp

private theorem circleRadialPoint_rescale (R θ : ℝ) :
    circleRadialPoint R ((T / (2 * π) * θ : ℝ) : AddCircle T) = circleMap 0 R θ := by
  have hT : 0 < T := Fact.out
  rw [circleRadialPoint, fourier_coe_apply, circleMap_zero]
  congr 2
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  field_simp [hπ, hTc]

/-- Normalized Haar measure on the parameter circle becomes normalized arclength
under the radius-`R` parametrization, with its exact speed and circumference. -/
theorem integral_normalizedArclength_circleRadialPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R) (g : ℂ → E) :
    (∫ x : AddCircle T, g (circleRadialPoint R x) ∂μ) =
      (2 * π * R)⁻¹ • (∫ θ in (0 : ℝ)..2 * π,
        ‖deriv (circleMap 0 R) θ‖ • g (circleMap 0 R θ)) := by
  rw [integral_circleAngular (fun x => g (circleRadialPoint R x))]
  simp_rw [circleRadialPoint_rescale, deriv_circleMap, norm_mul, norm_circleMap_zero,
    abs_of_pos hR, norm_I, mul_one, intervalIntegral.integral_smul, smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero, hR.ne']

private theorem integral_circleCauchyKernel_eq_circleIntegral {R : ℝ}
    (g : ℂ → ℂ) (z : ℂ) :
    (∫ y : AddCircle T, g (circleRadialPoint R y) *
      -(circleRadialPoint R y / (circleRadialPoint R y - z)) ∂μ) =
      -(2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), g w / (w - z)) := by
  rw [integral_circleAngular (fun y => g (circleRadialPoint R y) *
    -(circleRadialPoint R y / (circleRadialPoint R y - z))), circleIntegral]
  simp_rw [circleRadialPoint_rescale, deriv_circleMap, smul_eq_mul]
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [real_smul, ofReal_inv]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ, I_ne_zero]

/-- The `L²`-valued radial operator is represented by the normalized clockwise
complex contour integral whenever `g` represents the angular density `f`. -/
theorem coeFn_circleCauchyAtRadius_eq_circleIntegral {R r : ℝ} (hR : 0 < R)
    (hr : |r| ≠ R) (f : CircleL2 T) (g : ℂ → ℂ)
    (hg : f =ᵐ[μ] fun y => g (circleRadialPoint R y)) :
    circleCauchyAtRadius T R r f =ᵐ[μ] fun x =>
      -(2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), g w / (w - circleRadialPoint r x)) := by
  filter_upwards [coeFn_circleCauchyAtRadius hR hr f] with x hx
  rw [hx]
  trans (∫ y : AddCircle T, g (circleRadialPoint R y) *
      -(circleRadialPoint R y / (circleRadialPoint R y - circleRadialPoint r x)) ∂μ)
  · apply integral_congr_ae
    filter_upwards [hg] with y hy
    rw [hy]
  · exact integral_circleCauchyKernel_eq_circleIntegral (T := T) g (circleRadialPoint r x)

private theorem intervalIntegrable_circleAngular {F : AddCircle T → ℂ}
    (hF : Integrable F μ) :
    IntervalIntegrable (fun θ : ℝ => F ((T / (2 * π) * θ : ℝ) : AddCircle T)) volume 0 (2 * π) := by
  have hT : 0 < T := Fact.out
  have hπ : 0 < 2 * π := by positivity
  have hvol : Integrable F volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have hrestrict := (AddCircle.measurePreserving_mk T 0).integrable_comp_of_integrable hvol
  rw [zero_add] at hrestrict
  let k := T / (2 * π)
  have hk : 0 < k := div_pos hT hπ
  have hkT : T / k = 2 * π := by
    dsimp [k]
    field_simp
  have hpre : (fun θ : ℝ => k * θ) ⁻¹' Ioc 0 T = Ioc 0 (2 * π) := by
    rw [preimage_const_mul_Ioc₀ 0 T hk, zero_div, hkT]
  have hmap : Measure.map (fun θ : ℝ => k * θ) (volume.restrict (Ioc 0 (2 * π))) =
      ENNReal.ofReal |k⁻¹| • volume.restrict (Ioc 0 T) := by
    rw [← hpre, ← Measure.restrict_map (measurable_const_mul k) measurableSet_Ioc,
      Real.map_volume_mul_left hk.ne', Measure.restrict_smul]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le]
  change Integrable ((F ∘ ((↑) : ℝ → AddCircle T)) ∘ fun θ : ℝ => k * θ)
    (volume.restrict (Ioc 0 (2 * π)))
  apply ((Homeomorph.mulLeft₀ k hk.ne').isClosedEmbedding.measurableEmbedding.integrable_map_iff).mp
  change Integrable (F ∘ ((↑) : ℝ → AddCircle T))
    (Measure.map (fun θ : ℝ => k * θ) (volume.restrict (Ioc 0 (2 * π))))
  rw [hmap]
  exact hrestrict.smul_measure ENNReal.ofReal_ne_top

/-- An angular representative of an `L²` density gives a genuinely integrable
contour kernel at every point off the circle. -/
theorem circleIntegrable_circleCauchy_density {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : ‖z‖ ≠ R) (f : CircleL2 T) (g : ℂ → ℂ)
    (hg : f =ᵐ[μ] fun y => g (circleRadialPoint R y)) :
    CircleIntegrable (fun w => g w / (w - z)) 0 R := by
  let k : C(AddCircle T, ℂ) :=
    ⟨fun y => (circleRadialPoint R y - z)⁻¹, by
      apply Continuous.inv₀
      · exact (continuous_const.mul (fourier (T := T) 1).continuous).sub continuous_const
      · intro y
        apply sub_ne_zero.mpr
        intro h
        have hnorm := congrArg norm h
        rw [norm_circleRadialPoint, abs_of_pos hR] at hnorm
        exact hz hnorm.symm⟩
  have hga : Integrable (fun y => g (circleRadialPoint R y)) μ := (circleL2_integrable f).congr hg
  have hkernel := hga.bdd_smul ‖k‖ k.continuous.aestronglyMeasurable
    (ae_of_all μ fun y => ContinuousMap.norm_coe_le_norm k y)
  have hkernel' : Integrable (fun y => g (circleRadialPoint R y) / (circleRadialPoint R y - z)) μ := by
    convert hkernel using 1
    funext y
    exact div_eq_inv_mul _ _
  change IntervalIntegrable (fun θ : ℝ => g (circleMap 0 R θ) / (circleMap 0 R θ - z)) volume 0 (2 * π)
  simpa only [circleRadialPoint_rescale] using intervalIntegrable_circleAngular hkernel'

/-- Every `L²` density has a representative on the complex circle that makes the
off-circle contour integral well-defined and represents its radial (L^2) operator. -/
theorem exists_circleCauchy_contourDensity {R : ℝ} (hR : 0 < R) (f : CircleL2 T) :
    ∃ g : ℂ → ℂ, (∀ x, g (circleRadialPoint R x) = f x) ∧
      (∀ z : ℂ, ‖z‖ ≠ R → CircleIntegrable (fun w => g w / (w - z)) 0 R) ∧
      ∀ r : ℝ, |r| ≠ R → circleCauchyAtRadius T R r f =ᵐ[μ] fun x =>
        -(2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), g w / (w - circleRadialPoint r x)) := by
  have hT : 0 < T := Fact.out
  have hinj : Function.Injective (circleRadialPoint (T := T) R) := by
    intro x y h
    apply AddCircle.injective_toCircle hT.ne'
    apply Subtype.ext
    rw [circleRadialPoint, circleRadialPoint, fourier_one, fourier_one] at h
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr hR.ne') h
  let g : ℂ → ℂ := fun w => f (Function.invFun (circleRadialPoint R) w)
  have hg (x : AddCircle T) : g (circleRadialPoint R x) = f x := by
    change f (Function.invFun (circleRadialPoint R) (circleRadialPoint R x)) = f x
    rw [Function.leftInverse_invFun hinj x]
  have hgAE : f =ᵐ[μ] fun y => g (circleRadialPoint R y) := ae_of_all μ (fun y => (hg y).symm)
  exact ⟨g, hg, fun z hz => circleIntegrable_circleCauchy_density hR hz f g hgAE,
    fun r hr => coeFn_circleCauchyAtRadius_eq_circleIntegral hR hr f g hgAE⟩

/-- Fourier multiplier of the strictly off-circle clockwise Cauchy operator. -/
private def circleCauchyWeight (R r : ℝ) (n : ℤ) : ℂ :=
  if r < R then (if 0 ≤ n then -(((r / R : ℝ) : ℂ) ^ n) else 0)
  else (if n < 0 then ((r / R : ℝ) : ℂ) ^ n else 0)

private theorem circleCauchyAtRadius_apply_fourierLp {R r : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hne : r ≠ R) (n : ℤ) :
    circleCauchyAtRadius T R r (fourierLp 2 n) = circleCauchyWeight R r n • fourierLp 2 n := by
  have hRn : (R : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (ofReal_ne_zero.mpr hR.ne')
  have hn' : ∀ y : AddCircle T, (circleRadialPoint R y / (R : ℂ)) ^ n = fourier n y := by
    intro y
    rw [div_zpow, circleRadialPoint_pow, mul_div_cancel_left₀ _ hRn]
  have hFourier := coeFn_fourierLp (T := T) 2 n
  have hAE : @fourierLp T _ 2 _ n =ᵐ[μ] fun y => (circleRadialPoint R y / (R : ℂ)) ^ n :=
    hFourier.trans (ae_of_all μ (fun y => (hn' y).symm))
  apply Lp.ext
  filter_upwards [coeFn_circleCauchyAtRadius_eq_circleIntegral (r := r) hR
    (by simpa only [abs_of_pos hr] using hne) (fourierLp 2 n)
      (fun w => (w / (R : ℂ)) ^ n) hAE,
    Lp.coeFn_smul (circleCauchyWeight R r n) (fourierLp (T := T) 2 n), hFourier]
    with x hx hx' hx''
  rw [hx, hx', Pi.smul_apply, hx'', smul_eq_mul, ← clockwiseNormalizedLaurentCauchy,
    clockwiseNormalizedLaurentCauchy_eq, circleCauchyWeight]
  have hnorm : ‖circleRadialPoint r x‖ = r := (norm_circleRadialPoint r x).trans (abs_of_pos hr)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hzx : ‖circleRadialPoint r x‖ < R := by rwa [hnorm]
    rw [clockwiseLaurentCauchy_inside hzx n, ite_eq_left hlt]
    split_ifs
    · rw [circleRadialPoint_pow, ofReal_div, div_zpow]
      ring
    · simp
  · have hzx : R < ‖circleRadialPoint r x‖ := by rwa [hnorm]
    rw [clockwiseLaurentCauchy_outside hR hzx n, ite_eq_right hgt.not_gt]
    split_ifs
    · rw [circleRadialPoint_pow, ofReal_div, div_zpow]
      ring
    · simp

private def circleFourierCoefficientCLM (n : ℤ) : CircleL2 T →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).comp
    (fourierBasis (T := T)).repr.toLinearIsometry.toContinuousLinearMap

private theorem circleFourierCoefficientCLM_apply (f : CircleL2 T) (n : ℤ) :
    circleFourierCoefficientCLM n f = (fourierBasis (T := T)).repr f n := rfl

private theorem repr_circleCauchyAtRadius {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hne : r ≠ R) (f : CircleL2 T) (n : ℤ) :
    (fourierBasis (T := T)).repr (circleCauchyAtRadius T R r f) n =
      circleCauchyWeight R r n * (fourierBasis (T := T)).repr f n := by
  have heq : (circleFourierCoefficientCLM (T := T) n).comp (circleCauchyAtRadius T R r) =
      circleCauchyWeight R r n • circleFourierCoefficientCLM n := by
    apply ContinuousLinearMap.ext_on dense_circleModes
    rintro _ ⟨k, rfl⟩
    rw [ContinuousLinearMap.comp_apply, circleCauchyAtRadius_apply_fourierLp hR hr hne,
      map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hk : k = n
    · subst k
      rfl
    · have hzero : circleFourierCoefficientCLM n (fourierLp (T := T) 2 k) = 0 := by
        rw [circleFourierCoefficientCLM_apply, ← coe_fourierBasis, HilbertBasis.repr_self,
          lp.single_apply_ne _ _ _ (Ne.symm hk)]
      simp [hzero]
  change (circleFourierCoefficientCLM n).comp (circleCauchyAtRadius T R r) f =
    (circleCauchyWeight R r n • circleFourierCoefficientCLM n) f
  rw [heq]

private theorem norm_circleCauchyWeight_le {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (n : ℤ) :
    ‖circleCauchyWeight R r n‖ ≤ 1 := by
  have hratio : 0 < r / R := div_pos hr hR
  rw [circleCauchyWeight]
  split_ifs with hlt hn hn
  · rw [norm_neg, norm_zpow, norm_real, Real.norm_eq_abs, abs_of_pos hratio]
    exact zpow_le_one₀ hratio (div_le_one hR |>.mpr hlt.le) hn
  · simp
  · rw [norm_zpow, norm_real, Real.norm_eq_abs, abs_of_pos hratio]
    exact zpow_le_one_of_nonpos₀ ((one_le_div hR).mpr (le_of_not_gt hlt)) hn.le
  · simp

/-- The radial Cauchy transforms are contractions on `L²`, uniformly as the
positive radius `r` approaches `R` from either side. -/
theorem norm_circleCauchyAtRadius_le {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ‖circleCauchyAtRadius T R r‖ ≤ 1 := by
  by_cases hne : r = R
  · subst r
    simp [circleCauchyAtRadius, abs_of_pos hR]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have hnorm : ‖(fourierBasis (T := T)).repr (circleCauchyAtRadius T R r f)‖ ≤
      ‖(fourierBasis (T := T)).repr f‖ := by
    apply lp.norm_mono (by norm_num)
    intro n
    rw [repr_circleCauchyAtRadius hR hr hne, norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (norm_circleCauchyWeight_le hR hr n) (norm_nonneg ((fourierBasis (T := T)).repr f n))
  simpa only [LinearIsometryEquiv.norm_map, one_mul] using hnorm

private theorem tendsto_circleL2_of_modes {X : Type*} {l : Filter X}
    (A : X → CircleL2 T →L[ℂ] CircleL2 T) (B : CircleL2 T →L[ℂ] CircleL2 T)
    (hA : ∀ᶠ x in l, ‖A x‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hModes : ∀ n : ℤ, Tendsto (fun x => A x (fourierLp 2 n)) l (𝓝 (B (fourierLp 2 n))))
    (f : CircleL2 T) :
    Tendsto (fun x => A x f) l (𝓝 (B f)) := by
  have hSpan : ∀ g ∈ Submodule.span ℂ (Set.range (fourierLp (T := T) 2)),
      Tendsto (fun x => A x g) l (𝓝 (B g)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, rfl⟩ := hg
      exact hModes n
    | zero => simpa using (tendsto_const_nhds : Tendsto (fun _ : X => (0 : CircleL2 T)) l (𝓝 0))
    | add g h hg hh ig ih => simpa only [map_add] using ig.add ih
    | smul c g hg ig => simpa only [map_smul] using ig.const_smul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgDist, hgSpan⟩ := Metric.dense_iff.mp dense_circleModes f (ε / 3) (by positivity)
  have hgf : dist g f < ε / 3 := hgDist
  filter_upwards [hA, Metric.tendsto_nhds.mp (hSpan g hgSpan) (ε / 3) (by positivity)]
    with x hx hDist
  have hdA : dist (A x f) (A x g) ≤ dist f g := by
    calc
      _ ≤ ‖A x‖ * dist f g := (A x).dist_le_opNorm f g
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx dist_nonneg
  have hdB : dist (B g) (B f) ≤ dist g f := by
    calc
      _ ≤ ‖B‖ * dist g f := B.dist_le_opNorm g f
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB dist_nonneg
  calc
    dist (A x f) (B f) ≤ dist (A x f) (A x g) + dist (A x g) (B g) + dist (B g) (B f) :=
      dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm f g] at hdA; linarith

private theorem tendsto_circle_radial_power {R : ℝ} (hR : 0 < R) (n : ℤ) :
    Tendsto (fun r : ℝ => ((r / R : ℝ) : ℂ) ^ n) (𝓝 R) (𝓝 1) := by
  have hcont : ContinuousAt (fun r : ℝ => ((r / R : ℝ) : ℂ)) R :=
    continuous_ofReal.continuousAt.comp' (continuous_id.div_const R).continuousAt
  have hne : ((R / R : ℝ) : ℂ) ≠ 0 := by simp [hR.ne']
  simpa [hR.ne'] using (hcont.zpow₀ n (Or.inl hne)).tendsto

private theorem tendsto_circleCauchyAtRadius_mode_plus {R : ℝ} (hR : 0 < R) (n : ℤ) :
    Tendsto (fun r => circleCauchyAtRadius T R r (fourierLp 2 n)) (𝓝[>] R)
      (𝓝 (circleCauchyPlus T (fourierLp 2 n))) := by
  rw [circleCauchyPlus_apply_fourierLp]
  have heq : (fun r => circleCauchyAtRadius T R r (fourierLp 2 n)) =ᶠ[𝓝[>] R]
      fun r => if n < 0 then (((r / R : ℝ) : ℂ) ^ n) • fourierLp 2 n else 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi R)] with r hr
    change R < r at hr
    rw [circleCauchyAtRadius_apply_fourierLp hR (hR.trans hr) hr.ne', circleCauchyWeight,
      ite_eq_right hr.not_gt]
    split_ifs <;> simp
  apply Tendsto.congr' heq.symm
  split_ifs with hn
  · simpa only [one_smul] using
      ((tendsto_circle_radial_power hR n).mono_left nhdsWithin_le_nhds).smul_const
        (fourierLp (T := T) 2 n)
  · exact tendsto_const_nhds

private theorem tendsto_circleCauchyAtRadius_mode_minus {R : ℝ} (hR : 0 < R) (n : ℤ) :
    Tendsto (fun r => circleCauchyAtRadius T R r (fourierLp 2 n)) (𝓝[<] R)
      (𝓝 (circleCauchyMinus T (fourierLp 2 n))) := by
  rw [circleCauchyMinus_apply_fourierLp]
  have heq : (fun r => circleCauchyAtRadius T R r (fourierLp 2 n)) =ᶠ[𝓝[<] R]
      fun r => if 0 ≤ n then (-(((r / R : ℝ) : ℂ) ^ n)) • fourierLp 2 n else 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Iio R), mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR)]
      with r hr hr₀
    change r < R at hr
    rw [circleCauchyAtRadius_apply_fourierLp hR hr₀ hr.ne, circleCauchyWeight, ite_eq_left hr]
    split_ifs <;> simp
  apply Tendsto.congr' heq.symm
  split_ifs with hn
  · simpa only [neg_smul, one_smul] using
      ((tendsto_circle_radial_power hR n).mono_left nhdsWithin_le_nhds).neg.smul_const
        (fourierLp (T := T) 2 n)
  · exact tendsto_const_nhds

/-- For every `L²` density, the clockwise Cauchy integral has a strong exterior
radial limit equal to its `C₊` boundary value. -/
theorem tendsto_circleCauchyAtRadius_plus {R : ℝ} (hR : 0 < R) (f : CircleL2 T) :
    Tendsto (fun r => circleCauchyAtRadius T R r f) (𝓝[>] R) (𝓝 (circleCauchyPlus T f)) := by
  apply tendsto_circleL2_of_modes _ _ _ (norm_circleCauchyPlus_le T)
    (tendsto_circleCauchyAtRadius_mode_plus hR)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR)] with r hr
  exact norm_circleCauchyAtRadius_le hR hr

/-- For every `L²` density, the clockwise Cauchy integral has a strong interior
radial limit equal to its `C₋` boundary value. -/
theorem tendsto_circleCauchyAtRadius_minus {R : ℝ} (hR : 0 < R) (f : CircleL2 T) :
    Tendsto (fun r => circleCauchyAtRadius T R r f) (𝓝[<] R) (𝓝 (circleCauchyMinus T f)) := by
  apply tendsto_circleL2_of_modes _ _ _ (norm_circleCauchyMinus_le T)
    (tendsto_circleCauchyAtRadius_mode_minus hR)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR)] with r hr
  exact norm_circleCauchyAtRadius_le hR hr

end CircleKernel

section MatrixCircle

open Filter Set

/-- Matrix-valued circle data, with the maximum of the entrywise `L²` norms. -/
abbrev MatrixCircleL2 (ι : Type*) (T : ℝ) [Fact (0 < T)] := ι → ι → CircleL2 T

/-- Essentially bounded matrix-valued jump data, with the maximum of the entrywise
essential supremum norms. -/
abbrev MatrixCircleLInf (ι : Type*) (T : ℝ) [hT : Fact (0 < T)] :=
  ι → ι → Lp ℂ ∞ (@AddCircle.haarAddCircle T hT)

variable {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private def matrixCircleMap (A : CircleL2 T →L[ℂ] CircleL2 T) :
    MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T :=
  ContinuousLinearMap.piMap fun _i => ContinuousLinearMap.piMap fun _j => A

omit [Fintype ι] in
@[simp] private theorem matrixCircleMap_apply (A : CircleL2 T →L[ℂ] CircleL2 T)
    (f : MatrixCircleL2 ι T) (i j : ι) :
    matrixCircleMap A f i j = A (f i j) := rfl

private theorem norm_matrixCircleMap_le (A : CircleL2 T →L[ℂ] CircleL2 T) :
    ‖(matrixCircleMap A : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [matrixCircleMap_apply]
  exact A.le_opNorm_of_le ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i))

/-- Entrywise exterior Cauchy boundary operator on a clockwise circle. -/
def matrixCircleCauchyPlus (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)] :
    MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T := matrixCircleMap (circleCauchyPlus T)

/-- Entrywise interior Cauchy boundary operator on a clockwise circle. -/
def matrixCircleCauchyMinus (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)] :
    MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T := matrixCircleMap (circleCauchyMinus T)

theorem matrixCircleCauchyPlus_apply (f : MatrixCircleL2 ι T) (i j : ι) :
    matrixCircleCauchyPlus ι T f i j = circleCauchyPlus T (f i j) := by
  exact matrixCircleMap_apply _ _ _ _

theorem matrixCircleCauchyMinus_apply (f : MatrixCircleL2 ι T) (i j : ι) :
    matrixCircleCauchyMinus ι T f i j = circleCauchyMinus T (f i j) := by
  exact matrixCircleMap_apply _ _ _ _

theorem norm_matrixCircleCauchyPlus_le : ‖matrixCircleCauchyPlus ι T‖ ≤ 1 :=
  (norm_matrixCircleMap_le (ι := ι) (circleCauchyPlus T)).trans (norm_circleCauchyPlus_le T)

theorem norm_matrixCircleCauchyMinus_le : ‖matrixCircleCauchyMinus ι T‖ ≤ 1 :=
  (norm_matrixCircleMap_le (ι := ι) (circleCauchyMinus T)).trans (norm_circleCauchyMinus_le T)

theorem matrixCircleCauchyPlus_sub_matrixCircleCauchyMinus :
    matrixCircleCauchyPlus ι T - matrixCircleCauchyMinus ι T =
      ContinuousLinearMap.id ℂ (MatrixCircleL2 ι T) := by
  apply ContinuousLinearMap.ext
  intro f
  funext i j
  simpa only [sub_apply, Pi.sub_apply, matrixCircleCauchyPlus_apply, matrixCircleCauchyMinus_apply,
    ContinuousLinearMap.id_apply] using
    congrArg (fun A : CircleL2 T →L[ℂ] CircleL2 T => A (f i j))
      (circleCauchyPlus_sub_circleCauchyMinus T)

/-- Entrywise normalized clockwise contour integral at radius `r`. -/
def matrixCircleCauchyAtRadius (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)] (R r : ℝ) :
    MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T :=
  matrixCircleMap (circleCauchyAtRadius T R r)

theorem matrixCircleCauchyAtRadius_apply (R r : ℝ) (f : MatrixCircleL2 ι T) (i j : ι) :
    matrixCircleCauchyAtRadius ι T R r f i j = circleCauchyAtRadius T R r (f i j) := by
  exact matrixCircleMap_apply _ _ _ _

theorem tendsto_matrixCircleCauchyAtRadius_plus {R : ℝ} (hR : 0 < R) (f : MatrixCircleL2 ι T) :
    Tendsto (fun r => matrixCircleCauchyAtRadius ι T R r f) (𝓝[>] R)
      (𝓝 (matrixCircleCauchyPlus ι T f)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  exact tendsto_circleCauchyAtRadius_plus hR (f i j)

theorem tendsto_matrixCircleCauchyAtRadius_minus {R : ℝ} (hR : 0 < R) (f : MatrixCircleL2 ι T) :
    Tendsto (fun r => matrixCircleCauchyAtRadius ι T R r f) (𝓝[<] R)
      (𝓝 (matrixCircleCauchyMinus ι T f)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  exact tendsto_circleCauchyAtRadius_minus hR (f i j)

private def matrixCircleRightJumpLinear (Δ : MatrixCircleLInf ι T) :
    MatrixCircleL2 ι T →ₗ[ℂ] MatrixCircleL2 ι T where
  toFun f i j := ∑ k : ι, Δ k j • f i k
  map_add' f g := by
    funext i j
    change (∑ k : ι, Δ k j • (f i k + g i k)) =
      (∑ k : ι, Δ k j • f i k) + (∑ k : ι, Δ k j • g i k)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact Lp.add_smul (r := 2) (Δ k j) (f i k) (g i k)
  map_smul' c f := by
    funext i j
    change (∑ k : ι, Δ k j • (c • f i k)) = c • (∑ k : ι, Δ k j • f i k)
    simp only [Finset.smul_sum, Lp.smul_comm c]

private theorem norm_matrixCircleRightJumpLinear_le (Δ : MatrixCircleLInf ι T)
    (f : MatrixCircleL2 ι T) :
    ‖matrixCircleRightJumpLinear Δ f‖ ≤ (Fintype.card ι : ℝ) * ‖Δ‖ * ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change ‖∑ k : ι, Δ k j • f i k‖ ≤ _
  calc
    ‖∑ k : ι, Δ k j • f i k‖ ≤ ∑ k : ι, ‖(Δ k j • f i k : CircleL2 T)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, ‖Δ‖ * ‖f‖ := by
      apply Finset.sum_le_sum
      intro k _
      refine (Lp.norm_smul_le (Δ k j) (f i k)).trans ?_
      exact mul_le_mul ((norm_le_pi_norm (Δ k) j).trans (norm_le_pi_norm Δ k))
        ((norm_le_pi_norm (f i) k).trans (norm_le_pi_norm f i)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

/-- Right multiplication by the matrix jump, using the pointwise Hölder product of
each `L∞` jump entry and `L²` density entry. -/
def matrixCircleRightJump (Δ : MatrixCircleLInf ι T) :
    MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T :=
  (matrixCircleRightJumpLinear Δ).mkContinuous ((Fintype.card ι : ℝ) * ‖Δ‖)
    (norm_matrixCircleRightJumpLinear_le Δ)

theorem norm_matrixCircleRightJump_le (Δ : MatrixCircleLInf ι T) :
    ‖matrixCircleRightJump Δ‖ ≤ (Fintype.card ι : ℝ) * ‖Δ‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem coeFn_circleL2_sum {κ : Type*} (s : Finset κ) (F : κ → CircleL2 T) :
    (∑ k ∈ s, F k : CircleL2 T) =ᵐ[@AddCircle.haarAddCircle T _] fun x => ∑ k ∈ s, F k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using (Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := @AddCircle.haarAddCircle T _))
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    filter_upwards [ih, Lp.coeFn_add (F k) (∑ j ∈ s, F j)] with x hx hAdd
    rw [hAdd, Pi.add_apply, hx]

/-- On representatives the bounded jump multiplier is the genuine pointwise matrix
product `f Δ`, with matrix indices ordered as in the small-norm equation. -/
theorem coeFn_matrixCircleRightJump (Δ : MatrixCircleLInf ι T) (f : MatrixCircleL2 ι T)
    (i j : ι) :
    matrixCircleRightJump Δ f i j =ᵐ[@AddCircle.haarAddCircle T _]
      fun x => ∑ k : ι, f i k x * Δ k j x := by
  change (∑ k : ι, Δ k j • f i k : CircleL2 T) =ᵐ[@AddCircle.haarAddCircle T _] _
  have hLp := ae_all_iff.mpr (fun k : ι => Lp.coeFn_lpSMul (r := 2) (Δ k j) (f i k))
  filter_upwards [coeFn_circleL2_sum Finset.univ (fun k => Δ k j • f i k), hLp] with x hx hPoint
  rw [hx]
  apply Finset.sum_congr rfl
  intro k _
  rw [hPoint k]
  change Δ k j x * f i k x = f i k x * Δ k j x
  exact mul_comm _ _

/-- The Section 3 circle operator `f ↦ C₋(f Δ)` on matrix `L²`. -/
def matrixCircleSmallNormOperator (Δ : MatrixCircleLInf ι T) :
    MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T :=
  (matrixCircleCauchyMinus ι T).comp (matrixCircleRightJump Δ)

theorem norm_matrixCircleSmallNormOperator_le (Δ : MatrixCircleLInf ι T) :
    ‖matrixCircleSmallNormOperator Δ‖ ≤ (Fintype.card ι : ℝ) * ‖Δ‖ := by
  calc
    _ ≤ ‖matrixCircleCauchyMinus ι T‖ * ‖matrixCircleRightJump Δ‖ :=
      (matrixCircleCauchyMinus ι T).opNorm_comp_le (matrixCircleRightJump Δ)
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul (norm_matrixCircleCauchyMinus_le (ι := ι) (T := T))
        (norm_matrixCircleRightJump_le Δ) (norm_nonneg _) zero_le_one

/-- The constant identity matrix on the probability-normalized circle. -/
def matrixCircleIdentity (ι : Type*) [DecidableEq ι] (T : ℝ) [Fact (0 < T)] :
    MatrixCircleL2 ι T :=
  fun i j => if i = j then
    ContinuousMap.toLp 2 (@AddCircle.haarAddCircle T _) ℂ (ContinuousMap.const _ (1 : ℂ))
  else 0

omit [Fintype ι] in
theorem coeFn_matrixCircleIdentity [DecidableEq ι] (i j : ι) :
    matrixCircleIdentity ι T i j =ᵐ[@AddCircle.haarAddCircle T _]
      fun _ => if i = j then 1 else 0 := by
  rw [matrixCircleIdentity]
  split_ifs
  · exact ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (@AddCircle.haarAddCircle T _)
      (ContinuousMap.const _ (1 : ℂ))
  · simpa [Pi.zero_def] using (Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := @AddCircle.haarAddCircle T _))

/-- The clockwise-circle error equation has a unique matrix `L²` solution
`u = C₋((I + u) Δ)` when the entrywise essential-supremum bound is small. -/
theorem existsUnique_matrixCircleSmallNormSolution [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (hΔ : (Fintype.card ι : ℝ) * ‖Δ‖ < 1) :
    ∃! u : MatrixCircleL2 ι T,
      u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)) := by
  have hA := (norm_matrixCircleSmallNormOperator_le Δ).trans_lt hΔ
  simpa only [matrixCircleSmallNormOperator, ContinuousLinearMap.comp_apply, map_add] using
    existsUnique_smallNormSolution (matrixCircleSmallNormOperator Δ) hA
      (matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T)))

/-- The strong radial boundary values generated by the circle solution have the
jump `R₊ - R₋ = R₋ Δ`. -/
theorem matrixCircleSmallNorm_boundaryJump [DecidableEq ι] (Δ : MatrixCircleLInf ι T)
    {u : MatrixCircleL2 ι T}
    (hu : u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u))) :
    let Rminus := matrixCircleIdentity ι T + u
    let Rplus := matrixCircleIdentity ι T + matrixCircleCauchyPlus ι T (matrixCircleRightJump Δ Rminus)
    Rplus - Rminus = matrixCircleRightJump Δ Rminus := by
  let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
  change matrixCircleIdentity ι T + matrixCircleCauchyPlus ι T e -
    (matrixCircleIdentity ι T + u) = e
  rw [add_sub_add_left_eq_sub]
  change u = matrixCircleCauchyMinus ι T e at hu
  calc
    _ = matrixCircleCauchyPlus ι T e - matrixCircleCauchyMinus ι T e := congrArg _ hu
    _ = e := by
      simpa only [sub_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun A : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T => A e)
          (matrixCircleCauchyPlus_sub_matrixCircleCauchyMinus (ι := ι) (T := T))

/-- The Cauchy transform of `(I + u) Δ`, with the identity added back, has the
strong interior and exterior traces of the normalized circle solution. -/
theorem matrixCircleSmallNorm_boundaryLimits [DecidableEq ι] {R : ℝ} (hR : 0 < R)
    (Δ : MatrixCircleLInf ι T) {u : MatrixCircleL2 ι T}
    (hu : u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u))) :
    let Rminus := matrixCircleIdentity ι T + u
    let e := matrixCircleRightJump Δ Rminus
    let Rplus := matrixCircleIdentity ι T + matrixCircleCauchyPlus ι T e
    let radial := fun r => matrixCircleIdentity ι T + matrixCircleCauchyAtRadius ι T R r e
    Tendsto radial (𝓝[<] R) (𝓝 Rminus) ∧ Tendsto radial (𝓝[>] R) (𝓝 Rplus) := by
  let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
  change u = matrixCircleCauchyMinus ι T e at hu
  refine ⟨?_, tendsto_const_nhds.add (tendsto_matrixCircleCauchyAtRadius_plus hR e)⟩
  have h := (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => matrixCircleIdentity ι T) (𝓝[<] R) (𝓝 (matrixCircleIdentity ι T))).add
    (tendsto_matrixCircleCauchyAtRadius_minus hR e)
  rw [← hu] at h
  exact h

end MatrixCircle

end

end PainleveOrthogonalSymplectic
