module

public import PainleveOrthogonalSymplectic.JacobiLocalScaling
public import PainleveOrthogonalSymplectic.JacobiOuterParametrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-! The actual left endpoint weight root of (101), with both phases and full traces.

The literal outer expression (83) has a determinant-one holomorphic extension at zero.
Its endpoint value has lower-right inner entry `i(a+b)`: the final line of donor (128),
copied in v1 (164), drops this `i` from the exact matrix on the preceding line.
`jacobiLocalEndpoint_nilpotent_conjugation` checks that this shear entry does not change
the leading nilpotent conjugation used later in (169).
-/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator ComplexOrder
set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The actual root `W̃`: its left factor has its cut on the positive real axis. -/
def jacobiLocalWeightRoot (a b : ℝ) (z : ℂ) : ℂ :=
  (-z)^((a : ℂ)/2) * (1-z)^((b : ℂ)/2)

theorem jacobiLocalWeightRoot_ne_zero (a b : ℝ) {z : ℂ} (hz : z ≠ 0) (hz₁ : z ≠ 1) :
    jacobiLocalWeightRoot a b z ≠ 0 := by
  apply mul_ne_zero
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_ne_zero.mpr hz))
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr hz₁.symm))

theorem analyticAt_jacobiLocalWeightRoot (a b : ℝ) {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) (hz₁ : 1-z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (jacobiLocalWeightRoot a b) z :=
  (analyticAt_id.neg.cpow analyticAt_const hz).mul
    ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hz₁)

theorem analyticAt_jacobiLocalWeightRoot_nonreal (a b : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    AnalyticAt ℂ (jacobiLocalWeightRoot a b) z := by
  apply analyticAt_jacobiLocalWeightRoot
  · exact Or.inr (by simpa only [Complex.neg_im] using neg_ne_zero.mpr hz)
  · exact Or.inr (by simpa only [Complex.sub_im, Complex.one_im, zero_sub] using neg_ne_zero.mpr hz)

private theorem log_neg_upper {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z - (Real.pi : ℂ)*Complex.I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
  push_cast
  ring

private theorem log_neg_lower {z : ℂ} (hz : z.im < 0) :
    Complex.log (-z) = Complex.log z + (Real.pi : ℂ)*Complex.I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
  push_cast
  ring

private theorem cpow_neg_upper (a : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (-z)^((a : ℂ)/2) = rhPhase (-a/2) * z^((a : ℂ)/2) := by
  have hz₀ : z ≠ 0 := by intro h; subst z; simp at hz
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hz₀),
    Complex.cpow_def_of_ne_zero hz₀, log_neg_upper hz, rhPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem cpow_neg_lower (a : ℝ) {z : ℂ} (hz : z.im < 0) :
    (-z)^((a : ℂ)/2) = rhPhase (a/2) * z^((a : ℂ)/2) := by
  have hz₀ : z ≠ 0 := by intro h; subst z; simp at hz
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hz₀),
    Complex.cpow_def_of_ne_zero hz₀, log_neg_lower hz, rhPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Literal upper phase in (101), with the root of the weight defined by its analytic factors. -/
theorem jacobiLocalWeightRoot_upper (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    jacobiLocalWeightRoot a b z =
      rhPhase (-a/2) * z^((a : ℂ)/2) * (1-z)^((b : ℂ)/2) := by
  rw [jacobiLocalWeightRoot, cpow_neg_upper a hz]

/-- Literal lower phase in (101). -/
theorem jacobiLocalWeightRoot_lower (a b : ℝ) {z : ℂ} (hz : z.im < 0) :
    jacobiLocalWeightRoot a b z =
      rhPhase (a/2) * z^((a : ℂ)/2) * (1-z)^((b : ℂ)/2) := by
  rw [jacobiLocalWeightRoot, cpow_neg_lower a hz]

/-- The positive-cut root before including the constant half-plane phase. -/
def jacobiLocalPositiveWeightRoot (a b : ℝ) (z : ℂ) : ℂ :=
  z^((a : ℂ)/2) * (1-z)^((b : ℂ)/2)

theorem analyticAt_jacobiLocalPositiveWeightRoot (a b : ℝ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hz₁ : 1-z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (jacobiLocalPositiveWeightRoot a b) z :=
  (analyticAt_id.cpow analyticAt_const hz).mul
    ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hz₁)

theorem jacobiLocalPositiveWeightRoot_real (a b : ℝ) {w : ℝ} (hw : w ∈ Ioo 0 1) :
    jacobiLocalPositiveWeightRoot a b (w : ℂ) =
      ((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ) := by
  unfold jacobiLocalPositiveWeightRoot
  have h₁ : ((1-w : ℝ) : ℂ) = 1-(w : ℂ) := by push_cast; rfl
  rw [← h₁]
  have h₂ : ((a/2 : ℝ) : ℂ) = (a : ℂ)/2 := by push_cast; rfl
  have h₃ : ((b/2 : ℝ) : ℂ) = (b : ℂ)/2 := by push_cast; rfl
  rw [← h₂, ← h₃, ← Complex.ofReal_cpow hw.1.le,
    ← Complex.ofReal_cpow (sub_nonneg.mpr hw.2.le), ← Complex.ofReal_mul]

/-- Both full one-sided traces, with the signs dictated by the positive-axis cut of `(-z)^(a/2)`. -/
theorem jacobiLocalWeightRoot_boundary (a b : ℝ) {w : ℝ} (hw : w ∈ Ioo 0 1) :
    Tendsto (jacobiLocalWeightRoot a b) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ))
      (𝓝 (rhPhase (-a/2)*((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ))) ∧
    Tendsto (jacobiLocalWeightRoot a b) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ))
      (𝓝 (rhPhase (a/2)*((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ))) := by
  have hslit : (w : ℂ) ∈ Complex.slitPlane := Or.inl hw.1
  have hslit₁ : 1-(w : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using sub_pos.mpr hw.2)
  have hc := (analyticAt_jacobiLocalPositiveWeightRoot a b hslit hslit₁).continuousAt.tendsto
  rw [jacobiLocalPositiveWeightRoot_real a b hw] at hc
  constructor
  · apply ((hc.mono_left nhdsWithin_le_nhds).const_mul (rhPhase (-a/2))).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [jacobiLocalPositiveWeightRoot, mul_assoc] using
      (jacobiLocalWeightRoot_upper a b hz).symm
  · apply ((hc.mono_left nhdsWithin_le_nhds).const_mul (rhPhase (a/2))).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [jacobiLocalPositiveWeightRoot, mul_assoc] using
      (jacobiLocalWeightRoot_lower a b hz).symm

theorem jacobiLocalWeightRoot_boundary_ratio (a b w : ℝ) :
    rhPhase (-a/2)*((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ) =
      rhPhase (-a)*(rhPhase (a/2)*((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ)) := by
  have hp : rhPhase (-a)*rhPhase (a/2) = rhPhase (-a/2) := by
    unfold rhPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, hp]

theorem jacobiLocalWeightRoot_boundary_product (a b : ℝ) {w : ℝ} (hw : w ∈ Ioo 0 1) :
    (rhPhase (-a/2)*((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ)) *
      (rhPhase (a/2)*((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ)) =
        ((w^a*(1-w)^b : ℝ) : ℂ) := by
  have hp : rhPhase (-a/2)*rhPhase (a/2) = 1 := by
    unfold rhPhase
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1
    push_cast
    ring
  have hs : (w^(a/2)*(1-w)^(b/2))^2 = w^a*(1-w)^b := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hw.1.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hw.2.le)]
    congr 2 <;> ring
  calc
    _ = (rhPhase (-a/2)*rhPhase (a/2))*
        (((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ))^2 := by ring
    _ = _ := by rw [hp, one_mul, ← Complex.ofReal_pow, hs]

theorem jacobiLocalWeightRoot_negative (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    jacobiLocalWeightRoot a b (-(r : ℂ)) =
      ((r^(a/2)*(1+r)^(b/2) : ℝ) : ℂ) := by
  unfold jacobiLocalWeightRoot
  rw [neg_neg, sub_neg_eq_add]
  have ha : ((a/2 : ℝ) : ℂ) = (a : ℂ)/2 := by push_cast; rfl
  have hb : ((b/2 : ℝ) : ℂ) = (b : ℂ)/2 := by push_cast; rfl
  have hbase : ((1+r : ℝ) : ℂ) = 1+(r : ℂ) := by push_cast; rfl
  rw [← ha, ← hb, ← hbase, ← Complex.ofReal_cpow hr.le,
    ← Complex.ofReal_cpow (by positivity : 0 ≤ 1+r), ← Complex.ofReal_mul]

theorem jacobiOuterRoot_negative {r : ℝ} (hr : 0 < r) :
    jacobiOuterRoot (-(r : ℂ)) = ((Real.sqrt (1+r)/Real.sqrt r : ℝ) : ℂ) := by
  have hratio : jacobiOuterRatio (-(r : ℂ)) = (((1+r)/r : ℝ) : ℂ) := by
    unfold jacobiOuterRatio
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    ring
  rw [jacobiOuterRoot, hratio,
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (div_nonneg (by positivity) hr.le), ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by positivity : 0 ≤ 1+r)]

/-- The actual Szegő/weight product, with no boundary-value premise. -/
theorem jacobiInverseSzego_mul_localWeight_negative (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    jacobiInverseSzego a b (-(r : ℂ))*jacobiLocalWeightRoot a b (-(r : ℂ)) =
      (((Real.sqrt r+Real.sqrt (1+r))^(a+b) : ℝ) : ℂ) := by
  let u := Real.sqrt r
  let v := Real.sqrt (1+r)
  have hu : 0 < u := Real.sqrt_pos.mpr hr
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < v/u := div_pos hv hu
  have hL₁ : Real.log (1+v/u)+Real.log u = Real.log (u+v) := by
    rw [← Real.log_mul (by positivity : (1+v/u) ≠ 0) hu.ne']
    congr 1
    field_simp
  have hL₂ : Real.log (1+(v/u)⁻¹)+Real.log v = Real.log (u+v) := by
    rw [← Real.log_mul (by positivity : (1+(v/u)⁻¹) ≠ 0) hv.ne']
    congr 1
    field_simp
    ring
  rw [jacobiInverseSzego, jacobiOuterRoot_negative hr, jacobiLocalWeightRoot_negative a b hr]
  change Complex.exp ((a : ℂ)*Complex.log (1+((v/u : ℝ) : ℂ))+
      (b : ℂ)*Complex.log (1+((v/u : ℝ) : ℂ)⁻¹)) *
      ((r^(a/2)*(1+r)^(b/2) : ℝ) : ℂ) = (((u+v)^(a+b) : ℝ) : ℂ)
  have hc₁ : Complex.log (1+((v/u : ℝ) : ℂ)) = (Real.log (1+v/u) : ℂ) := by
    rw [show 1+((v/u : ℝ) : ℂ) = ((1+v/u : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity : 0 ≤ 1+v/u)]
  have hc₂ : Complex.log (1+((v/u : ℝ) : ℂ)⁻¹) = (Real.log (1+(v/u)⁻¹) : ℂ) := by
    rw [show 1+((v/u : ℝ) : ℂ)⁻¹ = ((1+(v/u)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity : 0 ≤ 1+(v/u)⁻¹)]
  rw [hc₁, hc₂]
  rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos (by positivity : 0 < 1+r),
    Real.rpow_def_of_pos (add_pos hu hv)]
  push_cast
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have huL : Real.log r = 2*Real.log u := by dsimp [u]; rw [Real.log_sqrt hr.le]; ring
  have hvL : Real.log (1+r) = 2*Real.log v := by
    dsimp [v]
    rw [Real.log_sqrt (by positivity : 0 ≤ 1+r)]
    ring
  rw [huL, hvL]
  have hL₁C := congrArg Complex.ofReal hL₁
  have hL₂C := congrArg Complex.ofReal hL₂
  push_cast at hL₁C hL₂C ⊢
  linear_combination (a : ℂ)*hL₁C+(b : ℂ)*hL₂C

theorem jacobiPhi_ratio_negative {r : ℝ} (hr : 0 < r) :
    jacobiPhi (-(r : ℂ))/jacobiPhi 0 =
      (((Real.sqrt r+Real.sqrt (1+r))^2 : ℝ) : ℂ) := by
  have hrC : (0 : ℂ) ≤ (r : ℂ) := by exact_mod_cast hr.le
  have hr₁C : (0 : ℂ) ≤ ((1+r : ℝ) : ℂ) := by exact_mod_cast (by positivity : 0 ≤ 1+r)
  have hs₀ : Complex.sqrt (-(r : ℂ)) = Complex.I*(Real.sqrt r : ℂ) := by
    rw [Complex.sqrt_neg_of_nonneg hrC, Complex.sqrt_of_nonneg hrC]
    rfl
  have hs₁ : Complex.sqrt (-(r : ℂ)-1) = Complex.I*(Real.sqrt (1+r) : ℂ) := by
    rw [show -(r : ℂ)-1 = -((1+r : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_neg_of_nonneg hr₁C, Complex.sqrt_of_nonneg hr₁C]
    rfl
  rw [jacobiPhi_zero, jacobiPhi, hs₀, hs₁]
  have h₀ := congrArg Complex.ofReal (Real.sq_sqrt hr.le)
  have h₁ := congrArg Complex.ofReal (Real.sq_sqrt (by positivity : 0 ≤ 1+r))
  push_cast at h₀ h₁ ⊢
  norm_num only [div_neg, div_one]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination -h₀-h₁

theorem jacobiLogPhase_negative {r : ℝ} (hr : 0 < r) :
    jacobiLogPhase (-(r : ℂ)) =
      ((4*(Real.log (Real.sqrt r+Real.sqrt (1+r)))^2 : ℝ) : ℂ) := by
  have hs : 0 < Real.sqrt r+Real.sqrt (1+r) := by positivity
  rw [jacobiLogPhase, jacobiPhi_ratio_negative hr,
    ← Complex.ofReal_log (sq_nonneg _), Real.log_pow]
  push_cast
  ring

theorem jacobiConformalFactor_negative :
    ∀ᶠ r : ℝ in 𝓝[>] 0, jacobiConformalFactor (-(r : ℂ)) =
      (((Real.log (Real.sqrt r+Real.sqrt (1+r)))^2/r : ℝ) : ℂ) := by
  have ht : Tendsto (fun r : ℝ => -(r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, neg_zero] using
      ((Complex.continuous_ofReal.tendsto 0).neg).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually jacobiConformalPhase_eq_logPhase, self_mem_nhdsWithin] with r he hr
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have h := jacobiConformalPhase_eq_factor (-(r : ℂ))
  rw [he, jacobiLogPhase_negative hr] at h
  push_cast at h ⊢
  apply (mul_left_cancel₀ (show 4*(r : ℂ) ≠ 0 by exact mul_ne_zero (by norm_num) hr₀))
  field_simp
  linear_combination -(1/4 : ℂ)*h

private theorem jacobi_log_sum_sqrt_pos {r : ℝ} (hr : 0 < r) :
    0 < Real.log (Real.sqrt r+Real.sqrt (1+r)) := by
  apply Real.log_pos
  have h₁ : 1 < Real.sqrt (1+r) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  linarith [Real.sqrt_pos.mpr hr]

theorem jacobiOuterQuarter_negative {r : ℝ} (hr : 0 < r) :
    jacobiOuterQuarter (-(r : ℂ)) =
      ((1+(r : ℂ))^(1/4 : ℂ)) / ((r : ℂ)^(1/4 : ℂ)) := by
  have hratio : jacobiOuterRatio (-(r : ℂ)) = (((1+r)/r : ℝ) : ℂ) := by
    unfold jacobiOuterRatio
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    ring
  rw [jacobiOuterQuarter, hratio,
    show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (div_nonneg (by positivity) hr.le),
    Real.div_rpow (by positivity : 0 ≤ 1+r) hr.le]
  push_cast
  simp only [Complex.ofReal_cpow hr.le, Complex.ofReal_cpow (by positivity : 0 ≤ 1+r)]
  norm_num

theorem jacobiLocalQuarter_half_relation :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ((r : ℂ)^(1/4 : ℂ))^2 *
        (jacobiConformalFactor (-(r : ℂ))^(1/4 : ℂ))^2 =
          (Real.log (Real.sqrt r+Real.sqrt (1+r)) : ℂ) := by
  filter_upwards [jacobiConformalFactor_negative, self_mem_nhdsWithin] with r hF hr
  have hl := jacobi_log_sum_sqrt_pos hr
  have hf : 0 ≤ (Real.log (Real.sqrt r+Real.sqrt (1+r)))^2/r :=
    div_nonneg (sq_nonneg _) hr.le
  rw [hF, ← Complex.cpow_mul_nat, ← Complex.cpow_mul_nat]
  norm_num only [Nat.cast_ofNat, show (1/4 : ℂ)*2 = 1/2 by norm_num]
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow hr.le, ← Complex.ofReal_cpow hf,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hl.le]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne']

/-- The coherent fourth root in (83), expressed using the positive-axis cut and an analytic unit. -/
def jacobiLocalQuarter (N : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt (2*(N : ℝ)) : ℂ) * (-z)^(1/4 : ℂ) * jacobiConformalFactor z^(1/4 : ℂ)

theorem jacobiLocalQuarter_fourth (N : ℕ) (z : ℂ) :
    jacobiLocalQuarter N z^4 = jacobiLocalCoordinate N z := by
  have hp (u : ℂ) : (u^(1/4 : ℂ))^4 = u := by
    simpa only [one_div, Nat.cast_ofNat] using Complex.cpow_nat_inv_pow u (by norm_num : (4 : ℕ) ≠ 0)
  have hr : (Real.sqrt (2*(N : ℝ)) : ℂ)^2 = 2*(N : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  unfold jacobiLocalQuarter jacobiLocalCoordinate
  rw [mul_pow, mul_pow, hp, hp, jacobiConformalPhase_eq_factor]
  rw [show (Real.sqrt (2*(N : ℝ)) : ℂ)^4 =
    ((Real.sqrt (2*(N : ℝ)) : ℂ)^2)^2 by ring, hr]
  ring

/-- The actual (101) root is a checked nonzero input to the matrix identity (105). -/
theorem jacobiLocalWeightRoot_cancellation_105 (N : ℕ) (a b : ℝ) {z : ℂ}
    (hz : z ≠ 0) (hz₁ : z ≠ 1) :
    rhDiagonal (Complex.exp (jacobiLocalLogRoot N z))
        (Complex.exp (jacobiLocalLogRoot N z))⁻¹ *
      rhDiagonal (-Complex.I) Complex.I *
      rhDiagonal (jacobiLocalWeightRoot a b z)⁻¹ (jacobiLocalWeightRoot a b z) *
      rhDiagonal (jacobiPhi z ^ N)⁻¹ (jacobiPhi z ^ N) =
      (jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z))⁻¹ :=
  jacobiLocalLogRoot_cancellation_105_inv N z _ (jacobiLocalWeightRoot_ne_zero a b hz hz₁)

/-- The entire function `sinh (sqrt w)/sqrt w`, without a square-root choice. -/
def jacobiSinhRoot (w : ℂ) : ℂ := 2*deriv jacobiCoshRoot w

theorem analyticAt_jacobiSinhRoot (w : ℂ) : AnalyticAt ℂ jacobiSinhRoot w :=
  analyticAt_const.mul (analyticAt_jacobiCoshRoot w).deriv

@[simp] theorem jacobiSinhRoot_zero : jacobiSinhRoot 0 = 1 := by
  norm_num [jacobiSinhRoot, deriv_jacobiCoshRoot_zero]

theorem jacobiSinhRoot_sq_mul (s : ℂ) : jacobiSinhRoot (s^2)*s = Complex.sinh s := by
  have hc := ((differentiable_jacobiCoshRoot (s^2)).hasDerivAt).comp s
    ((hasDerivAt_id s).pow 2)
  have heq : (fun u : ℂ => jacobiCoshRoot (u^2)) = Complex.cosh := funext jacobiCoshRoot_sq
  change HasDerivAt (fun u : ℂ => jacobiCoshRoot (u^2)) _ s at hc
  rw [heq] at hc
  have h := hc.unique (Complex.hasDerivAt_cosh s)
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
  unfold jacobiSinhRoot
  convert h using 1
  ring

theorem jacobiCoshRoot_sq_sub_mul_sinhRoot_sq (w : ℂ) :
    jacobiCoshRoot w^2 - w*jacobiSinhRoot w^2 = 1 := by
  let s := Complex.sqrt w
  have hs : s^2 = w := by simp [s, Complex.sqrt]
  have hc := jacobiCoshRoot_sq s
  have hh := jacobiSinhRoot_sq_mul s
  have ht := Complex.cosh_sq_sub_sinh_sq s
  rw [← hc, ← hh, hs] at ht
  simpa only [mul_pow, ← hs, mul_comm] using ht

/-- Constant mixing matrix from the model infinity normalization. -/
def jacobiLocalMixMinus : RHMatrix :=
  (↑((Real.sqrt 2)⁻¹) : ℂ) • !![1, -Complex.I; -Complex.I, 1]

/-- The literal prefactor (83), retaining its explicitly coherent fourth-root branch. -/
def jacobiLocalRawPrefactor (N : ℕ) (a b : ℝ) (z : ℂ) : RHMatrix :=
  jacobiOuterParametrix a b z * jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z) *
    jacobiLocalMixMinus * rhDiagonal (jacobiLocalQuarter N z) (jacobiLocalQuarter N z)⁻¹

set_option maxHeartbeats 800000 in
private theorem jacobiLocal_prefactor_algebra {u d w s t : ℂ}
    (hu : u ≠ 0) (hd : d ≠ 0) (hw : w ≠ 0) (hs : s^2=1) (ht : t ≠ 0) :
    jacobiOuterCore u * rhDiagonal d d⁻¹ * rhDiagonal (s*w*Complex.I) (s*w*Complex.I)⁻¹ *
      jacobiLocalMixMinus * rhDiagonal t t⁻¹ =
    jacobiLocalMixMinus * (s •
      !![Complex.I/2*u⁻¹*(d*w-(d*w)⁻¹)*t, (1/2)*u⁻¹*(d*w+(d*w)⁻¹)*t⁻¹;
        -(1/2)*u*(d*w+(d*w)⁻¹)*t, Complex.I/2*u*(d*w-(d*w)⁻¹)*t⁻¹]) := by
  have hs₀ : s ≠ 0 := by intro h; simp [h] at hs
  have hsInv : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hs)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiOuterCore, jacobiLocalMixMinus, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, mul_inv, hsInv]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

private theorem jacobiLocal_inner_algebra {q h p r : ℂ} (hq : q ≠ 0) (hh : h ≠ 0)
    (hp : p ≠ 0) (hr : r ≠ 0) (γ C S : ℂ) :
    (!![Complex.I/2*(q/h)⁻¹*(2*γ*h^2*p^2*S)*(r*h*p),
        (1/2)*(q/h)⁻¹*(2*C)*(r*h*p)⁻¹;
      -(1/2)*(q/h)*(2*C)*(r*h*p),
        Complex.I/2*(q/h)*(2*γ*h^2*p^2*S)*(r*h*p)⁻¹] : RHMatrix) =
      !![Complex.I*γ*r*h^4*q⁻¹*p^3*S, r⁻¹*q⁻¹*p⁻¹*C;
        -r*q*p*C, Complex.I*γ*r⁻¹*q*p*S] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  all_goals field_simp
  all_goals ring

/-- The branch-free inner matrix of the analytic prefactor in donor (83). -/
def jacobiLocalRegularInner (N : ℕ) (γ : ℝ) (z : ℂ) : RHMatrix :=
  let r : ℂ := Real.sqrt (2*(N : ℝ))
  let p := jacobiConformalFactor z ^ (1/4 : ℂ)
  let q := (1-z) ^ (1/4 : ℂ)
  let w := (γ : ℂ)^2*jacobiConformalPhase z/4
  let c := jacobiCoshRoot w
  let s := jacobiSinhRoot w
  !![Complex.I*(γ : ℂ)*r*(-z)*q⁻¹*p^3*s, r⁻¹*q⁻¹*p⁻¹*c;
    -r*q*p*c, Complex.I*(γ : ℂ)*r⁻¹*q*p*s]

theorem analyticAt_jacobiLocalRegularInner_zero (N : ℕ) (γ : ℝ) :
    AnalyticAt ℂ (jacobiLocalRegularInner N γ) 0 := by
  have hp : AnalyticAt ℂ (fun z => jacobiConformalFactor z^(1/4 : ℂ)) 0 :=
    analyticAt_jacobiConformalFactor.cpow analyticAt_const (by simp)
  have hp₀ : jacobiConformalFactor 0^(1/4 : ℂ) ≠ 0 := by simp
  have hq : AnalyticAt ℂ (fun z : ℂ => (1-z)^(1/4 : ℂ)) 0 :=
    (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (by simp)
  have hq₀ : ((1 : ℂ)-0)^(1/4 : ℂ) ≠ 0 := by simp
  have hw : AnalyticAt ℂ (fun z : ℂ => (γ : ℂ)^2*jacobiConformalPhase z/4) 0 :=
    (analyticAt_const.mul analyticAt_jacobiConformalPhase).div_const
  have hc : AnalyticAt ℂ (fun z : ℂ => jacobiCoshRoot ((γ : ℂ)^2*jacobiConformalPhase z/4)) 0 :=
    (analyticAt_jacobiCoshRoot 0).comp_of_eq hw (by simp)
  have hs : AnalyticAt ℂ (fun z : ℂ => jacobiSinhRoot ((γ : ℂ)^2*jacobiConformalPhase z/4)) 0 :=
    (analyticAt_jacobiSinhRoot 0).comp_of_eq hw (by simp)
  have hentries : ∀ i j : Fin 2, AnalyticAt ℂ (fun z => jacobiLocalRegularInner N γ z i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [jacobiLocalRegularInner, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact ((((((analyticAt_const.mul analyticAt_const).mul analyticAt_const).mul
        analyticAt_id.neg).mul (hq.inv hq₀)).mul (hp.pow 3)).mul hs)
    · exact (((analyticAt_const.mul (hq.inv hq₀)).mul (hp.inv hp₀)).mul hc)
    · exact (((analyticAt_const.mul hq).mul hp).mul hc)
    · exact ((((analyticAt_const.mul analyticAt_const).mul analyticAt_const).mul hq).mul hp).mul hs
  have heq : jacobiLocalRegularInner N γ = fun z =>
      (jacobiLocalRegularInner N γ z 0 0) • (Matrix.single 0 0 1 : RHMatrix) +
      (jacobiLocalRegularInner N γ z 0 1) • (Matrix.single 0 1 1 : RHMatrix) +
      (jacobiLocalRegularInner N γ z 1 0) • (Matrix.single 1 0 1 : RHMatrix) +
      (jacobiLocalRegularInner N γ z 1 1) • (Matrix.single 1 1 1 : RHMatrix) := by
    funext z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  rw [heq]
  exact (((hentries 0 0).smul analyticAt_const |>.add ((hentries 0 1).smul analyticAt_const)).add
    ((hentries 1 0).smul analyticAt_const)).add ((hentries 1 1).smul analyticAt_const)

theorem jacobiLocalRegularInner_zero (N : ℕ) (γ : ℝ) :
    jacobiLocalRegularInner N γ 0 =
      !![0, (Real.sqrt (2*(N : ℝ)) : ℂ)⁻¹;
        -(Real.sqrt (2*(N : ℝ)) : ℂ),
        Complex.I*(γ : ℂ)*(Real.sqrt (2*(N : ℝ)) : ℂ)⁻¹] := by
  simp [jacobiLocalRegularInner]

private theorem det_jacobiRegularInner_algebra {r p q : ℂ} (hr : r ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (γ z c s : ℂ) :
    (!![Complex.I*γ*r*(-z)*q⁻¹*p^3*s, r⁻¹*q⁻¹*p⁻¹*c;
      -r*q*p*c, Complex.I*γ*r⁻¹*q*p*s] : RHMatrix).det = c^2+γ^2*z*p^4*s^2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem det_jacobiLocalRegularInner {N : ℕ} (hN : 0 < N) (γ : ℝ) {z : ℂ}
    (hz₁ : z ≠ 1) (hf : jacobiConformalFactor z ≠ 0) :
    (jacobiLocalRegularInner N γ z).det = 1 := by
  have hr : (Real.sqrt (2*(N : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hp : jacobiConformalFactor z^(1/4 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hf)
  have hq : (1-z)^(1/4 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr hz₁.symm))
  have hp4 : (jacobiConformalFactor z^(1/4 : ℂ))^4 = jacobiConformalFactor z := by
    simpa only [one_div, Nat.cast_ofNat] using
      Complex.cpow_nat_inv_pow (jacobiConformalFactor z) (by norm_num : (4 : ℕ) ≠ 0)
  rw [jacobiLocalRegularInner, det_jacobiRegularInner_algebra hr hp hq, hp4]
  have h := jacobiCoshRoot_sq_sub_mul_sinhRoot_sq ((γ : ℂ)^2*jacobiConformalPhase z/4)
  rw [jacobiConformalPhase_eq_factor] at h ⊢
  linear_combination h

theorem det_jacobiLocalMixMinus : jacobiLocalMixMinus.det = 1 := by
  rw [jacobiLocalMixMinus, Matrix.det_smul, Matrix.det_fin_two]
  norm_num only [Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.head_fin_const, neg_mul_neg, Complex.I_mul_I, one_mul,
    sub_neg_eq_add, one_add_one_eq_two]
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The holomorphic continuation of the left analytic prefactor. -/
def jacobiLocalAnalyticPrefactor (N : ℕ) (a b : ℝ) (z : ℂ) : RHMatrix :=
  rhDiagonal (jacobiInverseSzegoInfinity a b)⁻¹ (jacobiInverseSzegoInfinity a b) *
    jacobiLocalMixMinus * ((-1 : ℂ)^N • jacobiLocalRegularInner N (a+b) z)

theorem analyticAt_jacobiLocalAnalyticPrefactor_zero (N : ℕ) (a b : ℝ) :
    AnalyticAt ℂ (jacobiLocalAnalyticPrefactor N a b) 0 := by
  unfold jacobiLocalAnalyticPrefactor
  have hs := (analyticAt_const (v := ((-1 : ℂ)^N))).smul
    (analyticAt_jacobiLocalRegularInner_zero N (a+b))
  simpa only [Pi.smul_apply] using!
    (analyticAt_const.mul analyticAt_const).mul hs

theorem jacobiLocalAnalyticPrefactor_zero (N : ℕ) (a b : ℝ) :
    jacobiLocalAnalyticPrefactor N a b 0 =
      rhDiagonal (jacobiInverseSzegoInfinity a b)⁻¹ (jacobiInverseSzegoInfinity a b) *
        jacobiLocalMixMinus * ((-1 : ℂ)^N •
          !![0, (Real.sqrt (2*(N : ℝ)) : ℂ)⁻¹;
            -(Real.sqrt (2*(N : ℝ)) : ℂ),
            Complex.I*((a+b : ℝ) : ℂ)*(Real.sqrt (2*(N : ℝ)) : ℂ)⁻¹]) := by
  rw [jacobiLocalAnalyticPrefactor, jacobiLocalRegularInner_zero]

theorem det_jacobiLocalAnalyticPrefactor {N : ℕ} (hN : 0 < N) (a b : ℝ) {z : ℂ}
    (hz₁ : z ≠ 1) (hf : jacobiConformalFactor z ≠ 0) :
    (jacobiLocalAnalyticPrefactor N a b z).det = 1 := by
  rw [jacobiLocalAnalyticPrefactor, Matrix.det_mul, Matrix.det_mul,
    det_rhDiagonal, inv_mul_cancel₀ (jacobiInverseSzegoInfinity_ne_zero a b),
    det_jacobiLocalMixMinus, one_mul, one_mul, Matrix.det_smul,
    det_jacobiLocalRegularInner hN (a+b) hz₁ hf, mul_one]
  norm_num only [Fintype.card_fin]
  rw [← pow_mul, show N*2=2*N by omega, pow_mul]
  norm_num

theorem eventually_det_jacobiLocalAnalyticPrefactor {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (jacobiLocalAnalyticPrefactor N a b z).det = 1 := by
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), jacobiConformalFactor z ≠ 0 :=
    analyticAt_jacobiConformalFactor.continuousAt.eventually_ne (by simp)
  filter_upwards [hf, eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 1)] with z hf hz₁
  exact det_jacobiLocalAnalyticPrefactor hN a b hz₁ hf

set_option maxHeartbeats 1200000 in
theorem jacobiLocalRawPrefactor_negative {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      jacobiLocalRawPrefactor N a b (-(r : ℂ)) =
        jacobiLocalAnalyticPrefactor N a b (-(r : ℂ)) := by
  have ht : Tendsto (fun r : ℝ => -(r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, neg_zero] using
      ((Complex.continuous_ofReal.tendsto 0).neg).mono_left nhdsWithin_le_nhds
  filter_upwards [jacobiConformalFactor_negative, jacobiLocalQuarter_half_relation,
    ht.eventually jacobiConformalPhase_eq_logPhase, self_mem_nhdsWithin] with r hF hhalf he hr
  have hr' : 0 < r := hr
  let γ : ℝ := a+b
  let l : ℝ := Real.log (Real.sqrt r+Real.sqrt (1+r))
  let R : ℂ := Real.sqrt (2*(N : ℝ))
  let h : ℂ := (r : ℂ)^(1/4 : ℂ)
  let p : ℂ := jacobiConformalFactor (-(r : ℂ))^(1/4 : ℂ)
  let q : ℂ := (1+(r : ℂ))^(1/4 : ℂ)
  let w : ℂ := (γ : ℂ)^2*jacobiConformalPhase (-(r : ℂ))/4
  let C := jacobiCoshRoot w
  let S := jacobiSinhRoot w
  have hl : 0 < l := jacobi_log_sum_sqrt_pos hr
  have hz : -(r : ℂ) ∈ jacobiOuterDomain := by
    exact Or.inr (Or.inl (by simpa using neg_lt_zero.mpr (show 0 < r from hr)))
  have hz₀ := jacobiOuterDomain_ne_zero hz
  have hz₁ := jacobiOuterDomain_ne_one hz
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hh : h ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)))
  have hp : p ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.mpr
    apply Or.inl
    rw [hF]
    exact Complex.ofReal_ne_zero.mpr (div_pos (sq_pos_of_pos hl) hr).ne'
  have hq : q ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (by intro heq; have heq' := congrArg Complex.re heq; simp at heq'; linarith))
  have hh4 : h^4 = (r : ℂ) := by
    simpa only [h, one_div, Nat.cast_ofNat] using
      Complex.cpow_nat_inv_pow (r : ℂ) (by norm_num : (4 : ℕ) ≠ 0)
  have hw : w = ((γ : ℂ)*(l : ℂ))^2 := by
    dsimp [w, l]
    rw [he, jacobiLogPhase_negative hr]
    push_cast
    ring
  have hDW : jacobiInverseSzego a b (-(r : ℂ))*jacobiLocalWeightRoot a b (-(r : ℂ)) =
      Complex.exp ((γ : ℂ)*(l : ℂ)) := by
    have hh := jacobiInverseSzego_mul_localWeight_negative a b (show 0 < r from hr)
    rw [Real.rpow_def_of_pos (by positivity : 0 < Real.sqrt r+Real.sqrt (1+r))] at hh
    push_cast at hh
    simpa only [γ, l, mul_comm, Complex.ofReal_add] using hh
  have hplus : jacobiInverseSzego a b (-(r : ℂ))*jacobiLocalWeightRoot a b (-(r : ℂ)) +
      (jacobiInverseSzego a b (-(r : ℂ))*jacobiLocalWeightRoot a b (-(r : ℂ)))⁻¹ = 2*C := by
    change _ = 2*jacobiCoshRoot w
    rw [hDW, hw, jacobiCoshRoot_sq, Complex.cosh, Complex.exp_neg]
    ring
  have hminus : jacobiInverseSzego a b (-(r : ℂ))*jacobiLocalWeightRoot a b (-(r : ℂ)) -
      (jacobiInverseSzego a b (-(r : ℂ))*jacobiLocalWeightRoot a b (-(r : ℂ)))⁻¹ =
        2*(γ : ℂ)*h^2*p^2*S := by
    have hhS := jacobiSinhRoot_sq_mul ((γ : ℂ)*(l : ℂ))
    rw [← hw, Complex.sinh, Complex.exp_neg] at hhS
    rw [hDW]
    change h^2*p^2 = (l : ℂ) at hhalf
    dsimp [S]
    rw [show 2*(γ : ℂ)*h^2*p^2*jacobiSinhRoot w =
      2*(γ : ℂ)*(h^2*p^2)*jacobiSinhRoot w by ring, hhalf]
    linear_combination -2*hhS
  have hquarter : jacobiOuterQuarter (-(r : ℂ)) = q/h :=
    jacobiOuterQuarter_negative (show 0 < r from hr)
  have hlocal : jacobiLocalQuarter N (-(r : ℂ)) = R*h*p := by
    simp only [jacobiLocalQuarter, neg_neg, R, h, p]
  have hs : ((-1 : ℂ)^N)^2 = 1 := by
    rw [← pow_mul, show N*2=2*N by omega, pow_mul]
    norm_num
  have hAlg := jacobiLocal_prefactor_algebra
    (jacobiOuterQuarter_ne_zero hz) (jacobiInverseSzego_ne_zero a b (-(r : ℂ)))
    (jacobiLocalWeightRoot_ne_zero a b hz₀ hz₁) hs
    (show jacobiLocalQuarter N (-(r : ℂ)) ≠ 0 by rw [hlocal]; exact mul_ne_zero (mul_ne_zero hR hh) hp)
  rw [hplus, hminus, hquarter, hlocal, jacobiLocal_inner_algebra hq hh hp hR (γ : ℂ) C S] at hAlg
  rw [hh4] at hAlg
  let D := rhDiagonal (jacobiInverseSzegoInfinity a b)⁻¹ (jacobiInverseSzegoInfinity a b)
  have hinner : (!![Complex.I*(γ : ℂ)*R*(r : ℂ)*q⁻¹*p^3*S, R⁻¹*q⁻¹*p⁻¹*C;
      -R*q*p*C, Complex.I*(γ : ℂ)*R⁻¹*q*p*S] : RHMatrix) =
        jacobiLocalRegularInner N γ (-(r : ℂ)) := by
    simp only [jacobiLocalRegularInner, R, p, q, C, S, w, sub_neg_eq_add, neg_neg]
  rw [hinner] at hAlg
  change D * jacobiOuterCore (jacobiOuterQuarter (-(r : ℂ))) *
      rhDiagonal (jacobiInverseSzego a b (-(r : ℂ))) (jacobiInverseSzego a b (-(r : ℂ)))⁻¹ *
      rhDiagonal ((-1 : ℂ)^N*jacobiLocalWeightRoot a b (-(r : ℂ))*Complex.I)
        (((-1 : ℂ)^N*jacobiLocalWeightRoot a b (-(r : ℂ))*Complex.I)⁻¹) *
      jacobiLocalMixMinus * rhDiagonal (jacobiLocalQuarter N (-(r : ℂ)))
        (jacobiLocalQuarter N (-(r : ℂ)))⁻¹ =
      D * jacobiLocalMixMinus * ((-1 : ℂ)^N • jacobiLocalRegularInner N γ (-(r : ℂ)))
  rw [hquarter, hlocal]
  simpa only [mul_assoc] using congrArg (fun A : RHMatrix => D*A) hAlg

theorem analyticAt_jacobiLocalRawPrefactor {N : ℕ} (hN : 0 < N) (a b : ℝ) {z : ℂ}
    (hF : AnalyticAt ℂ jacobiConformalFactor z) (hFs : jacobiConformalFactor z ∈ Complex.slitPlane)
    (hz : -z ∈ Complex.slitPlane) (hz₁ : 1-z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (jacobiLocalRawPrefactor N a b) z := by
  have hdom : z ∈ jacobiOuterDomain := by
    rcases hz with hz | hz
    · exact Or.inr (Or.inl (by simpa only [Complex.neg_re] using neg_pos.mp hz))
    · exact Or.inl (by simpa only [Complex.neg_im] using neg_ne_zero.mp hz)
  have hW := analyticAt_jacobiLocalWeightRoot a b hz hz₁
  have hW₀ := jacobiLocalWeightRoot_ne_zero a b (jacobiOuterDomain_ne_zero hdom)
    (jacobiOuterDomain_ne_one hdom)
  have hD : AnalyticAt ℂ (fun u => jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b u)) z := by
    have hh := ((analyticAt_const (v := ((-1 : ℂ)^N))).mul hW).mul
      (analyticAt_const (v := Complex.I))
    exact analyticAt_rhDiagonal_comp hh (hh.inv (mul_ne_zero
      (mul_ne_zero (pow_ne_zero N (by norm_num)) hW₀) Complex.I_ne_zero))
  have hQ : AnalyticAt ℂ (jacobiLocalQuarter N) z :=
    (analyticAt_const.mul (analyticAt_id.neg.cpow analyticAt_const hz)).mul
      (hF.cpow analyticAt_const hFs)
  have hQ₀ : jacobiLocalQuarter N z ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hz))))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hFs)))
  exact (((analyticAt_jacobiOuterParametrix a b hdom).mul hD).mul analyticAt_const).mul
    (analyticAt_rhDiagonal_comp hQ (hQ.inv hQ₀))

/-- The domain used for the literal left fourth-root branch. -/
def jacobiLocalSlitDisk (δ : ℝ) : Set ℂ := Metric.ball 0 δ ∩ {z | -z ∈ Complex.slitPlane}

theorem isPreconnected_jacobiLocalSlitDisk {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (jacobiLocalSlitDisk δ) := by
  let c : ℂ := -((δ/2 : ℝ) : ℂ)
  have hcball : c ∈ Metric.ball (0 : ℂ) δ := by
    simp only [c, Metric.mem_ball, dist_eq_norm, sub_zero, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hδ).le]
    linarith
  have hcs : -c ∈ Complex.slitPlane := by
    simp only [c, neg_neg]
    exact Complex.ofReal_mem_slitPlane.mpr (half_pos hδ)
  have hs : StarConvex ℝ c {z : ℂ | -z ∈ Complex.slitPlane} := by
    have hh : StarConvex ℝ ((-1 : ℝ) • c) Complex.slitPlane := by
      simpa only [neg_one_smul, c, neg_neg] using
        Complex.starConvex_ofReal_slitPlane (half_pos hδ)
    simpa only [neg_one_smul] using! hh.preimage_smul
  exact (((convex_ball (0 : ℂ) δ).starConvex hcball).inter hs).isPathConnected
    ⟨hcball, hcs⟩ |>.isConnected.isPreconnected

theorem jacobiPhaseInverse_negative {r : ℝ} (hr : 0 ≤ r) :
    jacobiPhaseInverse (-(r : ℂ)) = (((1-Real.cos (Real.sqrt r))/2 : ℝ) : ℂ) := by
  have hs : ((Real.sqrt r : ℂ)*Complex.I)^2 = -(r : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr]
    ring
  have hc := jacobiCoshRoot_sq ((Real.sqrt r : ℂ)*Complex.I)
  rw [hs, Complex.cosh_mul_I, ← Complex.ofReal_cos] at hc
  rw [jacobiPhaseInverse, hc]
  push_cast
  rfl

theorem jacobiPhaseInverse_nonpos {w : ℂ} (hw : w ≤ 0) : 0 ≤ jacobiPhaseInverse w := by
  have hparts := Complex.nonpos_iff.mp hw
  let r : ℝ := -w.re
  have hr : 0 ≤ r := neg_nonneg.mpr hparts.1
  have heq : w = -(r : ℂ) := by
    apply Complex.ext
    · simp [r]
    · simpa using hparts.2
  rw [heq, jacobiPhaseInverse_negative hr]
  exact_mod_cast div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num : (0 : ℝ) ≤ 2)

/-- The conformal map sends the physical slit to the principal model slit. -/
theorem eventually_jacobiConformalPhase_slit :
    ∀ᶠ z in 𝓝 (0 : ℂ), -z ∈ Complex.slitPlane → jacobiConformalPhase z ∈ Complex.slitPlane := by
  filter_upwards [jacobiPhaseInverse_conformalPhase] with z hz hslit
  apply Complex.mem_slitPlane_iff_not_le_zero.mpr
  intro hnonpos
  have hzpos : 0 ≤ z := hz ▸ jacobiPhaseInverse_nonpos hnonpos
  exact (Complex.mem_slitPlane_iff_not_le_zero.mp hslit) (neg_nonpos.mpr hzpos)

theorem eventually_jacobiLocalCoordinate_slit :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ N : ℕ, 0 < N → -z ∈ Complex.slitPlane →
      jacobiLocalCoordinate N z ∈ Complex.slitPlane := by
  filter_upwards [eventually_jacobiConformalPhase_slit] with z hz N hN hslit
  have hh := hz hslit
  have hn : 0 < (N : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) 2
  have hcast : (N : ℂ)^2 = (((N : ℝ)^2 : ℝ) : ℂ) := by norm_cast
  rcases hh with hh | hh
  · apply Or.inl
    change 0 < ((N : ℂ)^2*jacobiConformalPhase z).re
    rw [hcast]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_pos hn hh
  · apply Or.inr
    change ((N : ℂ)^2*jacobiConformalPhase z).im ≠ 0
    rw [hcast]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using mul_ne_zero hn.ne' hh

private theorem jacobi_cpow_quarter_ofReal {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ)^(1/4 : ℂ) = ((r^(1/4 : ℝ) : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    (Complex.ofReal_cpow hr (1/4 : ℝ)).symm

theorem jacobiLocalQuarter_negative_principal {N : ℕ} (hN : 0 < N) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      jacobiLocalQuarter N (-(r : ℂ)) = jacobiLocalCoordinate N (-(r : ℂ))^(1/4 : ℂ) := by
  filter_upwards [jacobiConformalFactor_negative, self_mem_nhdsWithin] with r hF hr
  have hr' : 0 < r := hr
  let A : ℝ := (Real.log (Real.sqrt r+Real.sqrt (1+r)))^2/r
  have hA : 0 < A := div_pos (sq_pos_of_pos (jacobi_log_sum_sqrt_pos hr)) hr
  have hξ : jacobiLocalCoordinate N (-(r : ℂ)) =
      ((((2*(N : ℝ))^2*r*A) : ℝ) : ℂ) := by
    rw [jacobiLocalCoordinate, jacobiConformalPhase_eq_factor, hF]
    dsimp [A]
    push_cast
    ring
  rw [hξ, jacobiLocalQuarter, neg_neg, hF, jacobi_cpow_quarter_ofReal hr.le,
    jacobi_cpow_quarter_ofReal hA.le,
    jacobi_cpow_quarter_ofReal (by positivity : 0 ≤ (2*(N : ℝ))^2*r*A)]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [Real.mul_rpow (by positivity : 0 ≤ (2*(N : ℝ))^2*r) hA.le,
    Real.mul_rpow (sq_nonneg _) hr.le, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ 2*(N : ℝ))]
  norm_num only [show (2 : ℝ)*(1/4) = 1/2 by norm_num]
  rw [← Real.sqrt_eq_rpow]

private theorem jacobiLocalSlitDisk_identity {δ : ℝ} (hδ : 0 < δ) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (jacobiLocalSlitDisk δ))
    (hg : AnalyticOnNhd ℂ g (jacobiLocalSlitDisk δ))
    (he : ∀ᶠ r : ℝ in 𝓝[>] 0, f (-(r : ℂ)) = g (-(r : ℂ))) :
    EqOn f g (jacobiLocalSlitDisk δ) := by
  obtain ⟨η, hη, heq⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  let r₀ := min δ η / 4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hrδ : r₀ < δ := by have h := min_le_left δ η; dsimp [r₀]; linarith
  have hrη : 2*r₀ < η := by have h := min_le_right δ η; dsimp [r₀]; linarith
  have hx : -(r₀ : ℂ) ∈ jacobiLocalSlitDisk δ := by
    refine ⟨?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hr₀.le] using hrδ
    · change -(-(r₀ : ℂ)) ∈ Complex.slitPlane
      simpa only [neg_neg] using Complex.ofReal_mem_slitPlane.mpr hr₀
  apply hf.eqOn_of_preconnected_of_mem_closure hg (isPreconnected_jacobiLocalSlitDisk hδ) hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let d := min (ε/2) (r₀/2)
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hdε : d < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hdr : d ≤ r₀/2 := min_le_right _ _
  have hsum : 0 < r₀+d := add_pos hr₀ hdpos
  have hsumη : r₀+d < η := by linarith
  refine ⟨-((r₀+d : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · exact heq (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hsum] using hsumη) hsum
  · simp only [mem_singleton_iff, neg_inj, Complex.ofReal_inj]
    linarith
  · rw [dist_eq_norm, show -(r₀ : ℂ)-(-((r₀+d : ℝ) : ℂ)) = (d : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hdpos.le]
    exact hdε

/-- The coherent root used above is the actual principal model fourth root. -/
theorem exists_ball_jacobiLocalQuarter_principal {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ jacobiLocalSlitDisk δ,
      jacobiLocalQuarter N z = jacobiLocalCoordinate N z^(1/4 : ℂ) := by
  have hFs : ∀ᶠ z in 𝓝 (0 : ℂ), jacobiConformalFactor z ∈ Complex.slitPlane :=
    analyticAt_jacobiConformalFactor.continuousAt.tendsto.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (analyticAt_jacobiConformalFactor.eventually_analyticAt.and
      (hFs.and (analyticAt_jacobiConformalPhase.eventually_analyticAt.and
        eventually_jacobiLocalCoordinate_slit)))
  have hQ : AnalyticOnNhd ℂ (jacobiLocalQuarter N) (jacobiLocalSlitDisk δ) := by
    intro z hz
    have hh := hd (by simpa only [Metric.mem_ball] using hz.1)
    exact (analyticAt_const.mul (analyticAt_id.neg.cpow analyticAt_const hz.2)).mul
      (hh.1.cpow analyticAt_const hh.2.1)
  have hP : AnalyticOnNhd ℂ (fun z => jacobiLocalCoordinate N z^(1/4 : ℂ))
      (jacobiLocalSlitDisk δ) := by
    intro z hz
    have hh := hd (by simpa only [Metric.mem_ball] using hz.1)
    exact (analyticAt_const.mul hh.2.2.1).cpow analyticAt_const (hh.2.2.2 N hN hz.2)
  exact ⟨δ, hδ, jacobiLocalSlitDisk_identity hδ hQ hP (jacobiLocalQuarter_negative_principal hN)⟩

/-- The literal outer expression (83) is the restriction of the actual holomorphic prefactor.
No jump-gluing, boundedness, or factorization premise is supplied. -/
theorem exists_ball_jacobiLocalRawPrefactor_eq {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      AnalyticOnNhd ℂ (jacobiLocalAnalyticPrefactor N a b) (Metric.ball 0 δ) ∧
      ∀ z ∈ jacobiLocalSlitDisk δ,
        jacobiLocalRawPrefactor N a b z = jacobiLocalAnalyticPrefactor N a b z := by
  have hFs : ∀ᶠ z in 𝓝 (0 : ℂ), jacobiConformalFactor z ∈ Complex.slitPlane :=
    analyticAt_jacobiConformalFactor.continuousAt.tendsto.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  obtain ⟨δ₀, hδ₀, hd⟩ := Metric.eventually_nhds_iff.mp
    (analyticAt_jacobiConformalFactor.eventually_analyticAt.and
      (hFs.and (analyticAt_jacobiLocalAnalyticPrefactor_zero N a b).eventually_analyticAt))
  let δ := min δ₀ (1/2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ₀le : δ ≤ δ₀ := min_le_left _ _
  have hδhalf : δ ≤ 1/2 := min_le_right _ _
  have hdata {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) δ) :=
    hd (lt_of_lt_of_le (by simpa only [Metric.mem_ball] using hz) hδ₀le)
  have hR : AnalyticOnNhd ℂ (jacobiLocalRawPrefactor N a b) (jacobiLocalSlitDisk δ) := by
    intro z hz
    have hh := hdata hz.1
    have hzNorm : ‖z‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz.1
    apply analyticAt_jacobiLocalRawPrefactor hN a b hh.1 hh.2.1 hz.2
    apply Or.inl
    simp only [Complex.sub_re, Complex.one_re]
    have := Complex.re_le_norm z
    linarith
  have hA : AnalyticOnNhd ℂ (jacobiLocalAnalyticPrefactor N a b) (Metric.ball 0 δ) :=
    fun z hz => (hdata hz).2.2
  obtain ⟨η, hη, heq⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (jacobiLocalRawPrefactor_negative hN a b))
  let r₀ := min δ η / 4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hrδ : r₀ < δ := by
    have h := min_le_left δ η
    dsimp [r₀]
    linarith
  have hrη : 2*r₀ < η := by
    have h := min_le_right δ η
    dsimp [r₀]
    linarith
  have hx : -(r₀ : ℂ) ∈ jacobiLocalSlitDisk δ := by
    refine ⟨?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hr₀.le] using hrδ
    · change -(-(r₀ : ℂ)) ∈ Complex.slitPlane
      simpa only [neg_neg] using Complex.ofReal_mem_slitPlane.mpr hr₀
  have hclosure : -(r₀ : ℂ) ∈ closure
      ({z | jacobiLocalRawPrefactor N a b z = jacobiLocalAnalyticPrefactor N a b z} \ {-(r₀ : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let d := min (ε/2) (r₀/2)
    have hdpos : 0 < d := by dsimp [d]; positivity
    have hdε : d < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hdr : d ≤ r₀/2 := min_le_right _ _
    have hsum : 0 < r₀+d := add_pos hr₀ hdpos
    have hsumη : r₀+d < η := by linarith
    refine ⟨-((r₀+d : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact heq (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hsum] using hsumη) hsum
    · simp only [mem_singleton_iff, neg_inj, Complex.ofReal_inj]
      linarith
    · rw [dist_eq_norm, show -(r₀ : ℂ)-(-((r₀+d : ℝ) : ℂ)) = (d : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hdpos.le]
      exact hdε
  refine ⟨δ, hδ, hA, ?_⟩
  exact hR.eqOn_of_preconnected_of_mem_closure (hA.mono inter_subset_left)
    (isPreconnected_jacobiLocalSlitDisk hδ) hx hclosure

/-- Literal donor (83), now with the principal fourth root of the actual model argument. -/
def jacobiLocalPrincipalPrefactor (N : ℕ) (a b : ℝ) (z : ℂ) : RHMatrix :=
  jacobiOuterParametrix a b z * jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z) *
    jacobiLocalMixMinus *
      rhDiagonal (jacobiLocalCoordinate N z^(1/4 : ℂ)) (jacobiLocalCoordinate N z^(1/4 : ℂ))⁻¹

/-- The actual principal-branch prefactor (83) has a determinant-one holomorphic extension at 0. -/
theorem exists_ball_jacobiLocalPrefactor {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      AnalyticOnNhd ℂ (jacobiLocalAnalyticPrefactor N a b) (Metric.ball 0 δ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) δ, (jacobiLocalAnalyticPrefactor N a b z).det = 1) ∧
      ∀ z ∈ jacobiLocalSlitDisk δ,
        jacobiLocalAnalyticPrefactor N a b z = jacobiLocalPrincipalPrefactor N a b z := by
  obtain ⟨δR, hδR, hA, hR⟩ := exists_ball_jacobiLocalRawPrefactor_eq hN a b
  obtain ⟨δQ, hδQ, hQ⟩ := exists_ball_jacobiLocalQuarter_principal hN
  obtain ⟨δD, hδD, hD⟩ := Metric.eventually_nhds_iff.mp
    (eventually_det_jacobiLocalAnalyticPrefactor hN a b)
  let δ := min δR (min δQ δD)
  have hδ : 0 < δ := lt_min hδR (lt_min hδQ hδD)
  have hRle : δ ≤ δR := min_le_left _ _
  have hQle : δ ≤ δQ := (min_le_right _ _).trans (min_le_left _ _)
  have hDle : δ ≤ δD := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, hA.mono (Metric.ball_subset_ball hRle), ?_, ?_⟩
  · intro z hz
    exact hD (lt_of_lt_of_le (by simpa only [Metric.mem_ball] using hz) hDle)
  · intro z hz
    have hzR : z ∈ jacobiLocalSlitDisk δR := ⟨Metric.ball_subset_ball hRle hz.1, hz.2⟩
    have hzQ : z ∈ jacobiLocalSlitDisk δQ := ⟨Metric.ball_subset_ball hQle hz.1, hz.2⟩
    rw [← hR z hzR, jacobiLocalRawPrefactor, hQ z hzQ]
    rfl

/-- The full endpoint limit uses the actual formula, with the corrected lower-right entry `i(a+b)`. -/
theorem tendsto_jacobiLocalPrincipalPrefactor_zero {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    Tendsto (jacobiLocalPrincipalPrefactor N a b)
      (𝓝[{z : ℂ | -z ∈ Complex.slitPlane}] 0)
      (𝓝 (jacobiLocalAnalyticPrefactor N a b 0)) := by
  obtain ⟨δ, hδ, _, _, heq⟩ := exists_ball_jacobiLocalPrefactor hN a b
  apply ((analyticAt_jacobiLocalAnalyticPrefactor_zero N a b).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with z hz hzB
  exact heq z ⟨hzB, hz⟩

/-- The shear entry in the endpoint constant does not change its leading nilpotent conjugation. -/
theorem jacobiLocalEndpoint_nilpotent_conjugation (c : ℂ) :
    (!![0, 1; -1, c] : RHMatrix) * Matrix.single 0 1 1 *
      (!![0, 1; -1, c] : RHMatrix)⁻¹ = -Matrix.single 1 0 1 := by
  have hinv : (!![0, 1; -1, c] : RHMatrix)⁻¹ = !![c, -1; 1, 0] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.vecHead, Matrix.vecTail]

private theorem jacobi_sqrt_neg_upper {z : ℂ} (hz : 0 < z.im) :
    Complex.sqrt (-z) = -Complex.I*Complex.sqrt z := by
  have hp : rhPhase (-1/2) = -Complex.I := by
    unfold rhPhase
    rw [show (↑(Real.pi*(-1/2 : ℝ)) : ℂ)*Complex.I = -(Real.pi : ℂ)/2*Complex.I by push_cast; ring]
    exact Complex.exp_neg_pi_div_two_mul_I
  simpa [Complex.sqrt, one_div, hp] using cpow_neg_upper 1 hz

private theorem jacobi_sqrt_neg_lower {z : ℂ} (hz : z.im < 0) :
    Complex.sqrt (-z) = Complex.I*Complex.sqrt z := by
  have hp : rhPhase (1/2) = Complex.I := by
    unfold rhPhase
    rw [show (↑(Real.pi*(1/2 : ℝ)) : ℂ)*Complex.I = (Real.pi : ℂ)/2*Complex.I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have hh : (-z)^(1/2 : ℂ) = rhPhase (1/2)*z^(1/2 : ℂ) := by
    simpa only [Complex.ofReal_one] using cpow_neg_lower 1 hz
  rw [hp] at hh
  simpa only [Complex.sqrt, one_div] using hh

theorem jacobiPhi_left_formula {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    jacobiPhi z = 2*z-1-2*Complex.sqrt (-z)*Complex.sqrt (1-z) := by
  have hprod : Complex.sqrt z*Complex.sqrt (z-1) =
      -(Complex.sqrt (-z)*Complex.sqrt (1-z)) := by
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · rw [show 1-z = -(z-1) by ring, jacobi_sqrt_neg_lower hi,
        jacobi_sqrt_neg_lower (by simpa using hi)]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · have hneg : 0 ≤ -z := by
        apply Complex.nonneg_iff.mpr
        rcases hz with hz | hz
        · exact ⟨hz.le, by simp [hi]⟩
        · exact (hz (by simp [hi])).elim
      have hone : 0 ≤ 1-z := by
        apply Complex.nonneg_iff.mpr
        have hre := (Complex.nonneg_iff.mp hneg).1
        constructor
        · simp only [Complex.sub_re, Complex.one_re, Complex.neg_re] at hre ⊢
          linarith
        · simp [hi]
      have h₀ : Complex.sqrt z = Complex.I*Complex.sqrt (-z) := by
        simpa only [neg_neg] using Complex.sqrt_neg_of_nonneg hneg
      have h₁ : Complex.sqrt (z-1) = Complex.I*Complex.sqrt (1-z) := by
        rw [show z-1 = -(1-z) by ring, Complex.sqrt_neg_of_nonneg hone]
      rw [h₀, h₁]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · rw [show 1-z = -(z-1) by ring, jacobi_sqrt_neg_upper hi,
        jacobi_sqrt_neg_upper (by simpa using hi)]
      ring_nf
      simp only [Complex.I_sq]
      ring
  unfold jacobiPhi
  linear_combination 2*hprod

theorem analyticAt_jacobiPhi_left {z : ℂ} (hz : -z ∈ Complex.slitPlane)
    (hz₁ : 1-z ∈ Complex.slitPlane) : AnalyticAt ℂ jacobiPhi z := by
  have hs₀ := Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hz)
  have hs₁ := Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hz₁)
  have h₀ : AnalyticAt ℂ (fun w : ℂ => Complex.sqrt (-w)) z :=
    hs₀.comp_of_eq analyticAt_id.neg rfl
  have h₁ : AnalyticAt ℂ (fun w : ℂ => Complex.sqrt (1-w)) z :=
    hs₁.comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
  have ha : AnalyticAt ℂ (fun w : ℂ => 2*w-1-2*Complex.sqrt (-w)*Complex.sqrt (1-w)) z :=
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).sub
      ((analyticAt_const.mul h₀).mul h₁)
  apply ha.congr
  have hb : ∀ᶠ w in 𝓝 z, -w ∈ Complex.slitPlane :=
    continuous_neg.continuousAt.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hz)
  exact hb.mono fun w hw => (jacobiPhi_left_formula hw).symm

theorem jacobiLocalLogRoot_negative_quarter (N : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      jacobiLocalLogRoot N (-(r : ℂ)) = jacobiLocalQuarter N (-(r : ℂ))^2 := by
  filter_upwards [jacobiLocalQuarter_half_relation, self_mem_nhdsWithin] with r hh hr
  have hR : (Real.sqrt (2*(N : ℝ)) : ℂ)^2 = 2*(N : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  rw [jacobiLocalLogRoot, jacobiPhi_ratio_negative hr,
    ← Complex.ofReal_log (sq_nonneg _), Real.log_pow,
    jacobiLocalQuarter, neg_neg, mul_pow, mul_pow, hR]
  push_cast
  have heq : (2*(N : ℂ))*((r : ℂ)^(1/4 : ℂ))^2*
      (jacobiConformalFactor (-(r : ℂ))^(1/4 : ℂ))^2 =
      2*(N : ℂ)*(((r : ℂ)^(1/4 : ℂ))^2*
        (jacobiConformalFactor (-(r : ℂ))^(1/4 : ℂ))^2) := by ring
  rw [heq, hh]
  ring

/-- The root in the exponential cancellation (105) is the principal model square root. -/
theorem exists_ball_jacobiLocalLogRoot_principal {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ jacobiLocalSlitDisk δ,
      jacobiLocalLogRoot N z = jacobiLocalCoordinate N z^(1/2 : ℂ) := by
  have hratio : Tendsto (fun z : ℂ => jacobiPhi z/jacobiPhi 0) (𝓝 0) (𝓝 1) := by
    convert tendsto_jacobiPhi_zero.div_const (jacobiPhi 0) using 1
    simp
  have hratioSlit := hratio.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
  have hFs : ∀ᶠ z in 𝓝 (0 : ℂ), jacobiConformalFactor z ∈ Complex.slitPlane :=
    analyticAt_jacobiConformalFactor.continuousAt.tendsto.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  obtain ⟨δ₀, hδ₀, hd⟩ := Metric.eventually_nhds_iff.mp
    (analyticAt_jacobiConformalFactor.eventually_analyticAt.and (hFs.and hratioSlit))
  let δ₁ := min δ₀ (1/2)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (by norm_num)
  have hdata {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) δ₁) :=
    hd (lt_of_lt_of_le (by simpa only [Metric.mem_ball] using hz) (min_le_left _ _))
  have hL : AnalyticOnNhd ℂ (jacobiLocalLogRoot N) (jacobiLocalSlitDisk δ₁) := by
    intro z hz
    have hzNorm : ‖z‖ < δ₁ := by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz.1
    have hz₁ : 1-z ∈ Complex.slitPlane := by
      apply Or.inl
      have hh := Complex.re_le_norm z
      have hb : δ₁ ≤ 1/2 := min_le_right _ _
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact analyticAt_const.mul (((analyticAt_jacobiPhi_left hz.2 hz₁).div_const).clog
      (hdata hz.1).2.2)
  have hQ : AnalyticOnNhd ℂ (fun z => jacobiLocalQuarter N z^2) (jacobiLocalSlitDisk δ₁) := by
    intro z hz
    have hh := hdata hz.1
    exact ((analyticAt_const.mul (analyticAt_id.neg.cpow analyticAt_const hz.2)).mul
      (hh.1.cpow analyticAt_const hh.2.1)).pow 2
  have hEq := jacobiLocalSlitDisk_identity hδ₁ hL hQ (jacobiLocalLogRoot_negative_quarter N)
  obtain ⟨δQ, hδQ, hP⟩ := exists_ball_jacobiLocalQuarter_principal hN
  refine ⟨min δ₁ δQ, lt_min hδ₁ hδQ, ?_⟩
  intro z hz
  have hz₁ : z ∈ jacobiLocalSlitDisk δ₁ := ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  have hzQ : z ∈ jacobiLocalSlitDisk δQ := ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  rw [hEq hz₁]
  change jacobiLocalQuarter N z^2 = _
  rw [hP z hzQ, ← Complex.cpow_mul_nat]
  norm_num

/-- Equation (105) with the actual weight branch and the actual principal model square root. -/
theorem exists_ball_jacobiLocalWeight_model_cancellation {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ jacobiLocalSlitDisk δ,
      rhDiagonal (Complex.exp (jacobiLocalCoordinate N z^(1/2 : ℂ)))
          (Complex.exp (jacobiLocalCoordinate N z^(1/2 : ℂ)))⁻¹ *
        rhDiagonal (-Complex.I) Complex.I *
        rhDiagonal (jacobiLocalWeightRoot a b z)⁻¹ (jacobiLocalWeightRoot a b z) *
        rhDiagonal (jacobiPhi z ^ N)⁻¹ (jacobiPhi z ^ N) =
        (jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z))⁻¹ := by
  obtain ⟨δ₀, hδ₀, hroot⟩ := exists_ball_jacobiLocalLogRoot_principal hN
  refine ⟨min δ₀ (1/2), lt_min hδ₀ (by norm_num), ?_⟩
  intro z hz
  have hz₀ : z ≠ 0 := fun h => Complex.zero_notMem_slitPlane (by simpa [h] using hz.2)
  have hz₁ : z ≠ 1 := by
    have hn : ‖z‖ < 1/2 := lt_of_lt_of_le
      (by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz.1) (min_le_right _ _)
    intro h
    simp [h] at hn
    norm_num at hn
  have hzR : z ∈ jacobiLocalSlitDisk δ₀ := ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  rw [← hroot z hzR]
  exact jacobiLocalWeightRoot_cancellation_105 N a b hz₀ hz₁

theorem analyticAt_jacobiLocalAnalyticPrefactor_inv_zero {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    AnalyticAt ℂ (fun z => (jacobiLocalAnalyticPrefactor N a b z)⁻¹) 0 := by
  have ha := analyticAt_rhQuotient (f := fun _ : ℂ => (1 : RHMatrix))
    (g := jacobiLocalAnalyticPrefactor N a b) analyticAt_const
    (analyticAt_jacobiLocalAnalyticPrefactor_zero N a b)
  have ha' : AnalyticAt ℂ (fun z => (jacobiLocalAnalyticPrefactor N a b z).adjugate) 0 := by
    simpa only [rhQuotient, one_mul] using ha
  apply ha'.congr
  filter_upwards [eventually_det_jacobiLocalAnalyticPrefactor hN a b] with z hz
  have hi : (jacobiLocalAnalyticPrefactor N a b z)⁻¹ =
      (jacobiLocalAnalyticPrefactor N a b z).adjugate := by
    apply Matrix.inv_eq_right_inv
    simp [Matrix.mul_adjugate, hz]
  exact hi.symm

/-- Local norm control of the actual analytic prefactor and its inverse. -/
theorem exists_ball_jacobiLocalAnalyticPrefactor_norm_bound {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ z ∈ Metric.ball (0 : ℂ) δ,
      ‖jacobiLocalAnalyticPrefactor N a b z‖ + ‖(jacobiLocalAnalyticPrefactor N a b z)⁻¹‖ ≤ K := by
  let K := ‖jacobiLocalAnalyticPrefactor N a b 0‖+
    ‖(jacobiLocalAnalyticPrefactor N a b 0)⁻¹‖+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hc := (analyticAt_jacobiLocalAnalyticPrefactor_zero N a b).continuousAt.norm.add
    (analyticAt_jacobiLocalAnalyticPrefactor_inv_zero hN a b).continuousAt.norm
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ),
      ‖jacobiLocalAnalyticPrefactor N a b z‖+‖(jacobiLocalAnalyticPrefactor N a b z)⁻¹‖ < K :=
    hc.tendsto.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hb
  exact ⟨δ, K, hδ, hK, fun z hz => (hd (by simpa only [Metric.mem_ball] using hz)).le⟩

end PainleveOrthogonalSymplectic

end
