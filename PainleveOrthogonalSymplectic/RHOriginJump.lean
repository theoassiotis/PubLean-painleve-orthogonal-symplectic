module

public import PainleveOrthogonalSymplectic.RHOriginCauchy
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FinCases

/-! Scalar boundary limits and matrix jumps of the origin factor in RHP 2.1. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem continuous_rhUpper : Continuous rhUpper := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [rhUpper] <;> fun_prop

private theorem continuous_rhDiagonalPair : Continuous (fun p : ℂ × ℂ => rhDiagonal p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal] <;> fun_prop

def rhOriginGauge (a x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((x : ℂ) / z) * z ^ ((a : ℂ) / 2)

theorem rhOriginFactor_eq_gauge (a x : ℝ) (z : ℂ) :
    rhOriginFactor a x z = rhUpper (rhOriginCauchy a x z) *
      rhDiagonal (rhOriginGauge a x z) (rhOriginGauge a x z)⁻¹ * rhSectorFactor a z := by
  unfold rhOriginFactor rhOriginGauge
  rw [mul_assoc (rhUpper _) (rhDiagonal _ _), show -(x : ℂ) / z = -((x : ℂ) / z) by ring,
    show -(a : ℂ) / 2 = -((a : ℂ) / 2) by ring, Complex.exp_neg, Complex.cpow_neg, mul_inv]
  simp [rhDiagonal]

private theorem tendsto_rhOriginFactor_of_parts {a x : ℝ} {l : Filter ℂ} {c d : ℂ} {S : RHMatrix}
    (hc : Tendsto (rhOriginCauchy a x) l (𝓝 c)) (hd : Tendsto (rhOriginGauge a x) l (𝓝 d))
    (hd₀ : d ≠ 0) (hS : rhSectorFactor a =ᶠ[l] fun _ => S) :
    Tendsto (rhOriginFactor a x) l (𝓝 (rhUpper c * rhDiagonal d d⁻¹ * S)) := by
  have hu : Tendsto (fun z => rhUpper (rhOriginCauchy a x z)) l (𝓝 (rhUpper c)) :=
    (continuous_rhUpper.tendsto c).comp hc
  have hd₁ := (continuous_rhDiagonalPair.tendsto (d, d⁻¹)).comp
    (hd.prodMk_nhds (hd.inv₀ hd₀))
  have hs : Tendsto (rhSectorFactor a) l (𝓝 S) := tendsto_const_nhds.congr' hS.symm
  exact ((hu.mul hd₁).mul hs).congr (fun z => (rhOriginFactor_eq_gauge a x z).symm)

theorem rhRayDir_middle : rhRayDir (1 : Fin 3) = -1 := by
  simp [rhRayDir, rhRayAngle]

private theorem nhdsWithin_rhSide_middle_upper (r : ℝ) :
    𝓝[rhSide 1 (-(r : ℂ)) true] (-(r : ℂ)) ≤ 𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ)) := by
  apply nhdsWithin_mono
  intro z hz
  simpa [rhSide, rhRayDir_middle] using hz.2

private theorem nhdsWithin_rhSide_middle_lower (r : ℝ) :
    𝓝[rhSide 1 (-(r : ℂ)) false] (-(r : ℂ)) ≤ 𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ)) := by
  apply nhdsWithin_mono
  intro z hz
  simpa [rhSide, rhRayDir_middle, neg_pos] using hz.2

private theorem tendsto_arg_upper_at_neg {r : ℝ} (hr : 0 < r) :
    Tendsto Complex.arg (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ))) (𝓝 Real.pi) :=
  (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using hr) (by simp)).mono_left
    (nhdsWithin_mono _ (show {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.im} from
      fun z hz => (show 0 < z.im from hz).le))

private theorem tendsto_arg_lower_at_neg {r : ℝ} (hr : 0 < r) :
    Tendsto Complex.arg (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) (𝓝 (-Real.pi)) :=
  Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (by simpa using hr) (by simp)

theorem eventually_rhSectorFactor_middle {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (rhSectorFactor a =ᶠ[𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ))] fun _ => rhLower (-rhPhase a)) ∧
    (rhSectorFactor a =ᶠ[𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))] fun _ => rhLower (rhPhase (-a))) := by
  constructor
  · filter_upwards [(tendsto_arg_upper_at_neg hr).eventually
        (lt_mem_nhds (by linarith [Real.pi_pos] : 2 * Real.pi / 3 < Real.pi))] with z hz
    exact ite_eq_left hz
  · filter_upwards [(tendsto_arg_lower_at_neg hr).eventually
        (gt_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < -2 * Real.pi / 3))] with z hz
    have h : ¬ 2 * Real.pi / 3 < z.arg := by
      change z.arg < -2 * Real.pi / 3 at hz
      linarith [Real.pi_pos]
    exact (ite_eq_right h).trans (ite_eq_left hz)

theorem tendsto_cpow_at_neg {r : ℝ} (hr : 0 < r) (b : ℂ) :
    Tendsto (fun z : ℂ => z ^ b) (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ)))
      (𝓝 (Complex.exp (((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * b))) ∧
    Tendsto (fun z : ℂ => z ^ b) (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ)))
      (𝓝 (Complex.exp (((Real.log r : ℂ) - (Real.pi : ℂ) * Complex.I) * b))) := by
  have hre : (-(r : ℂ)).re < 0 := by simpa using hr
  have him : (-(r : ℂ)).im = 0 := by simp
  have hn : ‖-(r : ℂ)‖ = r := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hu := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).mono_left
    (nhdsWithin_mono _ fun z hz => (show 0 < z.im from hz).le)
  have hl := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him
  rw [hn] at hu hl
  constructor
  · apply ((Complex.continuous_exp.tendsto _).comp (hu.mul_const b)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : z ≠ 0 := fun e => (show 0 < z.im from hz).ne' (by simp [e])
    exact (Complex.cpow_def_of_ne_zero h b).symm
  · apply ((Complex.continuous_exp.tendsto _).comp (hl.mul_const b)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : z ≠ 0 := fun e => (show z.im < 0 from hz).ne (by simp [e])
    exact (Complex.cpow_def_of_ne_zero h b).symm

private def rhMiddleMagnitude (a x r : ℝ) : ℂ :=
  ((Real.exp (-(x / r)) * r ^ (a / 2) : ℝ) : ℂ)

private theorem rhMiddleMagnitude_ne_zero {a x r : ℝ} (hr : 0 < r) : rhMiddleMagnitude a x r ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)).ne'

private theorem rhMiddleMagnitude_sq {a x r : ℝ} (hr : 0 < r) :
    rhMiddleMagnitude a x r ^ 2 = (rhOriginCutoffDensity a x r : ℂ) := by
  have hpow : (r ^ (a / 2)) ^ 2 = r ^ a := by
    rw [pow_two, ← Real.rpow_add hr, show a / 2 + a / 2 = a by ring]
  have hexp : Real.exp (-(x / r)) ^ 2 = Real.exp (-(2 * x / r)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [rhMiddleMagnitude, ← Complex.ofReal_pow, mul_pow, hpow, hexp, rhOriginCutoffDensity, mul_comm]

private theorem rhPhase_half_sq (a : ℝ) : rhPhase (a / 2) ^ 2 = rhPhase a := by
  rw [rhPhase, rhPhase, pow_two, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem rhPhase_neg_eq_inv (a : ℝ) : rhPhase (-a) = (rhPhase a)⁻¹ := by
  rw [rhPhase, rhPhase, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

private theorem tendsto_rhOriginGauge_at_neg (a x : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (rhOriginGauge a x) (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ)))
      (𝓝 (rhMiddleMagnitude a x r * rhPhase (a / 2))) ∧
    Tendsto (rhOriginGauge a x) (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ)))
      (𝓝 (rhMiddleMagnitude a x r * (rhPhase (a / 2))⁻¹)) := by
  have hz₀ : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')
  have he : ContinuousAt (fun z : ℂ => Complex.exp ((x : ℂ) / z)) (-(r : ℂ)) :=
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hz₀)
  have hE : Complex.exp ((x : ℂ) / -(r : ℂ)) = (Real.exp (-(x / r)) : ℂ) := by
    rw [div_neg, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div]
  have hR : Complex.exp ((Real.log r : ℂ) * ((a : ℂ) / 2)) = ((r ^ (a / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hr.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_cpow hr.le]
  have hP : (Real.pi : ℂ) * Complex.I * ((a : ℂ) / 2) = (↑(Real.pi * (a / 2)) : ℂ) * Complex.I := by
    push_cast
    ring
  obtain ⟨hu, hl⟩ := tendsto_cpow_at_neg hr ((a : ℂ) / 2)
  have hU := (he.tendsto.mono_left nhdsWithin_le_nhds).mul hu
  have hL := (he.tendsto.mono_left nhdsWithin_le_nhds).mul hl
  rw [hE, add_mul, Complex.exp_add, hR, hP, ← rhPhase, ← mul_assoc, ← Complex.ofReal_mul] at hU
  rw [hE, sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, hR, hP, ← rhPhase,
    ← mul_assoc, ← Complex.ofReal_mul] at hL
  exact ⟨hU, hL⟩

private theorem rhOriginMatrix_middle_jump {B P L : ℂ} (hB : B ≠ 0) (hP : P ≠ 0) :
    rhUpper (L + B ^ 2) * rhDiagonal (B * P) (B * P)⁻¹ * rhLower (-(P ^ 2)) =
      rhUpper L * rhDiagonal (B * P⁻¹) (B * P⁻¹)⁻¹ * rhLower ((P⁻¹) ^ 2) * !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal, rhUpper, rhLower] <;>
    field_simp <;> ring

/-- The inward-oriented negative ray has its positive side above the real axis. -/
theorem rhOriginFactor_trace_jump_middle {a x r : ℝ} (ha : -1 < a) (hx : 0 ≤ x) (hr : 0 < r) :
    ∃ m p : RHMatrix, rhTrace (rhOriginFactor a x) 1 (-(r : ℂ)) false m ∧
      rhTrace (rhOriginFactor a x) 1 (-(r : ℂ)) true p ∧ p = m * rhJump a 1 := by
  obtain ⟨U, L, hU, hL, hUL⟩ := rhOriginCauchy_trace_jump ha hx hr
  obtain ⟨hGaugeUpper, hGaugeLower⟩ := tendsto_rhOriginGauge_at_neg a x hr
  obtain ⟨hSectorUpper, hSectorLower⟩ := eventually_rhSectorFactor_middle hr a
  let B := rhMiddleMagnitude a x r
  let P := rhPhase (a / 2)
  have hB : B ≠ 0 := rhMiddleMagnitude_ne_zero hr
  have hP : P ≠ 0 := Complex.exp_ne_zero _
  have hTraceUpper := tendsto_rhOriginFactor_of_parts hU hGaugeUpper (mul_ne_zero hB hP) hSectorUpper
  have hTraceLower := tendsto_rhOriginFactor_of_parts hL hGaugeLower (mul_ne_zero hB (inv_ne_zero hP)) hSectorLower
  refine ⟨_, _, hTraceLower.mono_left (nhdsWithin_rhSide_middle_lower r),
    hTraceUpper.mono_left (nhdsWithin_rhSide_middle_upper r), ?_⟩
  have hphase : P ^ 2 = rhPhase a := rhPhase_half_sq a
  have hphase' : (P⁻¹) ^ 2 = rhPhase (-a) := by rw [inv_pow, hphase, rhPhase_neg_eq_inv]
  have hUeq : U = L + B ^ 2 := by rw [rhMiddleMagnitude_sq hr]; exact sub_eq_iff_eq_add'.mp hUL
  rw [hUeq, ← hphase, ← hphase']
  change rhUpper (L + B ^ 2) * rhDiagonal (B * P) (B * P)⁻¹ * rhLower (-(P ^ 2)) =
    rhUpper L * rhDiagonal (B * P⁻¹) (B * P⁻¹)⁻¹ * rhLower ((P⁻¹) ^ 2) * !![0, 1; -1, 0]
  exact rhOriginMatrix_middle_jump hB hP

private theorem rhArg_of_mem_ray {j : Fin 3} {ξ : ℂ} (hξ : ξ ∈ rhRay j) : ξ.arg = rhRayAngle j := by
  obtain ⟨r, hr, rfl⟩ := hξ
  rw [Complex.arg_real_mul _ hr, rhRayDir, Complex.arg_exp_mul_I, toIocMod_eq_self]
  fin_cases j <;> simp [rhRayAngle] <;> constructor <;> linarith [Real.pi_pos]

private theorem rhMem_ray_ne_zero {j : Fin 3} {ξ : ℂ} (hξ : ξ ∈ rhRay j) : ξ ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := hξ
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

private theorem rotated_rhRay_im (j : Fin 3) (z : ℂ) :
    (star (rhRayDir j) * z).im = ‖z‖ * Real.sin (z.arg - rhRayAngle j) := by
  have hstar : star (rhRayDir j) = Complex.exp (-((rhRayAngle j : ℂ) * Complex.I)) := by
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hangle : -((rhRayAngle j : ℂ) * Complex.I) + (z.arg : ℂ) * Complex.I =
      ((z.arg - rhRayAngle j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  calc
    _ = (star (rhRayDir j) * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I))).im := by
      rw [Complex.norm_mul_exp_arg_mul_I]
    _ = (((‖z‖ : ℂ) * Complex.exp (((z.arg - rhRayAngle j : ℝ) : ℂ) * Complex.I))).im := by
      rw [mul_left_comm, hstar, ← Complex.exp_add, hangle]
    _ = _ := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]

private theorem eventually_arg_on_rhSide {j : Fin 3} {ξ : ℂ} (hξ : ξ ∈ rhRay j)
    (hslit : ξ ∈ Complex.slitPlane) (plus : Bool) :
    ∀ᶠ z in 𝓝[rhSide j ξ plus] ξ, if plus then z.arg < rhRayAngle j else rhRayAngle j < z.arg := by
  have harg := rhArg_of_mem_ray hξ
  have hlim := (Complex.continuousAt_arg hslit).tendsto
  rw [harg] at hlim
  have hnear : ∀ᶠ z in 𝓝 ξ, z.arg ∈ Ioo (rhRayAngle j - Real.pi) (rhRayAngle j + Real.pi) :=
    hlim.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with z hz hn
  have hrot : (star (rhRayDir j) * (z - ξ)).im = ‖z‖ * Real.sin (z.arg - rhRayAngle j) := by
    rw [mul_sub, Complex.sub_im, rotated_rhRay_im, rotated_rhRay_im, harg, sub_self, Real.sin_zero,
      mul_zero, sub_zero]
  have htz : 0 < (if plus then (-1 : ℝ) else 1) * (star (rhRayDir j) * (z - ξ)).im := hz.2
  rw [hrot] at htz
  cases plus
  · simp only [Bool.false_eq_true, ite_false, one_mul] at htz ⊢
    by_contra! h
    have hs : Real.sin (z.arg - rhRayAngle j) ≤ 0 := by
      rcases h.lt_or_eq with h' | h'
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h') (by linarith [hn.1])).le
      · simp [h']
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hs)) htz
  · simp only [ite_true, neg_one_mul, neg_pos] at htz ⊢
    by_contra! h
    have hs : 0 ≤ Real.sin (z.arg - rhRayAngle j) := by
      rcases h.lt_or_eq with h' | h'
      · exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h') (by linarith [hn.2])).le
      · simp [h']
    exact (not_lt_of_ge (mul_nonneg (norm_nonneg _) hs)) htz

theorem eventually_rhSectorFactor_first {ξ : ℂ} (a : ℝ) (hξ : ξ ∈ rhRay 0)
    (hslit : ξ ∈ Complex.slitPlane) :
    (rhSectorFactor a =ᶠ[𝓝[rhSide 0 ξ true] ξ] fun _ => 1) ∧
      (rhSectorFactor a =ᶠ[𝓝[rhSide 0 ξ false] ξ] fun _ => rhLower (-rhPhase a)) := by
  have harg : ξ.arg = 2 * Real.pi / 3 := by simpa [rhRayAngle] using rhArg_of_mem_ray hξ
  have hnear : ∀ᶠ z in 𝓝 ξ, -2 * Real.pi / 3 < z.arg :=
    ((Complex.continuousAt_arg hslit).tendsto).eventually (lt_mem_nhds (by rw [harg]; linarith [Real.pi_pos]))
  constructor
  · filter_upwards [eventually_arg_on_rhSide hξ hslit true, hnear.filter_mono nhdsWithin_le_nhds]
      with z hz hn
    have hz' : z.arg < 2 * Real.pi / 3 := by simpa [rhRayAngle] using hz
    exact (ite_eq_right hz'.not_gt).trans (ite_eq_right hn.not_gt)
  · filter_upwards [eventually_arg_on_rhSide hξ hslit false] with z hz
    exact ite_eq_left (by simpa [rhRayAngle] using hz)

theorem eventually_rhSectorFactor_last {ξ : ℂ} (a : ℝ) (hξ : ξ ∈ rhRay 2)
    (hslit : ξ ∈ Complex.slitPlane) :
    (rhSectorFactor a =ᶠ[𝓝[rhSide 2 ξ true] ξ] fun _ => rhLower (rhPhase (-a))) ∧
      (rhSectorFactor a =ᶠ[𝓝[rhSide 2 ξ false] ξ] fun _ => 1) := by
  have harg : ξ.arg = -2 * Real.pi / 3 := by simpa [rhRayAngle] using rhArg_of_mem_ray hξ
  have hnear : ∀ᶠ z in 𝓝 ξ, z.arg < 2 * Real.pi / 3 :=
    ((Complex.continuousAt_arg hslit).tendsto).eventually (gt_mem_nhds (by rw [harg]; linarith [Real.pi_pos]))
  constructor
  · filter_upwards [eventually_arg_on_rhSide hξ hslit true, hnear.filter_mono nhdsWithin_le_nhds]
      with z hz hn
    exact (ite_eq_right hn.not_gt).trans (ite_eq_left (by simpa [rhRayAngle] using hz))
  · filter_upwards [eventually_arg_on_rhSide hξ hslit false, hnear.filter_mono nhdsWithin_le_nhds]
      with z hz hn
    have hz' : -2 * Real.pi / 3 < z.arg := by simpa [rhRayAngle] using hz
    exact (ite_eq_right hn.not_gt).trans (ite_eq_right hz'.not_gt)

theorem analyticAt_rhOriginGauge {a x : ℝ} {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (rhOriginGauge a x) z := by
  have he : AnalyticAt ℂ (fun w : ℂ => (x : ℂ) / w) z :=
    analyticAt_const.div analyticAt_id (Complex.slitPlane_ne_zero hz)
  have hpow : AnalyticAt ℂ (fun w : ℂ => w ^ ((a : ℂ) / 2)) z :=
    analyticAt_id.cpow analyticAt_const hz
  exact he.cexp.mul hpow

theorem rhOriginGauge_ne_zero {a x : ℝ} {z : ℂ} (hz : z ≠ 0) : rhOriginGauge a x z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))

private theorem rhLower_neg_mul_self (p : ℂ) : rhLower (-p) * rhLower p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhLower]

private theorem rhOriginFactor_trace_jump_first {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ rhRay 0) :
    ∃ m p : RHMatrix, rhTrace (rhOriginFactor a x) 0 ξ false m ∧
      rhTrace (rhOriginFactor a x) 0 ξ true p ∧ p = m * rhJump a 0 := by
  have hslit : ξ ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, rhMem_ray_ne_zero hξ⟩
    rw [rhArg_of_mem_ray hξ]
    simp only [rhRayAngle, Matrix.cons_val_zero]
    linarith [Real.pi_pos]
  have hc := ((analyticOnNhd_rhOriginCauchy ha hx) ξ hslit).continuousAt.tendsto
  have hg := (analyticAt_rhOriginGauge (a := a) (x := x) hslit).continuousAt.tendsto
  have hn := rhOriginGauge_ne_zero (a := a) (x := x) (rhMem_ray_ne_zero hξ)
  obtain ⟨hPlus, hMinus⟩ := eventually_rhSectorFactor_first a hξ hslit
  refine ⟨_, _, tendsto_rhOriginFactor_of_parts (hc.mono_left nhdsWithin_le_nhds)
    (hg.mono_left nhdsWithin_le_nhds) hn hMinus, tendsto_rhOriginFactor_of_parts
    (hc.mono_left nhdsWithin_le_nhds) (hg.mono_left nhdsWithin_le_nhds) hn hPlus, ?_⟩
  simp only [rhJump, Matrix.cons_val_zero, mul_assoc, rhLower_neg_mul_self, mul_one]

private theorem rhOriginFactor_trace_jump_last {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ rhRay 2) :
    ∃ m p : RHMatrix, rhTrace (rhOriginFactor a x) 2 ξ false m ∧
      rhTrace (rhOriginFactor a x) 2 ξ true p ∧ p = m * rhJump a 2 := by
  have hslit : ξ ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, rhMem_ray_ne_zero hξ⟩
    rw [rhArg_of_mem_ray hξ]
    norm_num [rhRayAngle]
    linarith [Real.pi_pos]
  have hc := ((analyticOnNhd_rhOriginCauchy ha hx) ξ hslit).continuousAt.tendsto
  have hg := (analyticAt_rhOriginGauge (a := a) (x := x) hslit).continuousAt.tendsto
  have hn := rhOriginGauge_ne_zero (a := a) (x := x) (rhMem_ray_ne_zero hξ)
  obtain ⟨hPlus, hMinus⟩ := eventually_rhSectorFactor_last a hξ hslit
  refine ⟨_, _, tendsto_rhOriginFactor_of_parts (hc.mono_left nhdsWithin_le_nhds)
    (hg.mono_left nhdsWithin_le_nhds) hn hMinus, tendsto_rhOriginFactor_of_parts
    (hc.mono_left nhdsWithin_le_nhds) (hg.mono_left nhdsWithin_le_nhds) hn hPlus, ?_⟩
  simp [rhJump]

/-- The origin factor has the right jumps of RHP 2.1 on all three inward-oriented rays. -/
theorem rhOriginFactor_trace_jump {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    (j : Fin 3) {ξ : ℂ} (hξ : ξ ∈ rhRay j) :
    ∃ m p : RHMatrix, rhTrace (rhOriginFactor a x) j ξ false m ∧
      rhTrace (rhOriginFactor a x) j ξ true p ∧ p = m * rhJump a j := by
  fin_cases j
  · exact rhOriginFactor_trace_jump_first ha hx hξ
  · obtain ⟨r, hr, rfl⟩ := hξ
    simpa [rhRayDir_middle] using rhOriginFactor_trace_jump_middle ha hx hr
  · exact rhOriginFactor_trace_jump_last ha hx hξ

private theorem arg_ne_of_mem_rhDomain {ξ : ℂ} (hξ : ξ ∈ rhDomain) (j : Fin 3) :
    ξ.arg ≠ rhRayAngle j := by
  intro he
  apply hξ.2 j
  refine ⟨‖ξ‖, norm_pos_iff.mpr hξ.1, ?_⟩
  rw [rhRayDir, ← he, Complex.norm_mul_exp_arg_mul_I]

theorem slit_of_mem_rhDomain {ξ : ℂ} (hξ : ξ ∈ rhDomain) : ξ ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff_arg.mpr ⟨by simpa [rhRayAngle] using arg_ne_of_mem_rhDomain hξ 1, hξ.1⟩

private theorem eventually_lt_arg_iff {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane)
    {c : ℝ} (hc : ξ.arg ≠ c) : ∀ᶠ z in 𝓝 ξ, (c < z.arg ↔ c < ξ.arg) := by
  have harg := (Complex.continuousAt_arg hξ).tendsto
  rcases lt_or_gt_of_ne hc with h | h
  · filter_upwards [harg.eventually (gt_mem_nhds h)] with z hz
    exact iff_of_false hz.not_gt h.not_gt
  · filter_upwards [harg.eventually (lt_mem_nhds h)] with z hz
    exact iff_of_true hz h

private theorem eventually_arg_lt_iff {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane)
    {c : ℝ} (hc : ξ.arg ≠ c) : ∀ᶠ z in 𝓝 ξ, (z.arg < c ↔ ξ.arg < c) := by
  have harg := (Complex.continuousAt_arg hξ).tendsto
  rcases lt_or_gt_of_ne hc with h | h
  · filter_upwards [harg.eventually (gt_mem_nhds h)] with z hz
    exact iff_of_true hz h
  · filter_upwards [harg.eventually (lt_mem_nhds h)] with z hz
    exact iff_of_false hz.not_gt h.not_gt

theorem analyticAt_rhSectorFactor (a : ℝ) {ξ : ℂ} (hξ : ξ ∈ rhDomain) :
    AnalyticAt ℂ (rhSectorFactor a) ξ := by
  have hu : ξ.arg ≠ 2 * Real.pi / 3 := by simpa [rhRayAngle] using arg_ne_of_mem_rhDomain hξ 0
  have hl : ξ.arg ≠ -2 * Real.pi / 3 := by simpa [rhRayAngle] using arg_ne_of_mem_rhDomain hξ 2
  refine (analyticAt_const (v := rhSectorFactor a ξ)).congr ?_
  filter_upwards [eventually_lt_arg_iff (slit_of_mem_rhDomain hξ) hu,
    eventually_arg_lt_iff (slit_of_mem_rhDomain hξ) hl] with z hU hL
  simp only [rhSectorFactor, hU, hL]

theorem analyticAt_rhUpper_comp {f : ℂ → ℂ} {ξ : ℂ} (hf : AnalyticAt ℂ f ξ) :
    AnalyticAt ℂ (fun z => rhUpper (f z)) ξ := by
  have he : (fun z => rhUpper (f z)) =
      fun z => (1 : RHMatrix) + f z • Matrix.single 0 1 (1 : ℂ) := by
    funext z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhUpper]
  rw [he]
  exact analyticAt_const.add (hf.smul analyticAt_const)

theorem analyticAt_rhDiagonal_comp {f g : ℂ → ℂ} {ξ : ℂ} (hf : AnalyticAt ℂ f ξ)
    (hg : AnalyticAt ℂ g ξ) : AnalyticAt ℂ (fun z => rhDiagonal (f z) (g z)) ξ := by
  have he : (fun z => rhDiagonal (f z) (g z)) =
      fun z => f z • Matrix.single 0 0 (1 : ℂ) + g z • (Matrix.single 1 1 (1 : ℂ) : RHMatrix) := by
    funext z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  rw [he]
  exact (hf.smul analyticAt_const).add (hg.smul analyticAt_const)

/-- The origin factor is holomorphic on the complement of the three rays and the origin. -/
theorem analyticOnNhd_rhOriginFactor {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) :
    AnalyticOnNhd ℂ (rhOriginFactor a x) rhDomain := by
  intro ξ hξ
  have hslit := slit_of_mem_rhDomain hξ
  have hu := analyticAt_rhUpper_comp (analyticOnNhd_rhOriginCauchy ha hx ξ hslit)
  have hG := analyticAt_rhOriginGauge (a := a) (x := x) hslit
  have hD := analyticAt_rhDiagonal_comp hG (hG.inv (rhOriginGauge_ne_zero hξ.1))
  exact ((hu.mul hD).mul (analyticAt_rhSectorFactor a hξ)).congr
    (Eventually.of_forall fun z => (rhOriginFactor_eq_gauge a x z).symm)

/-- Multiplying the origin factor on the left by a continuous prefactor preserves its right jump. -/
theorem rhOriginFactor_mul_left_trace_jump {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {A : ℂ → RHMatrix} {j : Fin 3} {ξ : ℂ} (hA : ContinuousAt A ξ) (hξ : ξ ∈ rhRay j) :
    ∃ m p : RHMatrix, rhTrace (fun z => A z * rhOriginFactor a x z) j ξ false m ∧
      rhTrace (fun z => A z * rhOriginFactor a x z) j ξ true p ∧ p = m * rhJump a j := by
  obtain ⟨m, p, hm, hp, he⟩ := rhOriginFactor_trace_jump ha hx j hξ
  exact ⟨A ξ * m, A ξ * p, (hA.tendsto.mono_left nhdsWithin_le_nhds).mul hm,
    (hA.tendsto.mono_left nhdsWithin_le_nhds).mul hp, by rw [he, mul_assoc]⟩

end

end PainleveOrthogonalSymplectic
