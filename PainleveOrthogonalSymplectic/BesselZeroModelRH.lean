module

public import PainleveOrthogonalSymplectic.RHMatchingIntegerCircle
public import PainleveOrthogonalSymplectic.RHOriginJump
import all PainleveOrthogonalSymplectic.RHMatchingIntegerCircle
import all PainleveOrthogonalSymplectic.RHOriginJump
import all PainleveOrthogonalSymplectic.RHModelVanishing
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! Holomorphy and the exact refined zero-time origin condition for the
actual all-shape Bessel matrix. All full ray jumps are proved. The final
adapter takes only the uniform expansion (34), which is not asserted here. -/

open Filter Set
open scoped Classical Topology Matrix Matrix.Norms.Operator
open private sine_ne_zero_of_not_integer from PainleveOrthogonalSymplectic.RHMatchingIntegerCircle
open private continuous_rhUpper continuous_rhDiagonalPair nhdsWithin_rhSide_middle_upper
  nhdsWithin_rhSide_middle_lower from PainleveOrthogonalSymplectic.RHOriginJump
open private rhSide_middle_nhds from PainleveOrthogonalSymplectic.RHModelVanishing

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The explicit Bessel matrix, with the same zero extension as `ModelRH`. -/
def besselZeroModel (a : ℝ) (ξ : ℂ) : RHMatrix :=
  if ξ ∈ rhDomain then besselThetaModel a ξ else 0

theorem analyticOnNhd_besselThetaNoninteger {a : ℝ}
    (hSin : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) :
    AnalyticOnNhd ℂ (besselThetaNoninteger a) rhDomain := by
  intro ξ hξ
  have hs := slit_of_mem_rhDomain hξ
  have hD := analyticAt_rhDiagonal_comp
    (analyticAt_id.cpow analyticAt_const hs : AnalyticAt ℂ (fun z : ℂ => z ^ ((a : ℂ) / 2)) ξ)
    (analyticAt_id.cpow analyticAt_const hs : AnalyticAt ℂ (fun z : ℂ => z ^ (-(a : ℂ) / 2)) ξ)
  have h := (((analyticAt_besselThetaRegular a ξ).mul hD).mul
    (analyticAt_const (v := rhUpper (-besselMatchingCoeff (a : ℂ))))).mul
      (analyticAt_rhSectorFactor a hξ)
  apply h.congr
  filter_upwards [isOpen_rhDomain.mem_nhds hξ] with z hz
  exact (besselThetaNoninteger_eq_regular_mul a hz.1 hSin).symm

theorem analyticOnNhd_besselThetaInteger (m : ℕ) :
    AnalyticOnNhd ℂ (besselThetaInteger m) rhDomain := by
  intro ξ hξ
  have hs := slit_of_mem_rhDomain hξ
  have hD := analyticAt_rhDiagonal_comp
    (analyticAt_id.cpow analyticAt_const hs : AnalyticAt ℂ (fun z : ℂ => z ^ ((m : ℂ) / 2)) ξ)
    (analyticAt_id.cpow analyticAt_const hs : AnalyticAt ℂ (fun z : ℂ => z ^ (-(m : ℂ) / 2)) ξ)
  have hShear : AnalyticAt ℂ (besselIntegerSpectralShear m) ξ :=
    analyticAt_const.fun_mul (analyticAt_clog hs)
  have h := (((analyticAt_besselThetaIntegerRegular m ξ).mul hD).mul
    (analyticAt_rhUpper_comp hShear)).mul (analyticAt_rhSectorFactor (m : ℝ) hξ)
  apply h.congr
  filter_upwards [isOpen_rhDomain.mem_nhds hξ] with z hz
  exact (besselThetaInteger_eq_regular_mul m hz.1).symm

/-- Holomorphy of the actual Bessel matrix for every real shape above -1,
including nonnegative integer orders. -/
theorem analyticOnNhd_besselThetaModel {a : ℝ} (ha : -1 < a) :
    AnalyticOnNhd ℂ (besselThetaModel a) rhDomain := by
  by_cases hn : isNonnegativeInteger a
  · obtain ⟨m, rfl⟩ := hn
    rw [besselThetaModel_natCast]
    exact analyticOnNhd_besselThetaInteger m
  · have heq : besselThetaModel a = besselThetaNoninteger a := by
      funext z
      exact dite_eq_right hn
    rw [heq]
    exact analyticOnNhd_besselThetaNoninteger (sine_ne_zero_of_not_integer ha hn)

theorem analyticOnNhd_besselZeroModel {a : ℝ} (ha : -1 < a) :
    AnalyticOnNhd ℂ (besselZeroModel a) rhDomain := by
  intro ξ hξ
  apply (analyticOnNhd_besselThetaModel ha ξ hξ).congr
  filter_upwards [isOpen_rhDomain.mem_nhds hξ] with z hz
  exact (show besselZeroModel a z = besselThetaModel a z from ite_eq_left hz).symm

/-- Exact origin data, including the determinant-one analytic prefactor,
with the explicit local radius 1. -/
theorem besselZeroModel_origin {a : ℝ} (ha : -1 < a) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧
      ∀ ξ ∈ rhDomain ∩ Metric.ball 0 1,
        besselZeroModel a ξ = A ξ * rhOriginFactor a 0 ξ := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  refine ⟨A, hA, hdet, fun ξ hξ => ?_⟩
  rw [besselZeroModel, ite_eq_left hξ.1]
  exact he ⟨hξ.2, slit_of_mem_rhDomain hξ.1⟩

/-- All three ordinary full ray jumps hold in the origin disk. -/
theorem besselZeroModel_local_jumps {a : ℝ} (ha : -1 < a)
    (j : Fin 3) {ξ : ℂ} (hξ : ξ ∈ rhRay j) (hBall : ξ ∈ Metric.ball 0 1) :
    ∃ m p : RHMatrix, rhTrace (besselZeroModel a) j ξ false m ∧
      rhTrace (besselZeroModel a) j ξ true p ∧ p = m * rhJump a j := by
  obtain ⟨A, hA, _, he⟩ := besselZeroModel_origin ha
  obtain ⟨m, p, hm, hp, hJump⟩ := rhOriginFactor_mul_left_trace_jump ha (le_refl (0 : ℝ))
    (hA ξ hBall).continuousAt hξ
  have hEq (b : Bool) : (fun z => A z * rhOriginFactor a 0 z) =ᶠ[𝓝[rhSide j ξ b] ξ]
      besselZeroModel a := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hBall)] with z hz hb
    exact (he z ⟨hz.1, hb⟩).symm
  exact ⟨m, p, hm.congr' (hEq false), hp.congr' (hEq true), hJump⟩

/-- The sector-free Bessel core; the quotient is an actual inverse because
the triangular sector factor has determinant one. -/
def besselUnsectorCore (a : ℝ) (ξ : ℂ) : RHMatrix :=
  rhQuotient (besselThetaModel a ξ) (rhSectorFactor a ξ)

private theorem analytic_unsector_of_formula {a : ℝ} {Θ A : ℂ → RHMatrix} {f : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A Complex.slitPlane) (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (he : ∀ z ∈ Complex.slitPlane, Θ z = A z *
      rhDiagonal (z ^ ((a : ℂ) / 2)) (z ^ (-(a : ℂ) / 2)) * rhUpper (f z) * rhSectorFactor a z) :
    AnalyticOnNhd ℂ (fun z => rhQuotient (Θ z) (rhSectorFactor a z)) Complex.slitPlane := by
  intro ξ hξ
  have hD := analyticAt_rhDiagonal_comp
    (analyticAt_id.cpow analyticAt_const hξ : AnalyticAt ℂ (fun z : ℂ => z ^ ((a : ℂ) / 2)) ξ)
    (analyticAt_id.cpow analyticAt_const hξ : AnalyticAt ℂ (fun z : ℂ => z ^ (-(a : ℂ) / 2)) ξ)
  apply (((hA ξ hξ).mul hD).mul (analyticAt_rhUpper_comp (hf ξ hξ))).congr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hξ] with z hz
  rw [rhQuotient, he z hz]
  simp only [mul_assoc, Matrix.mul_adjugate, det_rhSectorFactor, one_smul, mul_one,
    Pi.mul_apply, id_eq]

/-- The explicit sector-free core is holomorphic on the whole principal
slit plane, including the two lateral rays. -/
theorem analyticOnNhd_besselUnsectorCore {a : ℝ} (ha : -1 < a) :
    AnalyticOnNhd ℂ (besselUnsectorCore a) Complex.slitPlane := by
  by_cases hn : isNonnegativeInteger a
  · obtain ⟨m, rfl⟩ := hn
    have hEq : besselUnsectorCore (m : ℝ) = fun z =>
        rhQuotient (besselThetaInteger m z) (rhSectorFactor (m : ℝ) z) := by
      funext z
      rw [besselUnsectorCore, besselThetaModel_natCast]
    rw [hEq]
    exact analytic_unsector_of_formula
      (fun z _ => analyticAt_besselThetaIntegerRegular m z)
      (fun z hz => analyticAt_const.fun_mul (analyticAt_clog hz))
      (fun z hz => besselThetaInteger_eq_regular_mul m (Complex.slitPlane_ne_zero hz))
  · have hEq : besselThetaModel a = besselThetaNoninteger a := by funext z; exact dite_eq_right hn
    have hCore : besselUnsectorCore a = fun z =>
        rhQuotient (besselThetaNoninteger a z) (rhSectorFactor a z) := by
      funext z
      rw [besselUnsectorCore, hEq]
    rw [hCore]
    exact analytic_unsector_of_formula (fun z _ => analyticAt_besselThetaRegular a z)
      (fun _ _ => analyticAt_const)
      (fun z hz => besselThetaNoninteger_eq_regular_mul a (Complex.slitPlane_ne_zero hz)
        (sine_ne_zero_of_not_integer ha hn))

private theorem lateral_ray_slit {j : Fin 3} (hj : j ≠ 1) {ξ : ℂ} (hξ : ξ ∈ rhRay j) :
    ξ ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, ?_⟩
  · rw [rhRay_arg hξ]
    fin_cases j <;> simp [rhRayAngle] at hj ⊢ <;> linarith [Real.pi_pos]
  · obtain ⟨r, hr, rfl⟩ := hξ
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

private theorem bessel_model_trace_of_sector {a : ℝ} {j : Fin 3} {ξ : ℂ} {b : Bool}
    {S : RHMatrix} (ha : -1 < a) (hξ : ξ ∈ Complex.slitPlane)
    (hS : rhSectorFactor a =ᶠ[𝓝[rhSide j ξ b] ξ] fun _ => S) :
    rhTrace (besselZeroModel a) j ξ b (besselUnsectorCore a ξ * S) := by
  have hCore := (analyticOnNhd_besselUnsectorCore ha ξ hξ).continuousAt.tendsto.mono_left
    (show 𝓝[rhSide j ξ b] ξ ≤ 𝓝 ξ from nhdsWithin_le_nhds)
  apply (hCore.mul (tendsto_const_nhds.congr' hS.symm)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [besselZeroModel, ite_eq_left hz.1]
  exact rhQuotient_reconstruct _ _ (det_rhSectorFactor a z)

/-- The two full lateral jumps hold at every point of their rays. The
negative-axis jump is already available locally from the origin factor. -/
theorem besselZeroModel_lateral_jumps {a : ℝ} (ha : -1 < a)
    (j : Fin 3) (hj : j ≠ 1) {ξ : ℂ} (hξ : ξ ∈ rhRay j) :
    ∃ m p : RHMatrix, rhTrace (besselZeroModel a) j ξ false m ∧
      rhTrace (besselZeroModel a) j ξ true p ∧ p = m * rhJump a j := by
  have hs := lateral_ray_slit hj hξ
  fin_cases j
  · obtain ⟨hPlus, hMinus⟩ := eventually_rhSectorFactor_first a hξ hs
    refine ⟨_, _, bessel_model_trace_of_sector ha hs hMinus,
      bessel_model_trace_of_sector ha hs hPlus, ?_⟩
    rw [mul_one, mul_assoc]
    have hCancel : rhLower (-rhPhase a) * rhJump a (0 : Fin 3) = 1 := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [rhLower, rhJump, Matrix.mul_apply, Fin.sum_univ_two]
    change besselUnsectorCore a ξ = besselUnsectorCore a ξ *
      (rhLower (-rhPhase a) * rhJump a (0 : Fin 3))
    rw [hCancel, mul_one]
  · exact False.elim (hj rfl)
  · obtain ⟨hPlus, hMinus⟩ := eventually_rhSectorFactor_last a hξ hs
    refine ⟨_, _, bessel_model_trace_of_sector ha hs hMinus,
      bessel_model_trace_of_sector ha hs hPlus, ?_⟩
    rw [mul_one]
    rfl

private def middleFactorTrace (a : ℝ) (A : ℂ → RHMatrix) (c d : ℂ) (b : Bool) (u : ℂ) : RHMatrix :=
  let L := Complex.log u + (if b then (Real.pi : ℂ) * Complex.I else -(Real.pi : ℂ) * Complex.I)
  A (-u) * rhDiagonal (Complex.exp (L * ((a : ℂ) / 2)))
    (Complex.exp (L * (-(a : ℂ) / 2))) * rhUpper (c * L + d) *
    (if b then rhLower (-rhPhase a) else rhLower (rhPhase (-a)))
private theorem middleFactorTrace_analytic (a : ℝ) (A : ℂ → RHMatrix) (c d : ℂ)
    (hA : ∀ z, AnalyticAt ℂ A z) (b : Bool) :
    AnalyticOnNhd ℂ (middleFactorTrace a A c d b) Complex.slitPlane := by
  intro u hu
  have hL : AnalyticAt ℂ (fun v : ℂ => Complex.log v +
      (if b then (Real.pi : ℂ) * Complex.I else -(Real.pi : ℂ) * Complex.I)) u :=
    (analyticAt_clog hu).add analyticAt_const
  exact ((((hA (-u)).comp (f := fun v : ℂ => -v) analyticAt_id.neg).mul
    (analyticAt_rhDiagonal_comp (hL.fun_mul analyticAt_const).cexp
      (hL.fun_mul analyticAt_const).cexp)).mul
    (analyticAt_rhUpper_comp ((analyticAt_const.fun_mul hL).add analyticAt_const))).mul analyticAt_const
private theorem middleFactorTrace_limit {a : ℝ} {A : ℂ → RHMatrix} {c d : ℂ}
    (hA : ∀ z, AnalyticAt ℂ A z)
    (he : ∀ z ∈ rhDomain, besselZeroModel a z = A z *
      rhDiagonal (z ^ ((a : ℂ) / 2)) (z ^ (-(a : ℂ) / 2)) *
      rhUpper (c * Complex.log z + d) * rhSectorFactor a z)
    {r : ℝ} (hr : 0 < r) (b : Bool) :
    rhTrace (besselZeroModel a) 1 (-(r : ℂ)) b (middleFactorTrace a A c d b (r : ℂ)) := by
  let L : ℂ := (Real.log r : ℂ) +
    (if b then (Real.pi : ℂ) * Complex.I else -(Real.pi : ℂ) * Complex.I)
  have hLog : Tendsto Complex.log (𝓝[rhRealSide b] (-(r : ℂ))) (𝓝 L) := by
    cases b
    · have h := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
        (z := -(r : ℂ)) (by simpa using hr) (by simp)
      simpa [L, rhRealSide, abs_of_pos hr, sub_eq_add_neg] using h
    · have h := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (z := -(r : ℂ)) (by simpa using hr) (by simp)).mono_left
        (nhdsWithin_mono _ (show {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.im} from fun z hz => (show 0 < z.im from hz).le))
      simpa [L, rhRealSide, abs_of_pos hr] using h
  have hPow (v : ℂ) : Tendsto (fun z : ℂ => z ^ v)
      (𝓝[rhRealSide b] (-(r : ℂ))) (𝓝 (Complex.exp (L * v))) := by
    obtain ⟨hp, hm⟩ := tendsto_cpow_at_neg hr v
    cases b
    · simpa [L, rhRealSide, sub_eq_add_neg] using hm
    · simpa [L, rhRealSide] using hp
  have hS : Tendsto (rhSectorFactor a) (𝓝[rhRealSide b] (-(r : ℂ)))
      (𝓝 (if b then rhLower (-rhPhase a) else rhLower (rhPhase (-a)))) := by
    obtain ⟨hp, hm⟩ := eventually_rhSectorFactor_middle hr a
    cases b
    · exact tendsto_const_nhds.congr' hm.symm
    · exact tendsto_const_nhds.congr' hp.symm
  have hD := (continuous_rhDiagonalPair.tendsto _).comp
    ((hPow ((a : ℂ) / 2)).prodMk_nhds (hPow (-(a : ℂ) / 2)))
  have hU := (continuous_rhUpper.tendsto _).comp ((hLog.const_mul c).add_const d)
  have hT := ((((hA (-(r : ℂ))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hD).mul hU).mul hS
  have hSide : 𝓝[rhSide 1 (-(r : ℂ)) b] (-(r : ℂ)) ≤ 𝓝[rhRealSide b] (-(r : ℂ)) := by
    rw [rhSide_middle_nhds hr b]
  have hT' := hT.mono_left hSide
  have hTarget : middleFactorTrace a A c d b (r : ℂ) =
      A (-(r : ℂ)) * rhDiagonal (Complex.exp (L * ((a : ℂ) / 2)))
        (Complex.exp (L * (-(a : ℂ) / 2))) * rhUpper (c * L + d) *
        (if b then rhLower (-rhPhase a) else rhLower (rhPhase (-a))) := by
    unfold middleFactorTrace
    rw [← Complex.ofReal_log hr.le]
  change Tendsto _ _ (𝓝 (middleFactorTrace a A c d b (r : ℂ)))
  rw [hTarget]
  apply hT'.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (he z hz.1).symm
private theorem besselZero_middle_of_formula {a : ℝ} (ha : -1 < a)
    (A : ℂ → RHMatrix) (c d : ℂ) (hA : ∀ z, AnalyticAt ℂ A z)
    (he : ∀ z ∈ rhDomain, besselZeroModel a z = A z *
      rhDiagonal (z ^ ((a : ℂ) / 2)) (z ^ (-(a : ℂ) / 2)) *
      rhUpper (c * Complex.log z + d) * rhSectorFactor a z) :
    ∀ r > (0 : ℝ), ∃ m p : RHMatrix,
      rhTrace (besselZeroModel a) 1 (-(r : ℂ)) false m ∧
      rhTrace (besselZeroModel a) 1 (-(r : ℂ)) true p ∧ p = m * rhJump a 1 := by
  let D : ℝ → RHMatrix := fun r => middleFactorTrace a A c d true (r : ℂ) -
    middleFactorTrace a A c d false (r : ℂ) * rhJump a 1
  have hD : AnalyticOnNhd ℝ D (Ioi 0) := by
    intro r hr
    have hs := Complex.ofReal_mem_slitPlane.mpr hr
    have hC : AnalyticAt ℝ (fun u : ℂ => middleFactorTrace a A c d true u -
        middleFactorTrace a A c d false u * rhJump a 1) (r : ℂ) :=
      ((middleFactorTrace_analytic a A c d hA true r hs).sub
        ((middleFactorTrace_analytic a A c d hA false r hs).mul analyticAt_const)).restrictScalars
    exact hC.comp (f := fun t : ℝ => (t : ℂ)) (Complex.ofRealCLM.analyticAt r)
  have hNear (r : ℝ) (hr : r ∈ Ioo 0 1) : D r = 0 := by
    have hRay : -(r : ℂ) ∈ rhRay 1 := ⟨r, hr.1, by rw [rhRayDir_middle]; ring⟩
    obtain ⟨m, p, hm, hp, hJump⟩ := besselZeroModel_local_jumps ha 1 hRay (by
      simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hr.1] using hr.2)
    have hBot (b : Bool) : (𝓝[rhSide 1 (-(r : ℂ)) b] (-(r : ℂ))).NeBot := by
      rw [rhSide_middle_nhds hr.1 b]
      cases b
      · simpa only [rhRealSide, Bool.false_eq_true, ite_false, Complex.ofReal_neg] using nhdsWithin_lower_real_neBot (-r)
      · simpa only [rhRealSide, ite_true, Complex.ofReal_neg] using nhdsWithin_upper_real_neBot (-r)
    let : (𝓝[rhSide 1 (-(r : ℂ)) false] (-(r : ℂ))).NeBot := hBot false
    let : (𝓝[rhSide 1 (-(r : ℂ)) true] (-(r : ℂ))).NeBot := hBot true
    have hmEq := tendsto_nhds_unique hm (middleFactorTrace_limit hA he hr.1 false)
    have hpEq := tendsto_nhds_unique hp (middleFactorTrace_limit hA he hr.1 true)
    exact sub_eq_zero.mpr (hpEq.symm.trans (hJump.trans (congrArg (· * rhJump a 1) hmEq)))
  have hEq : D =ᶠ[𝓝 (1 / 2 : ℝ)] 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    exact hNear r hr
  have hAll := hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
    (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) hEq
  intro r hr
  exact ⟨_, _, middleFactorTrace_limit hA he hr false, middleFactorTrace_limit hA he hr true,
    sub_eq_zero.mp (hAll hr)⟩
theorem besselZeroModel_middle_jumps {a : ℝ} (ha : -1 < a) (r : ℝ) (hr : 0 < r) :
    ∃ m p : RHMatrix, rhTrace (besselZeroModel a) 1 (-(r : ℂ)) false m ∧
      rhTrace (besselZeroModel a) 1 (-(r : ℂ)) true p ∧ p = m * rhJump a 1 := by
  by_cases hn : isNonnegativeInteger a
  · obtain ⟨m, rfl⟩ := hn
    apply besselZero_middle_of_formula ha (besselThetaIntegerRegular m)
      (besselIntegerLogCoeff m / 2) 0 (analyticAt_besselThetaIntegerRegular m) ?_ r hr
    intro z hz
    rw [besselZeroModel, ite_eq_left hz, besselThetaModel_natCast,
      besselThetaInteger_eq_regular_mul m hz.1]
    simp only [Complex.ofReal_natCast, add_zero, besselIntegerSpectralShear]
  · have hEq : besselThetaModel a = besselThetaNoninteger a := by funext z; exact dite_eq_right hn
    apply besselZero_middle_of_formula ha (besselThetaRegular a) 0 (-besselMatchingCoeff (a : ℂ))
      (analyticAt_besselThetaRegular a) ?_ r hr
    intro z hz
    rw [besselZeroModel, ite_eq_left hz, hEq,
      besselThetaNoninteger_eq_regular_mul a hz.1]
    · simp only [zero_mul, zero_add]
    · exact sine_ne_zero_of_not_integer ha hn

theorem besselZeroModel_jumps {a : ℝ} (ha : -1 < a)
    (j : Fin 3) {ξ : ℂ} (hξ : ξ ∈ rhRay j) :
    ∃ m p : RHMatrix, rhTrace (besselZeroModel a) j ξ false m ∧
      rhTrace (besselZeroModel a) j ξ true p ∧ p = m * rhJump a j := by
  by_cases hj : j = 1
  · subst j
    obtain ⟨r, hr, hEq⟩ := hξ
    have hξEq : ξ = -(r : ℂ) := by simpa [rhRayDir_middle] using hEq
    rw [hξEq]
    exact besselZeroModel_middle_jumps ha r hr
  · exact besselZeroModel_lateral_jumps ha j hj hξ

/-- The actual zero-time Bessel model satisfies the refined RHP once the
uniform expansion (34) is supplied. That expansion is the only premise
beyond the admissible shape and the explicit coefficient. -/
theorem besselZeroModel_modelRH_of_expansion {a : ℝ} (ha : -1 < a) (C₀ : RHMatrix)
    (hInfinity : ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ ξ ∈ rhDomain, R ≤ ‖ξ‖ →
      ‖besselThetaModel a ξ * rhInfinityNormalizer ξ - 1 - ξ⁻¹ • C₀‖ ≤ C / ‖ξ‖ ^ 2) :
    ModelRH a 0 (besselZeroModel a) C₀ := by
  refine ⟨analyticOnNhd_besselZeroModel ha, ?_, fun j ξ hξ => besselZeroModel_jumps ha j hξ,
    ?_, ?_⟩
  · intro ξ hξ
    exact ite_eq_right hξ
  · obtain ⟨R, C, hR, hC, hb⟩ := hInfinity
    exact ⟨R, C, hR, hC, fun ξ hξ hn => by
      rw [besselZeroModel, ite_eq_left hξ]
      exact hb ξ hξ hn⟩
  · obtain ⟨A, hA, hdet, he⟩ := besselZeroModel_origin ha
    exact ⟨1, A, zero_lt_one, hA, hdet, he⟩

/-- The coefficient of `ξ⁻¹` before the explicit right factors in (34). -/
def besselZeroFirstCoefficient (a : ℝ) : RHMatrix :=
  let p := 4 * (a : ℂ) ^ 2
  ((p - 1) / 128) • !![p - 9, 16 * Complex.I;
    (Complex.I / 12) * (p - 9) * (p - 13), 9 - p]

/-- The exact uniform large-argument input for the explicit Bessel matrix. -/
def BesselZeroUniformExpansion (a : ℝ) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z ∈ rhDomain, R ≤ ‖z‖ →
    ‖besselThetaModel a z * rhInfinityNormalizer z - 1 - z⁻¹ • besselZeroFirstCoefficient a‖ ≤ C / ‖z‖ ^ 2

/-- The Bessel coefficient cancels the explicit shape term of (10). -/
theorem besselZeroFirstCoefficient_sigma_cancel (a : ℝ) :
    -(Complex.I / 2) * besselZeroFirstCoefficient a 0 1 + (1 - 4 * (a : ℂ) ^ 2) / 16 = 0 := by
  change -(Complex.I / 2) * (((4 * (a : ℂ) ^ 2 - 1) / 128) * (16 * Complex.I)) +
    (1 - 4 * (a : ℂ) ^ 2) / 16 = 0
  calc
    _ = ((1 - 4 * (a : ℂ) ^ 2) / 16) * (Complex.I * Complex.I + 1) := by ring
    _ = 0 := by rw [Complex.I_mul_I, neg_add_cancel, mul_zero]

end PainleveOrthogonalSymplectic
