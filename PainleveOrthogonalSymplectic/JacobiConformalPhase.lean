module

public import PainleveOrthogonalSymplectic.JacobiHardEdgePhase
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! The holomorphic endpoint coordinate in (98), including the complex remainder in (99). -/

open Filter Set
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The entire function `cosh (sqrt ξ)`, defined without choosing a square-root branch. -/
def jacobiCoshRoot (ξ : ℂ) : ℂ := ∑' n : ℕ, ξ ^ n / ((2 * n).factorial : ℂ)

private theorem summable_jacobiCoshRoot_majorant {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun n : ℕ => R ^ n / ((2 * n).factorial : ℝ)) := by
  have h := (Real.hasSum_cosh (Real.sqrt R)).summable
  simpa only [pow_mul, Real.sq_sqrt hR] using h

theorem differentiable_jacobiCoshRoot : Differentiable ℂ jacobiCoshRoot := by
  intro ξ
  let R := ‖ξ‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsum := summable_jacobiCoshRoot_majorant hR
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n (w : ℂ) => w ^ n / ((2*n).factorial : ℂ)) hsum
    (fun n => ((differentiable_id.pow n).div_const _).differentiableOn)
    (Metric.isOpen_ball : IsOpen (Metric.ball ξ 1)) ?_
  · exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  · intro n w hw
    have hwR : ‖w‖ ≤ R := by
      have htriangle : ‖w‖ ≤ ‖ξ‖ + ‖w - ξ‖ := by
        simpa only [norm_sub_rev] using norm_le_norm_add_norm_sub ξ w
      have hw' : ‖w - ξ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      dsimp [R]
      linarith
    simpa only [norm_div, norm_pow, Complex.norm_natCast] using
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hwR n)
        (Nat.cast_nonneg (α := ℝ) _)

theorem analyticAt_jacobiCoshRoot (ξ : ℂ) : AnalyticAt ℂ jacobiCoshRoot ξ :=
  differentiable_jacobiCoshRoot.analyticAt ξ

theorem jacobiCoshRoot_sq (s : ℂ) : jacobiCoshRoot (s ^ 2) = Complex.cosh s := by
  simp only [jacobiCoshRoot, ← pow_mul]
  exact (Complex.cosh_eq_tsum s).symm

@[simp] theorem jacobiCoshRoot_zero : jacobiCoshRoot 0 = 1 := by
  rw [jacobiCoshRoot, tsum_eq_single 0]
  · norm_num
  · intro n hn
    simp [hn]

theorem deriv_jacobiCoshRoot_zero : deriv jacobiCoshRoot 0 = 1 / 2 := by
  have hsum := summable_jacobiCoshRoot_majorant (show (0 : ℝ) ≤ 1 by norm_num)
  have hd := Complex.hasSum_deriv_of_summable_norm
    (F := fun n (w : ℂ) => w ^ n / ((2*n).factorial : ℂ)) hsum
    (fun n => ((differentiable_id.pow n).div_const _).differentiableOn)
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) 1)) ?_
    (Metric.mem_ball_self zero_lt_one)
  · change HasSum _ (deriv jacobiCoshRoot 0) at hd
    have heq : (fun n : ℕ => deriv (fun z : ℂ => z ^ n / ((2*n).factorial : ℂ)) 0) =
        fun n => if n = 1 then (1 / 2 : ℂ) else 0 := by
      funext n
      rw [deriv_div_const, deriv_pow_field]
      rcases n with _ | n
      · norm_num
      rcases n with _ | n
      · norm_num
      · simp
    rw [heq] at hd
    exact hd.unique (hasSum_ite_eq 1 (1 / 2 : ℂ))
  · intro n w hw
    have hw' : ‖w‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    simpa only [norm_div, norm_pow, Complex.norm_natCast, one_pow] using
      div_le_div_of_nonneg_right (pow_le_one₀ (n := n) (norm_nonneg w) hw')
        (Nat.cast_nonneg (α := ℝ) _)

/-- The entire inverse relation for the squared logarithmic phase. -/
def jacobiPhaseInverse (ξ : ℂ) : ℂ := (1 - jacobiCoshRoot ξ) / 2

theorem analyticAt_jacobiPhaseInverse (ξ : ℂ) : AnalyticAt ℂ jacobiPhaseInverse ξ := by
  unfold jacobiPhaseInverse
  exact (analyticAt_const.sub (analyticAt_jacobiCoshRoot ξ)).div analyticAt_const (by norm_num)

@[simp] theorem jacobiPhaseInverse_zero : jacobiPhaseInverse 0 = 0 := by
  simp [jacobiPhaseInverse]

theorem hasDerivAt_jacobiPhaseInverse_zero :
    HasDerivAt jacobiPhaseInverse (-1 / 4) 0 := by
  change HasDerivAt (fun x : ℂ => (1 - jacobiCoshRoot x) / 2) (-1/4) 0
  convert ((hasDerivAt_const (0 : ℂ) 1).sub
    (differentiable_jacobiCoshRoot 0).hasDerivAt).div_const 2 using 1
  norm_num [deriv_jacobiCoshRoot_zero]

theorem jacobiPhaseInverse_deriv_ne : deriv jacobiPhaseInverse 0 ≠ 0 := by
  rw [hasDerivAt_jacobiPhaseInverse_zero.deriv]
  norm_num

/-- The holomorphic germ of the Jacobi endpoint coordinate. Its defining inverse is branch free. -/
def jacobiConformalPhase : ℂ → ℂ :=
  (analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.localInverse _ _ _
    jacobiPhaseInverse_deriv_ne

theorem analyticAt_jacobiConformalPhase : AnalyticAt ℂ jacobiConformalPhase 0 := by
  simpa only [jacobiConformalPhase, jacobiPhaseInverse_zero] using
    (analyticAt_jacobiPhaseInverse 0).analyticAt_localInverse jacobiPhaseInverse_deriv_ne

@[simp] theorem jacobiConformalPhase_zero : jacobiConformalPhase 0 = 0 := by
  have h := Filter.Eventually.self_of_nhds
    ((analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.eventually_left_inverse
      jacobiPhaseInverse_deriv_ne)
  simpa only [jacobiConformalPhase, jacobiPhaseInverse_zero] using h

theorem hasDerivAt_jacobiConformalPhase_zero : HasDerivAt jacobiConformalPhase (-4) 0 := by
  have h := ((analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.to_localInverse
    jacobiPhaseInverse_deriv_ne).hasDerivAt
  simpa only [jacobiConformalPhase, jacobiPhaseInverse_zero, hasDerivAt_jacobiPhaseInverse_zero.deriv,
    show ((-1 / 4 : ℂ)⁻¹) = -4 by norm_num] using h

theorem jacobiPhaseInverse_conformalPhase :
    ∀ᶠ z in 𝓝 (0 : ℂ), jacobiPhaseInverse (jacobiConformalPhase z) = z := by
  simpa only [jacobiConformalPhase, jacobiPhaseInverse_zero] using
    (analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.eventually_right_inverse
      jacobiPhaseInverse_deriv_ne

/-- The standard branch `φ(z)=2z−1+2√z√(z−1)` of (98). -/
def jacobiPhi (z : ℂ) : ℂ := 2*z - 1 + 2 * Complex.sqrt z * Complex.sqrt (z-1)

@[simp] theorem jacobiPhi_zero : jacobiPhi 0 = -1 := by simp [jacobiPhi]

/-- The principal-log formula in (98), with `φ(0)=-1`. -/
def jacobiLogPhase (z : ℂ) : ℂ := (Complex.log (jacobiPhi z / jacobiPhi 0)) ^ 2

private theorem jacobi_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simp [Complex.sqrt]

theorem jacobiPhi_ne_zero (z : ℂ) : jacobiPhi z ≠ 0 := by
  have hroot : (Complex.sqrt z * Complex.sqrt (z-1)) ^ 2 = z*(z-1) := by
    rw [mul_pow, jacobi_sqrt_sq, jacobi_sqrt_sq]
  have hprod : jacobiPhi z * (2*z-1-2*Complex.sqrt z*Complex.sqrt (z-1)) = 1 := by
    unfold jacobiPhi
    linear_combination -4 * hroot
  intro h
  rw [h, zero_mul] at hprod
  norm_num at hprod

theorem jacobiPhaseInverse_logPhase (z : ℂ) :
    jacobiPhaseInverse (jacobiLogPhase z) = z := by
  have hroot : (Complex.sqrt z * Complex.sqrt (z-1)) ^ 2 = z*(z-1) := by
    rw [mul_pow, jacobi_sqrt_sq, jacobi_sqrt_sq]
  have hp : jacobiPhi z / jacobiPhi 0 ≠ 0 := div_ne_zero (jacobiPhi_ne_zero z) (by simp)
  have hinv : (jacobiPhi z / jacobiPhi 0)⁻¹ =
      1-2*z+2*Complex.sqrt z*Complex.sqrt (z-1) := by
    apply inv_eq_of_mul_eq_one_left
    simp only [jacobiPhi_zero]
    simp only [div_neg, div_one, jacobiPhi]
    linear_combination -4 * hroot
  rw [jacobiPhaseInverse, jacobiLogPhase, jacobiCoshRoot_sq, Complex.cosh,
    Complex.exp_log hp, Complex.exp_neg, Complex.exp_log hp, hinv]
  simp only [jacobiPhi_zero]
  simp only [div_neg, div_one, jacobiPhi]
  ring

private theorem norm_jacobi_sqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  simpa only [Complex.sqrt, Real.sqrt_eq_rpow, Nat.cast_ofNat, one_div] using
    Complex.norm_cpow_inv_nat z 2

theorem tendsto_jacobiPhi_zero : Tendsto jacobiPhi (𝓝 (0 : ℂ)) (𝓝 (-1)) := by
  have hroot : Tendsto (fun z : ℂ => Complex.sqrt z * Complex.sqrt (z-1))
      (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_mul, norm_jacobi_sqrt]
    have hc : Continuous (fun z : ℂ => ‖z-1‖) := by fun_prop
    simpa only [norm_zero, Real.sqrt_zero, zero_mul] using
      (((continuous_norm.tendsto (0 : ℂ)).sqrt).mul ((hc.tendsto 0).sqrt))
  have hlin : Tendsto (fun z : ℂ => 2*z-1) (𝓝 0) (𝓝 (-1)) := by
    convert (show Continuous (fun z : ℂ => 2*z-1) by fun_prop).tendsto 0 using 1
    norm_num
  change Tendsto (fun z : ℂ => 2*z-1+2*Complex.sqrt z*Complex.sqrt (z-1)) _ _
  simpa only [mul_assoc, mul_zero, add_zero] using hlin.add (hroot.const_mul 2)

theorem tendsto_jacobiLogPhase_zero : Tendsto jacobiLogPhase (𝓝 (0 : ℂ)) (𝓝 0) := by
  have hp : Tendsto (fun z : ℂ => jacobiPhi z / jacobiPhi 0) (𝓝 0) (𝓝 1) := by
    convert tendsto_jacobiPhi_zero.div_const (jacobiPhi 0) using 1
    simp
  have hl := hp.clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)
  change Tendsto (fun z => (Complex.log (jacobiPhi z / jacobiPhi 0))^2) _ _
  simpa only [Complex.log_one, zero_pow two_ne_zero] using hl.pow 2

/-- The explicit branch (98) agrees with a holomorphic germ on a full complex neighbourhood of 0. -/
theorem jacobiConformalPhase_eq_logPhase :
    ∀ᶠ z in 𝓝 (0 : ℂ), jacobiConformalPhase z = jacobiLogPhase z := by
  have hi := (analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.eventually_left_inverse
    jacobiPhaseInverse_deriv_ne
  filter_upwards [tendsto_jacobiLogPhase_zero.eventually hi] with z hz
  simpa only [jacobiConformalPhase, jacobiPhaseInverse_logPhase] using hz

theorem analyticAt_jacobiLogPhase_zero : AnalyticAt ℂ jacobiLogPhase 0 :=
  analyticAt_jacobiConformalPhase.congr jacobiConformalPhase_eq_logPhase

theorem jacobiPhi_ratio_upperCut {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    jacobiPhi (w : ℂ) / jacobiPhi 0 =
      1 - 2*(w : ℂ) - 2*(Real.sqrt (w*(1-w)) : ℂ)*Complex.I := by
  have hwC : (0 : ℂ) ≤ (w : ℂ) := by exact_mod_cast hw.le
  have h1C : (0 : ℂ) ≤ ((1-w : ℝ) : ℂ) := by exact_mod_cast (sub_nonneg.mpr hw₁.le)
  have hs : Complex.sqrt ((w : ℂ)-1) = Complex.I * (Real.sqrt (1-w) : ℂ) := by
    rw [show (w : ℂ)-1 = -((1-w : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_neg_of_nonneg h1C, Complex.sqrt_of_nonneg h1C]
    rfl
  rw [jacobiPhi_zero]
  simp only [div_neg, div_one, jacobiPhi, Complex.sqrt_of_nonneg hwC, hs,
    Complex.ofReal_re, Real.sqrt_mul hw.le, Complex.ofReal_mul]
  ring

theorem jacobiLogPhase_upperCut {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    jacobiLogPhase (w : ℂ) = (jacobiHardEdgeCoordinate w : ℂ) := by
  rw [jacobiLogPhase, jacobiPhi_ratio_upperCut hw hw₁]
  exact (jacobiHardEdgeCoordinate_eq_log_sq hw hw₁).symm

/-- The removable normalized factor `f₀(z)/(-4z)`. -/
def jacobiConformalFactor (z : ℂ) : ℂ := dslope jacobiConformalPhase 0 z / (-4)

theorem analyticAt_jacobiConformalFactor : AnalyticAt ℂ jacobiConformalFactor 0 := by
  obtain ⟨p, hp⟩ := analyticAt_jacobiConformalPhase
  exact hp.has_fpower_series_dslope_fslope.analyticAt.div analyticAt_const (by norm_num)

@[simp] theorem jacobiConformalFactor_zero : jacobiConformalFactor 0 = 1 := by
  simp [jacobiConformalFactor, hasDerivAt_jacobiConformalPhase_zero.deriv]

theorem jacobiConformalPhase_eq_factor (z : ℂ) :
    jacobiConformalPhase z = -4*z*jacobiConformalFactor z := by
  have h := sub_smul_dslope jacobiConformalPhase 0 z
  simp only [sub_zero, jacobiConformalPhase_zero, smul_eq_mul] at h
  rw [← h, jacobiConformalFactor]
  ring

theorem jacobiConformalPhase_upperCut :
    ∀ᶠ w : ℝ in 𝓝[>] 0,
      jacobiConformalPhase (w : ℂ) = (jacobiHardEdgeCoordinate w : ℂ) := by
  have hc : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hc.eventually jacobiConformalPhase_eq_logPhase, self_mem_nhdsWithin, hsmall]
    with w heq hw hw₁
  exact heq.trans (jacobiLogPhase_upperCut hw hw₁)

theorem jacobiConformalFactor_upperCut :
    ∀ᶠ w : ℝ in 𝓝[>] 0, jacobiConformalFactor (w : ℂ) = (jacobiHardEdgeRatio w : ℂ) := by
  filter_upwards [jacobiConformalPhase_upperCut, self_mem_nhdsWithin] with w heq hw
  have hw₀ : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw)
  have h := jacobiConformalPhase_eq_factor (w : ℂ)
  rw [heq, jacobiHardEdgeCoordinate_eq_ratio hw] at h
  push_cast at h
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0) hw₀))
  exact h.symm

theorem deriv_jacobiConformalFactor_zero : deriv jacobiConformalFactor 0 = 1 / 3 := by
  have hd := analyticAt_jacobiConformalFactor.differentiableAt.hasDerivAt.comp_ofReal
  have hl := hd.tendsto_slope_zero_right
  have hl' : Tendsto (fun w : ℝ => (jacobiConformalFactor (w : ℂ)-1)/(w : ℂ))
      (𝓝[>] 0) (𝓝 (deriv jacobiConformalFactor 0)) := by
    simpa [jacobiConformalFactor_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hl
  have hr := (Complex.continuous_ofReal.tendsto (1/3 : ℝ)).comp
    tendsto_jacobiHardEdgeRatio_sub_div
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hr
  have hr' : Tendsto (fun w : ℝ => (jacobiConformalFactor (w : ℂ)-1)/(w : ℂ))
      (𝓝[>] 0) (𝓝 (1/3 : ℂ)) := by
    apply hr.congr'
    filter_upwards [jacobiConformalFactor_upperCut] with w hw
    simp only [Function.comp_apply, hw, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  exact tendsto_nhds_unique hl' hr'

/-- The literal complex version of (99): the final remainder is an analytic function times `z²`. -/
theorem jacobiConformalFactor_taylor :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), jacobiConformalFactor z = 1 + z/3 + z^2*g z := by
  obtain ⟨g, hg, heq⟩ := analyticAt_jacobiConformalFactor.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨g, hg, heq.mono ?_⟩
  intro z hz
  simpa [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_succ,
    jacobiConformalFactor_zero, deriv_jacobiConformalFactor_zero, smul_eq_mul, div_eq_mul_inv]
    using hz

theorem jacobiConformalPhase_taylor :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        jacobiConformalPhase z = -4*z*(1 + z/3 + z^2*g z) := by
  obtain ⟨g, hg, heq⟩ := jacobiConformalFactor_taylor
  exact ⟨g, hg, heq.mono fun z hz => (jacobiConformalPhase_eq_factor z).trans (by rw [hz])⟩

/-- A uniform complex norm estimate for the normalized remainder in (99). -/
theorem jacobiConformalFactor_remainder_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
      ‖jacobiConformalFactor z - 1 - z/3‖ ≤ K * ‖z‖^2 := by
  obtain ⟨g, hg, heq⟩ := jacobiConformalFactor_taylor
  refine ⟨‖g 0‖+1, by positivity, ?_⟩
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ Metric.ball (g 0) 1 :=
    hg.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [heq, hb] with z hz hbz
  have hnorm : ‖g z‖ ≤ ‖g 0‖+1 := by
    have ht : ‖g z‖ ≤ ‖g 0‖ + ‖g z-g 0‖ := by
      simpa only [norm_sub_rev] using norm_le_norm_add_norm_sub (g 0) (g z)
    have hbz' : ‖g z-g 0‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hbz
    linarith
  rw [hz, show (1+z/3+z^2*g z)-1-z/3 = z^2*g z by ring, norm_mul, norm_pow]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnorm (sq_nonneg ‖z‖)

theorem jacobiConformalFactor_isBigO :
    (fun z : ℂ => jacobiConformalFactor z - 1 - z/3) =O[𝓝 0] (fun z => z^2) := by
  obtain ⟨K, _, hK⟩ := jacobiConformalFactor_remainder_bound
  exact Asymptotics.IsBigO.of_bound K (hK.mono fun z hz => by simpa only [norm_pow] using hz)

/-- A concrete disk on which the literal logarithmic phase is holomorphic and has (99). -/
theorem exists_ball_jacobiLogPhase_expansion :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      AnalyticOnNhd ℂ jacobiLogPhase (Metric.ball 0 δ) ∧
      ∀ z : ℂ, ‖z‖ < δ →
        jacobiLogPhase z = -4*z*jacobiConformalFactor z ∧
        ‖jacobiConformalFactor z-1-z/3‖ ≤ K*‖z‖^2 := by
  obtain ⟨K, hK, hbound⟩ := jacobiConformalFactor_remainder_bound
  have h := analyticAt_jacobiLogPhase_zero.eventually_analyticAt.and
    (jacobiConformalPhase_eq_logPhase.and hbound)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, K, hδ, hK, ?_, ?_⟩
  · intro z hz
    exact (hd (by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz)).1
  · intro z hz
    have hh := hd (by simpa only [dist_eq_norm, sub_zero] using hz)
    exact ⟨hh.2.1.symm.trans (jacobiConformalPhase_eq_factor z), hh.2.2⟩

/-- The right endpoint coordinate obtained by reflection. -/
def jacobiConformalPhaseRight (z : ℂ) : ℂ := jacobiConformalPhase (1-z)

theorem analyticAt_jacobiConformalPhaseRight : AnalyticAt ℂ jacobiConformalPhaseRight 1 := by
  have hlin : AnalyticAt ℂ (fun z : ℂ => 1-z) 1 := by fun_prop
  simpa only [sub_self, jacobiConformalPhaseRight, Function.comp_apply] using!
    analyticAt_jacobiConformalPhase.comp_of_eq hlin (by ring)

@[simp] theorem jacobiConformalPhaseRight_one : jacobiConformalPhaseRight 1 = 0 := by
  simp [jacobiConformalPhaseRight]

theorem hasDerivAt_jacobiConformalPhaseRight_one :
    HasDerivAt jacobiConformalPhaseRight 4 1 := by
  have hlin : HasDerivAt (fun z : ℂ => 1-z) (-1) 1 := by
    simpa only [Pi.sub_apply, id_eq, sub_zero, zero_sub] using!
      (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))
  have hf : HasDerivAt jacobiConformalPhase (-4) ((fun z : ℂ => 1-z) 1) := by
    simpa only [sub_self] using hasDerivAt_jacobiConformalPhase_zero
  simpa only [jacobiConformalPhaseRight, Function.comp_def, mul_neg, mul_one,
    neg_neg] using! hf.comp 1 hlin

@[simp] theorem jacobiPhi_one : jacobiPhi 1 = 1 := by norm_num [jacobiPhi]

/-- The corresponding right logarithmic branch, normalized by `φ(1)=1`. -/
def jacobiLogPhaseRight (z : ℂ) : ℂ := (Complex.log (jacobiPhi z / jacobiPhi 1))^2

theorem jacobiPhaseInverse_logPhaseRight (z : ℂ) :
    jacobiPhaseInverse (jacobiLogPhaseRight z) = 1-z := by
  have hroot : (Complex.sqrt z * Complex.sqrt (z-1)) ^ 2 = z*(z-1) := by
    rw [mul_pow, jacobi_sqrt_sq, jacobi_sqrt_sq]
  have hinv : (jacobiPhi z)⁻¹ = 2*z-1-2*Complex.sqrt z*Complex.sqrt (z-1) := by
    apply inv_eq_of_mul_eq_one_left
    unfold jacobiPhi
    linear_combination -4 * hroot
  simp only [jacobiLogPhaseRight, jacobiPhi_one, div_one]
  rw [jacobiPhaseInverse, jacobiCoshRoot_sq, Complex.cosh,
    Complex.exp_log (jacobiPhi_ne_zero z), Complex.exp_neg,
    Complex.exp_log (jacobiPhi_ne_zero z), hinv]
  unfold jacobiPhi
  ring

theorem tendsto_jacobiPhi_one : Tendsto jacobiPhi (𝓝 (1 : ℂ)) (𝓝 1) := by
  have hroot : Tendsto (fun z : ℂ => Complex.sqrt z * Complex.sqrt (z-1))
      (𝓝 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_mul, norm_jacobi_sqrt]
    have hc : Continuous (fun z : ℂ => ‖z-1‖) := by fun_prop
    simpa only [sub_self, norm_zero, Real.sqrt_zero, mul_zero] using
      (((continuous_norm.tendsto (1 : ℂ)).sqrt).mul ((hc.tendsto 1).sqrt))
  have hlin : Tendsto (fun z : ℂ => 2*z-1) (𝓝 1) (𝓝 1) := by
    convert (show Continuous (fun z : ℂ => 2*z-1) by fun_prop).tendsto 1 using 1
    norm_num
  change Tendsto (fun z : ℂ => 2*z-1+2*Complex.sqrt z*Complex.sqrt (z-1)) _ _
  simpa only [mul_assoc, mul_zero, add_zero] using hlin.add (hroot.const_mul 2)

theorem tendsto_jacobiLogPhaseRight_one :
    Tendsto jacobiLogPhaseRight (𝓝 (1 : ℂ)) (𝓝 0) := by
  have hl := tendsto_jacobiPhi_one.clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)
  change Tendsto (fun z => (Complex.log (jacobiPhi z / jacobiPhi 1))^2) _ _
  simpa only [jacobiPhi_one, div_one, Complex.log_one,
    zero_pow two_ne_zero] using hl.pow 2

theorem jacobiConformalPhaseRight_eq_logPhaseRight :
    ∀ᶠ z in 𝓝 (1 : ℂ), jacobiConformalPhaseRight z = jacobiLogPhaseRight z := by
  have hi := (analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.eventually_left_inverse
    jacobiPhaseInverse_deriv_ne
  filter_upwards [tendsto_jacobiLogPhaseRight_one.eventually hi] with z hz
  simpa only [jacobiConformalPhaseRight, jacobiConformalPhase,
    jacobiPhaseInverse_logPhaseRight] using hz

theorem analyticAt_jacobiLogPhaseRight_one : AnalyticAt ℂ jacobiLogPhaseRight 1 :=
  analyticAt_jacobiConformalPhaseRight.congr jacobiConformalPhaseRight_eq_logPhaseRight

theorem jacobiConformalPhaseRight_taylor :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), jacobiConformalPhaseRight z =
        4*(z-1)*(1-(z-1)/3+(z-1)^2*g z) := by
  obtain ⟨g, hg, heq⟩ := jacobiConformalPhase_taylor
  have hlin : AnalyticAt ℂ (fun z : ℂ => 1-z) 1 := by fun_prop
  refine ⟨fun z => g (1-z), ?_, ?_⟩
  · simpa only [Function.comp_apply] using! hg.comp_of_eq hlin (by ring)
  have ht : Tendsto (fun z : ℂ => 1-z) (𝓝 1) (𝓝 0) := by
    simpa only [sub_self] using hlin.continuousAt.tendsto
  filter_upwards [ht.eventually heq] with z hz
  change jacobiConformalPhase (1-z) = _
  rw [hz]
  ring

/-- The selected `φ` branch is holomorphic off the real cut `(-∞,1]`. -/
theorem analyticAt_jacobiPhi {z : ℂ} (hz : z.im ≠ 0 ∨ 1 < z.re) :
    AnalyticAt ℂ jacobiPhi z := by
  have hz₀ : z ∈ Complex.slitPlane := by
    rcases hz with hz | hz
    · exact Or.inr hz
    · exact Or.inl (lt_trans zero_lt_one hz)
  have hz₁ : z-1 ∈ Complex.slitPlane := by
    rcases hz with hz | hz
    · exact Or.inr (by simpa using hz)
    · exact Or.inl (by simpa using sub_pos.mpr hz)
  have hs₀ : AnalyticAt ℂ Complex.sqrt z :=
    Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hz₀)
  have hs₁ : AnalyticAt ℂ (fun w : ℂ => Complex.sqrt (w-1)) z := by
    have hs := Complex.differentiableOn_sqrt.analyticAt
      (Complex.isOpen_slitPlane.mem_nhds hz₁)
    exact hs.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w-1) z) rfl
  exact ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).add
    ((analyticAt_const.mul hs₀).mul hs₁)

/-- On the right real axis this is the positive square-root branch of the paper. -/
theorem jacobiPhi_rightReal {w : ℝ} (hw : 1 < w) :
    jacobiPhi (w : ℂ) = (2*w-1+2*Real.sqrt (w*(w-1)) : ℝ) := by
  have hwC : (0 : ℂ) ≤ (w : ℂ) := by exact_mod_cast (le_trans zero_le_one hw.le)
  have h1C : (0 : ℂ) ≤ ((w-1 : ℝ) : ℂ) := by exact_mod_cast (sub_nonneg.mpr hw.le)
  simp only [jacobiPhi, ← Complex.ofReal_sub, ← Complex.ofReal_one,
    Complex.sqrt_of_nonneg hwC, Complex.sqrt_of_nonneg h1C, Complex.ofReal_re,
    Real.sqrt_mul (le_trans zero_le_one hw.le)]
  push_cast
  ring

/-- The endpoint coordinate is genuinely conformal on a sufficiently small disk. -/
theorem exists_ball_jacobiConformalPhase_injective :
    ∃ δ : ℝ, 0 < δ ∧ AnalyticOnNhd ℂ jacobiConformalPhase (Metric.ball 0 δ) ∧
      Set.InjOn jacobiConformalPhase (Metric.ball 0 δ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) δ, jacobiPhaseInverse (jacobiConformalPhase z) = z := by
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (analyticAt_jacobiConformalPhase.eventually_analyticAt.and jacobiPhaseInverse_conformalPhase)
  have hh (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) δ) :=
    hd (by simpa only [Metric.mem_ball] using hz)
  refine ⟨δ, hδ, fun z hz => (hh z hz).1, ?_, fun z hz => (hh z hz).2⟩
  intro z hz w hw heq
  exact ((hh z hz).2.symm.trans (congrArg jacobiPhaseInverse heq)).trans (hh w hw).2

end PainleveOrthogonalSymplectic

end
