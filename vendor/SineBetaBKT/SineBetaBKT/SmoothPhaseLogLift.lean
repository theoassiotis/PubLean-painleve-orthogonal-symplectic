module

public import SineBetaBKT.SmoothLinearVolterra
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Normalized continuous logarithms of nonvanishing smooth path-valued
curves, with smooth parameter dependence and jointly continuous jets. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators ContDiff
open SineBetaBKT.SmoothLinearVolterra

namespace SineBetaBKT.SmoothPhaseLogLift

/-- Uniqueness of a continuous logarithm once its value is fixed at one point
of a connected domain. -/
lemma continuous_log_unique {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (L M : X → ℂ) (hL : Continuous L) (hM : Continuous M)
    (hexp : ∀ x, Complex.exp (L x) = Complex.exp (M x)) (x₀ : X) (h₀ : L x₀ = M x₀) : L = M := by
  apply Complex.isCoveringMap_exp.eq_of_comp_eq hL hM _ x₀ h₀
  funext x
  exact Subtype.ext (hexp x)

/-- Existence of a jointly continuous logarithm, with one prescribed common
initial logarithm for every parameter. Time is extended by the fixed clamp. -/
theorem exists_normalized_continuous_log (T : ℝ≥0) (F : ℝ → Path T ℂ)
    (hF : Continuous F) (hFne : ∀ ell (t : Time T), F ell t ≠ 0)
    (z₀ : ℂ) (hF0 : ∀ ell, F ell ⟨0,le_rfl,T.coe_nonneg⟩ = Complex.exp z₀) :
    ∃ L : C(ℝ × Time T,ℂ),
      (∀ ell (t : Time T), Complex.exp (L (ell,t)) = F ell t) ∧
      (∀ ell, L (ell,⟨0,le_rfl,T.coe_nonneg⟩) = z₀) := by
  let G : C(ℝ × ℝ,ℂ) :=
    ⟨fun p => SmoothLinearVolterra.extend T (F p.1) p.2,
      continuous_eval.comp ((hF.comp continuous_fst).prodMk ((show Continuous (projIcc 0 (T : ℝ) T.coe_nonneg) from continuous_projIcc).comp continuous_snd))⟩
  have hG0 : Complex.exp z₀ = G (0,0) := by
    simpa only [G,ContinuousMap.coe_mk,SmoothLinearVolterra.extend,projIcc_of_mem T.coe_nonneg ⟨le_rfl,T.coe_nonneg⟩] using (hF0 0).symm
  have hGn (p : ℝ × ℝ) : G p ∈ ({0}ᶜ : Set ℂ) := by
    exact hFne p.1 _
  obtain ⟨L,⟨hL0,hLe⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts G
    (a₀ := (0,0)) (e₀ := z₀) hG0 hGn
  have he (p : ℝ × ℝ) : Complex.exp (L p) = G p := congrFun hLe p
  have hi : (fun ell : ℝ => L (ell,0)) = fun _ => z₀ := by
    apply continuous_log_unique _ _ (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (fun ell => ?_) 0 hL0
    change Complex.exp (L (ell,0)) = Complex.exp z₀
    rw [he]
    simpa only [G,ContinuousMap.coe_mk,SmoothLinearVolterra.extend,
      projIcc_of_mem T.coe_nonneg ⟨le_rfl,T.coe_nonneg⟩] using hF0 ell
  let L' : C(ℝ × Time T,ℂ) :=
    ⟨fun p => L (p.1,(p.2 : ℝ)),L.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  refine ⟨L',?_,fun ell => congrFun hi ell⟩
  intro ell t
  simpa only [L',ContinuousMap.coe_mk,G,SmoothLinearVolterra.extend,projIcc_val] using he (ell,(t : ℝ))

/-- Every continuous logarithm has the principal local branch formula after
normalizing by its value at the center. -/
lemma continuous_log_local_branch {X : Type*} [TopologicalSpace X]
    (F L : X → ℂ) (hexp : ∀ x, Complex.exp (L x) = F x)
    (x : X) (hL : ContinuousAt L x) :
    L =ᶠ[𝓝 x] fun y => L x+Complex.log (F y/F x) := by
  have hd : ContinuousAt (fun y => (L y-L x).im) x :=
    Complex.continuous_im.continuousAt.comp (hL.sub continuousAt_const)
  have hn : Ioo (-Real.pi) Real.pi ∈ 𝓝 ((L x-L x).im) := by
    simpa only [sub_self,Complex.zero_im] using Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [hd.eventually hn] with y hy
  have hh := Complex.log_exp hy.1 hy.2.le
  rw [Complex.exp_sub,hexp y,hexp x] at hh
  rw [hh]
  abel


lemma path_isUnit (T : ℝ≥0) (F : ℝ → Path T ℂ) (hFne : ∀ ell (t : Time T), F ell t ≠ 0) (ell : ℝ) :
    IsUnit (F ell) :=
  (ContinuousMap.isUnit_iff_forall_isUnit (F ell)).mpr fun t => isUnit_iff_ne_zero.mpr (hFne ell t)

/-- The path-valued logarithmic derivative is an ordinary Banach-algebra
quotient, using the proved pointwise nonvanishing. -/
def logarithmicDerivative (T : ℝ≥0) (F : ℝ → Path T ℂ) (ell : ℝ) : Path T ℂ :=
  deriv F ell * Ring.inverse (F ell)

lemma inverse_path_eval (T : ℝ≥0) (F : ℝ → Path T ℂ)
    (hFne : ∀ ell (t : Time T), F ell t ≠ 0) (ell : ℝ) (t : Time T) :
    (Ring.inverse (F ell)) t = (F ell t)⁻¹ := by
  have hh := congrArg (fun g : Path T ℂ => g t) (Ring.mul_inverse_cancel (F ell) (path_isUnit T F hFne ell))
  simp only [ContinuousMap.mul_apply,ContinuousMap.one_apply] at hh
  apply mul_left_cancel₀ (hFne ell t)
  rw [mul_inv_cancel₀ (hFne ell t)]
  exact hh

lemma logarithmicDerivative_eval (T : ℝ≥0) (F : ℝ → Path T ℂ)
    (hFne : ∀ ell (t : Time T), F ell t ≠ 0) (ell : ℝ) (t : Time T) :
    logarithmicDerivative T F ell t = (deriv F ell t)/(F ell t) := by
  rw [logarithmicDerivative,ContinuousMap.mul_apply,inverse_path_eval T F hFne,div_eq_mul_inv]

lemma logarithmicDerivative_contDiff (T : ℝ≥0) (F : ℝ → Path T ℂ) (hF : ContDiff ℝ ∞ F)
    (hFne : ∀ ell (t : Time T), F ell t ≠ 0) : ContDiff ℝ ∞ (logarithmicDerivative T F) := by
  have hi : ContDiff ℝ ∞ (fun ell => Ring.inverse (F ell)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro ell
    have hu := path_isUnit T F hFne ell
    have hInv : ContDiffAt ℝ ∞ Ring.inverse (F ell) := by
      convert contDiffAt_ringInverse (R := Path T ℂ) ℝ hu.unit using 1
      exact hu.unit_spec.symm
    exact hInv.comp ell hF.contDiffAt
  exact (contDiff_infty_iff_deriv.mp hF).2.mul hi

/-- Every bounded linear observation commutes with iterated real derivatives
of a C∞ curve. -/
lemma iteratedDeriv_clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (g : E →L[ℝ] G) (n : ℕ) (ell : ℝ) :
    iteratedDeriv n (fun l => g (f l)) ell = g (iteratedDeriv n f ell) := by
  induction n generalizing ell with
  | zero => rfl
  | succ n ih =>
    have he : iteratedDeriv n (fun l => g (f l)) = fun l => g (iteratedDeriv n f l) := funext ih
    rw [iteratedDeriv_succ,he]
    have hd : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f ell) ell := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) ell).hasDerivAt
    exact (g.hasFDerivAt.comp_hasDerivAt ell hd).deriv

lemma joint_continuous_evaluation_jets (T : ℝ≥0) (F : ℝ → Path T ℂ)
    (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    Continuous (fun p : ℝ × Time T => iteratedDeriv n (fun l => F l p.2) p.1) := by
  have hi : Continuous (iteratedDeriv n F) := hF.continuous_iteratedDeriv n
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)).le
  have h := continuous_eval.comp ((hi.comp continuous_fst).prodMk (continuous_snd : Continuous fun p : ℝ × Time T => p.2))
  convert h using 1
  funext p
  exact iteratedDeriv_clm F hF (ContinuousMap.evalCLM ℝ p.2) n p.1

/-- A continuous logarithm has its genuine parameter derivative F'/F. -/
lemma hasDerivAt_log_lift (T : ℝ≥0) (F : ℝ → Path T ℂ) (hF : ContDiff ℝ ∞ F)
    (hFne : ∀ ell (t : Time T), F ell t ≠ 0) (L : C(ℝ × Time T,ℂ))
    (hexp : ∀ ell (t : Time T), Complex.exp (L (ell,t)) = F ell t)
    (ell : ℝ) (t : Time T) :
    HasDerivAt (fun l => L (l,t)) (logarithmicDerivative T F ell t) ell := by
  have hLF : (fun l => L (l,t)) =ᶠ[𝓝 ell]
      fun l => L (ell,t)+Complex.log ((F l t)/(F ell t)) :=
    continuous_log_local_branch (fun l => F l t) (fun l => L (l,t)) (fun l => hexp l t) ell
      (L.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hFe : HasDerivAt (fun l => F l t) (deriv F ell t) ell := by
    let ev : Path T ℂ →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ t
    have hh := ev.hasFDerivAt.comp_hasDerivAt ell ((hF.differentiable (by simp) ell).hasDerivAt)
    convert hh using 1
    · funext l
      rfl
    · rfl
  have hq := hFe.div_const (F ell t)
  have hl := ((Complex.hasDerivAt_log (by simpa only [div_self (hFne ell t)] using Complex.one_mem_slitPlane)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ell hq
  have hrestrict (z : ℂ) : ((ContinuousLinearMap.toSpanSingleton ℂ (1 : ℂ)).restrictScalars ℝ) z = z := by
    change z • (1 : ℂ) = z
    simp only [smul_eq_mul,mul_one]
  have hb : HasDerivAt (fun l => L (ell,t)+Complex.log ((F l t)/(F ell t)))
      ((deriv F ell t)/(F ell t)) ell := by
    simpa only [div_self (hFne ell t),inv_one,hrestrict,smul_eq_mul,mul_one,Function.comp_apply] using hl.const_add (L (ell,t))
  rw [← logarithmicDerivative_eval T F hFne ell t] at hb
  exact hb.congr_of_eventuallyEq hLF

/-- Each time section of the normalized continuous lift is smooth in the
parameter.  The argument uses the Banach-algebra quotient F'/F. -/
lemma log_lift_contDiff (T : ℝ≥0) (F : ℝ → Path T ℂ) (hF : ContDiff ℝ ∞ F)
    (hFne : ∀ ell (t : Time T), F ell t ≠ 0) (L : C(ℝ × Time T,ℂ))
    (hexp : ∀ ell (t : Time T), Complex.exp (L (ell,t)) = F ell t) (t : Time T) :
    ContDiff ℝ ∞ (fun ell => L (ell,t)) := by
  have he : deriv (fun ell => L (ell,t)) = fun ell => logarithmicDerivative T F ell t :=
    funext (fun ell => (hasDerivAt_log_lift T F hF hFne L hexp ell t).deriv)
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun ell => (hasDerivAt_log_lift T F hF hFne L hexp ell t).differentiableAt, ?_⟩
  rw [he]
  exact (ContinuousMap.evalCLM ℝ t).contDiff.comp (logarithmicDerivative_contDiff T F hF hFne)

/-- Every parameter jet of the logarithm is jointly continuous in parameter
and compact-horizon time. -/
lemma log_lift_joint_jets (T : ℝ≥0) (F : ℝ → Path T ℂ) (hF : ContDiff ℝ ∞ F)
    (hFne : ∀ ell (t : Time T), F ell t ≠ 0) (L : C(ℝ × Time T,ℂ))
    (hexp : ∀ ell (t : Time T), Complex.exp (L (ell,t)) = F ell t) (n : ℕ) :
    Continuous (fun p : ℝ × Time T => iteratedDeriv n (fun ell => L (ell,p.2)) p.1) := by
  cases n with
  | zero => simpa only [iteratedDeriv_zero] using L.continuous
  | succ n =>
    have he (t : Time T) : deriv (fun ell => L (ell,t)) =
        fun ell => logarithmicDerivative T F ell t :=
      funext (fun ell => (hasDerivAt_log_lift T F hF hFne L hexp ell t).deriv)
    simp_rw [iteratedDeriv_succ',he]
    exact joint_continuous_evaluation_jets T (logarithmicDerivative T F)
      (logarithmicDerivative_contDiff T F hF hFne) n

lemma log_lift_im_contDiff (T : ℝ≥0) (F : ℝ → Path T ℂ) (hF : ContDiff ℝ ∞ F)
    (hFne : ∀ ell (t : Time T), F ell t ≠ 0) (L : C(ℝ × Time T,ℂ))
    (hexp : ∀ ell (t : Time T), Complex.exp (L (ell,t)) = F ell t) (t : Time T) :
    ContDiff ℝ ∞ (fun ell => (L (ell,t)).im) :=
  Complex.imCLM.contDiff.comp (log_lift_contDiff T F hF hFne L hexp t)

lemma log_lift_im_joint_jets (T : ℝ≥0) (F : ℝ → Path T ℂ) (hF : ContDiff ℝ ∞ F)
    (hFne : ∀ ell (t : Time T), F ell t ≠ 0) (L : C(ℝ × Time T,ℂ))
    (hexp : ∀ ell (t : Time T), Complex.exp (L (ell,t)) = F ell t) (n : ℕ) :
    Continuous (fun p : ℝ × Time T => iteratedDeriv n (fun ell => (L (ell,p.2)).im) p.1) := by
  have hc := Complex.continuous_im.comp (log_lift_joint_jets T F hF hFne L hexp n)
  convert hc using 1
  funext p
  exact iteratedDeriv_clm (fun ell => L (ell,p.2))
    (log_lift_contDiff T F hF hFne L hexp p.2) Complex.imCLM n p.1

/-- A normalized logarithmic lift exists globally on parameter times the
compact time interval and has all smooth parameter jets jointly continuous. -/
theorem exists_normalized_smooth_log (T : ℝ≥0) (F : ℝ → Path T ℂ)
    (hF : ContDiff ℝ ∞ F) (hFne : ∀ ell (t : Time T), F ell t ≠ 0) (z₀ : ℂ)
    (hF₀ : ∀ ell, F ell ⟨0, by simp⟩ = Complex.exp z₀) :
    ∃ L : C(ℝ × Time T,ℂ),
      (∀ ell (t : Time T), Complex.exp (L (ell,t)) = F ell t) ∧
      (∀ ell, L (ell,⟨0, by simp⟩) = z₀) ∧
      (∀ t, ContDiff ℝ ∞ (fun ell => L (ell,t))) ∧
      (∀ n, Continuous (fun p : ℝ × Time T => iteratedDeriv n (fun ell => L (ell,p.2)) p.1)) ∧
      (∀ t, ContDiff ℝ ∞ (fun ell => (L (ell,t)).im)) ∧
      (∀ n, Continuous (fun p : ℝ × Time T => iteratedDeriv n (fun ell => (L (ell,p.2)).im) p.1)) := by
  obtain ⟨L,he,h₀⟩ := exists_normalized_continuous_log T F hF.continuous hFne z₀ hF₀
  exact ⟨L,he,h₀,log_lift_contDiff T F hF hFne L he,
    log_lift_joint_jets T F hF hFne L he,log_lift_im_contDiff T F hF hFne L he,
    log_lift_im_joint_jets T F hF hFne L he⟩

/-- At a fixed parameter, every supplied continuous logarithmic path with
the same initial normalization agrees with the constructed lift. -/
lemma fixed_parameter_log_unique (T : ℝ≥0) (F : ℝ → Path T ℂ)
    (L : C(ℝ × Time T,ℂ))
    (hexp : ∀ ell (t : Time T), Complex.exp (L (ell,t)) = F ell t)
    (ell : ℝ) (M : Time T → ℂ) (hM : Continuous M)
    (hMexp : ∀ t, Complex.exp (M t) = F ell t)
    (h₀ : L (ell,⟨0,by simp⟩) = M ⟨0,by simp⟩) :
    ∀ t, L (ell,t) = M t := by
  let : PreconnectedSpace (Time T) := Subtype.preconnectedSpace isPreconnected_Icc
  have hh := continuous_log_unique (fun t => L (ell,t)) M
    (L.continuous.comp (continuous_const.prodMk continuous_id)) hM
    (fun t => (hexp ell t).trans (hMexp t).symm) ⟨0,by simp⟩ h₀
  exact fun t => congrFun hh t

end SineBetaBKT.SmoothPhaseLogLift
