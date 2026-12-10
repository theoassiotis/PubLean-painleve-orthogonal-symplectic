module

public import PainleveOrthogonalSymplectic.RHOriginJump
public import PainleveOrthogonalSymplectic.RHLocalMatching
public import PainleveOrthogonalSymplectic.RHOriginFlat
public import PainleveOrthogonalSymplectic.RHHermitianVanishing
public import PainleveOrthogonalSymplectic.RHMatrixReflection
public import PainleveOrthogonalSymplectic.RHRealTrace
public import PainleveOrthogonalSymplectic.RHScalarVanishing
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! The homogeneous model problem and the real-axis reduction in
Xu–Dai–Zhao, arXiv:1309.4354v2, (2.16)–(2.23), with the refined origin factor
of arXiv:2610.29947v1. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The homogeneous normalization replaces the normalized identity by
decay of order one. The analytic origin factor can be singular. -/
structure ModelRHHomogeneous (a x : ℝ) (Ψ : ℂ → RHMatrix) : Prop where
  analytic : AnalyticOnNhd ℂ Ψ rhDomain
  extension : ∀ ξ ∉ rhDomain, Ψ ξ = 0
  jumps : ∀ (j : Fin 3) (ξ : ℂ), ξ ∈ rhRay j →
    ∃ m p : RHMatrix, rhTrace Ψ j ξ false m ∧ rhTrace Ψ j ξ true p ∧ p = m * rhJump a j
  infinity : ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
    ∀ ξ ∈ rhDomain, R ≤ ‖ξ‖ → ‖Ψ ξ * rhInfinityNormalizer ξ‖ ≤ C / ‖ξ‖
  origin : ∃ (δ : ℝ) (A : ℂ → RHMatrix), 0 < δ ∧
    AnalyticOnNhd ℂ A (Metric.ball 0 δ) ∧
    ∀ ξ ∈ rhDomain ∩ Metric.ball 0 δ, Ψ ξ = A ξ * rhOriginFactor a x ξ

/-- Undo the triangular sector factor before removing the exponential. -/
def rhUnsector (a : ℝ) (Ψ : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  rhQuotient (Ψ z) (rhSectorFactor a z)

private theorem rhLower_mul_add (p q : ℂ) :
    rhLower p * rhLower q = rhLower (p + q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhLower, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem rhLower_zero : rhLower 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhLower]

private theorem adjugate_rhLower (p : ℂ) : (rhLower p).adjugate = rhLower (-p) := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhLower]

private theorem slit_of_ray_ne_middle {j : Fin 3} (hj : j ≠ 1) {z : ℂ}
    (hz : z ∈ rhRay j) : z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, ?_⟩
  · rw [rhRay_arg hz]
    fin_cases j <;> simp [rhRayAngle] at hj ⊢ <;> linarith [Real.pi_pos]
  · obtain ⟨r, hr, rfl⟩ := hz
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

private theorem rhUnsector_analyticAt {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {z : ℂ} (hz : z ∈ rhDomain) :
    AnalyticAt ℂ (rhUnsector a Ψ) z :=
  analyticAt_rhQuotient (hΨ.analytic z hz) (analyticAt_rhSectorFactor a hz)

private theorem tendsto_rhUnsector_side {a : ℝ} {Ψ : ℂ → RHMatrix} {j : Fin 3}
    {z : ℂ} {b : Bool} {P S : RHMatrix} (hΨ : rhTrace Ψ j z b P)
    (hS : rhSectorFactor a =ᶠ[𝓝[rhSide j z b] z] fun _ => S) :
    rhTrace (rhUnsector a Ψ) j z b (rhQuotient P S) :=
  hΨ.mul (continuous_id.matrix_adjugate.continuousAt.tendsto.comp
    (tendsto_const_nhds.congr' hS.symm))

private theorem rhUnsector_limit_first {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {z : ℂ} (hz : z ∈ rhRay 0) :
    ∃ L, Tendsto (rhUnsector a Ψ) (𝓝[rhDomain] z) (𝓝 L) := by
  obtain ⟨m, p, hm, hp, he⟩ := hΨ.jumps 0 z hz
  obtain ⟨hsPlus, hsMinus⟩ := eventually_rhSectorFactor_first a hz (slit_of_ray_ne_middle (by decide) hz)
  have hMinus := tendsto_rhUnsector_side hm hsMinus
  have hPlus := tendsto_rhUnsector_side hp hsPlus
  have heMinus : rhQuotient m (rhLower (-rhPhase a)) = p := by
    rw [rhQuotient, adjugate_rhLower, neg_neg, he]
    simp [rhJump]
  have hePlus : rhQuotient p 1 = p := by simp [rhQuotient]
  rw [heMinus] at hMinus
  rw [hePlus] at hPlus
  refine ⟨p, ?_⟩
  rw [rhDomain_side_union_nhds hz, nhdsWithin_union]
  exact hMinus.sup hPlus

private theorem rhUnsector_limit_last {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {z : ℂ} (hz : z ∈ rhRay 2) :
    ∃ L, Tendsto (rhUnsector a Ψ) (𝓝[rhDomain] z) (𝓝 L) := by
  obtain ⟨m, p, hm, hp, he⟩ := hΨ.jumps 2 z hz
  obtain ⟨hsPlus, hsMinus⟩ := eventually_rhSectorFactor_last a hz (slit_of_ray_ne_middle (by decide) hz)
  have hMinus := tendsto_rhUnsector_side hm hsMinus
  have hPlus := tendsto_rhUnsector_side hp hsPlus
  rw [show rhQuotient m (1 : RHMatrix) = m by simp [rhQuotient]] at hMinus
  have hePlus : rhQuotient p (rhLower (rhPhase (-a))) = m := by
    rw [rhQuotient, adjugate_rhLower, he,
      show rhJump a (2 : Fin 3) = rhLower (rhPhase (-a)) from rfl,
      mul_assoc, rhLower_mul_add, add_neg_cancel, rhLower_zero, mul_one]
  rw [hePlus] at hPlus
  refine ⟨m, ?_⟩
  rw [rhDomain_side_union_nhds hz, nhdsWithin_union]
  exact hMinus.sup hPlus

/-- The two triangular jumps cancel, leaving a holomorphic function on the
principal slit plane. Values at the deleted rays are obtained as full limits. -/
def rhUnsectorOnSlit (a : ℝ) (Ψ : ℂ → RHMatrix) : ℂ → RHMatrix :=
  dense_rhDomain.extend (fun z : rhDomain => rhUnsector a Ψ z)

theorem rhUnsectorOnSlit_eq {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {z : ℂ} (hz : z ∈ rhDomain) :
    rhUnsectorOnSlit a Ψ z = rhUnsector a Ψ z := by
  have h : ContinuousOn (rhUnsector a Ψ) rhDomain :=
    fun w hw => (rhUnsector_analyticAt hΨ hw).continuousAt.continuousWithinAt
  exact dense_rhDomain.extend_eq (continuousOn_iff_continuous_domRestrict.mp h) ⟨z, hz⟩

private theorem rhUnsector_limit_slit {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ L, Tendsto (rhUnsector a Ψ) (𝓝[rhDomain] z) (𝓝 L) := by
  by_cases hzd : z ∈ rhDomain
  · exact ⟨_, (rhUnsector_analyticAt hΨ hzd).continuousAt.continuousWithinAt⟩
  have h0 := Complex.slitPlane_ne_zero hz
  obtain ⟨j, hj⟩ : ∃ j, z ∈ rhRay j := by
    by_contra! hn
    exact hzd ⟨h0, hn⟩
  fin_cases j
  · exact rhUnsector_limit_first hΨ hj
  · exact False.elim (Complex.slitPlane_arg_ne_pi hz (by simpa [rhRayAngle] using rhRay_arg hj))
  · exact rhUnsector_limit_last hΨ hj

theorem rhUnsectorOnSlit_continuousAt {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt (rhUnsectorOnSlit a Ψ) z := by
  apply dense_rhDomain.continuousAt_extend
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  obtain ⟨L, hL⟩ := rhUnsector_limit_slit hΨ hw
  refine ⟨L, hL.comp ?_⟩
  change map Subtype.val (comap Subtype.val (𝓝 w)) ≤ 𝓝[rhDomain] w
  rw [Filter.subtype_coe_map_comap]
  exact le_rfl

theorem analyticOnNhd_rhUnsectorOnSlit {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) :
    AnalyticOnNhd ℂ (rhUnsectorOnSlit a Ψ) Complex.slitPlane := by
  have hd (z : ℂ) (hz : z ∈ rhDomain) : DifferentiableAt ℂ (rhUnsectorOnSlit a Ψ) z := by
    apply (rhUnsector_analyticAt hΨ hz).differentiableAt.congr_of_eventuallyEq
    filter_upwards [isOpen_rhDomain.mem_nhds hz] with w hw
    exact rhUnsectorOnSlit_eq hΨ hw
  intro z hz
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  by_cases hwd : w ∈ rhDomain
  · exact hd w hwd
  obtain ⟨j, hj⟩ : ∃ j, w ∈ rhRay j := by
    by_contra! hn
    exact hwd ⟨Complex.slitPlane_ne_zero hw, hn⟩
  obtain ⟨U, hU, hwU, hline⟩ := rhRay_local_line hj
  have ho : IsOpen (U ∩ Complex.slitPlane) := hU.inter Complex.isOpen_slitPlane
  have hglue := differentiableOn_of_continuousOn_off_affine_line ho
    (fun q hq => (rhUnsectorOnSlit_continuousAt hΨ hq.2).continuousWithinAt)
    w (rhRayDir j) (Complex.exp_ne_zero _) (fun q hq hi => hd q (hline q hq.1 hi))
  exact hglue.differentiableAt (ho.mem_nhds ⟨hwU, hw⟩)


/-- The two real half-planes used after removing the lateral jumps. -/
def rhRealSide (upper : Bool) : Set ℂ :=
  if upper then {z | 0 < z.im} else {z | z.im < 0}

private theorem neg_mem_rhRay_middle {r : ℝ} (hr : 0 < r) : -(r : ℂ) ∈ rhRay 1 :=
  ⟨r, hr, by rw [rhRayDir_middle, mul_neg, mul_one]⟩

private theorem rhSide_middle_nhds {r : ℝ} (hr : 0 < r) (upper : Bool) :
    𝓝[rhSide 1 (-(r : ℂ)) upper] (-(r : ℂ)) = 𝓝[rhRealSide upper] (-(r : ℂ)) := by
  obtain ⟨U, hU, h0, hline⟩ := rhRay_local_line (neg_mem_rhRay_middle hr)
  apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
  filter_upwards [hU.mem_nhds h0] with z hz
  have hdiv : ((z - -(r : ℂ)) / rhRayDir 1).im = -z.im := by
    rw [rhRayDir_middle, div_neg, div_one]
    simp
  have him : (star (rhRayDir 1) * (z - -(r : ℂ))).im = -z.im := by
    simp [rhRayDir_middle, neg_mul]
  apply propext
  cases upper
  · simp only [rhSide, rhRealSide, mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true, ite_false,
      one_mul, him, Left.neg_pos_iff]
    exact and_iff_right_of_imp (fun h => hline z hz (by rw [hdiv]; linarith))
  · simp only [rhSide, rhRealSide, mem_inter_iff, mem_ofPred_eq, ite_true, neg_one_mul, him, neg_neg]
    exact and_iff_right_of_imp (fun h => hline z hz (by rw [hdiv]; linarith))

private theorem rhPhase_mul_neg (a : ℝ) : rhPhase a * rhPhase (-a) = 1 := by
  unfold rhPhase
  rw [mul_neg, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
    mul_inv_cancel₀ (Complex.exp_ne_zero _)]

theorem rhUnsectorOnSlit_trace_negative {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {r : ℝ} (hr : 0 < r) :
    ∃ m p : RHMatrix,
      Tendsto (rhUnsectorOnSlit a Ψ) (𝓝[rhRealSide false] (-(r : ℂ))) (𝓝 m) ∧
      Tendsto (rhUnsectorOnSlit a Ψ) (𝓝[rhRealSide true] (-(r : ℂ))) (𝓝 p) ∧
      p = m * !![rhPhase a, 1; 0, rhPhase (-a)] := by
  obtain ⟨m, p, hm, hp, he⟩ := hΨ.jumps 1 (-(r : ℂ)) (neg_mem_rhRay_middle hr)
  obtain ⟨hsPlus, hsMinus⟩ := eventually_rhSectorFactor_middle hr a
  have hePlus := rhSide_middle_nhds hr true
  have heMinus := rhSide_middle_nhds hr false
  change (rhSectorFactor a =ᶠ[𝓝[rhRealSide true] (-(r : ℂ))] fun _ => _) at hsPlus
  change (rhSectorFactor a =ᶠ[𝓝[rhRealSide false] (-(r : ℂ))] fun _ => _) at hsMinus
  have hMinus := tendsto_rhUnsector_side hm (by rw [heMinus]; exact hsMinus)
  have hPlus := tendsto_rhUnsector_side hp (by rw [hePlus]; exact hsPlus)
  have hreplace (b : Bool) : rhUnsector a Ψ =ᶠ[𝓝[rhSide 1 (-(r : ℂ)) b] (-(r : ℂ))]
      rhUnsectorOnSlit a Ψ := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (rhUnsectorOnSlit_eq hΨ hw.1).symm
  have hMinus' := hMinus.congr' (hreplace false)
  have hPlus' := hPlus.congr' (hreplace true)
  rw [heMinus] at hMinus'
  rw [hePlus] at hPlus'
  refine ⟨_, _, hMinus', hPlus', ?_⟩
  simp only [rhQuotient, adjugate_rhLower, neg_neg, he]
  rw [mul_assoc, mul_assoc]
  congr 1
  have hmat : rhLower (rhPhase (-a)) * rhJump a (1 : Fin 3) * rhLower (rhPhase a) =
      (!![rhPhase a, 1; 0, rhPhase (-a)] : RHMatrix) := by
    have hpa := (mul_comm (rhPhase (-a)) (rhPhase a)).trans (rhPhase_mul_neg a)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhLower, rhJump, Matrix.mul_apply,
      Fin.sum_univ_two, hpa]
  have hn : rhLower (-rhPhase (-a)) * rhLower (rhPhase (-a)) = 1 := by
    rw [rhLower_mul_add, neg_add_cancel, rhLower_zero]
  rw [← hmat]
  simp only [← mul_assoc, hn, one_mul]

/-- The principal square root, used in the exponential removal. -/
def rhRoot (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

private theorem rhRoot_analyticAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ rhRoot z :=
  analyticAt_id.cpow analyticAt_const hz

private theorem rhRoot_traces {r : ℝ} (hr : 0 < r) :
    Tendsto rhRoot (𝓝[rhRealSide true] (-(r : ℂ))) (𝓝 ((Real.sqrt r : ℂ) * Complex.I)) ∧
    Tendsto rhRoot (𝓝[rhRealSide false] (-(r : ℂ))) (𝓝 (-((Real.sqrt r : ℂ) * Complex.I))) := by
  obtain ⟨hu, hl⟩ := tendsto_cpow_at_neg hr (1 / 2 : ℂ)
  have hR : Complex.exp ((Real.log r : ℂ) * (1 / 2 : ℂ)) = ↑(Real.sqrt r) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr, Real.sqrt_eq_rpow]
  have hπ : (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by ring
  rw [add_mul, hπ, Complex.exp_add, hR, Complex.exp_pi_div_two_mul_I] at hu
  rw [sub_mul, hπ, sub_eq_add_neg, Complex.exp_add, hR,
    show -((Real.pi : ℂ) / 2 * Complex.I) = -(Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_neg_pi_div_two_mul_I, mul_neg] at hl
  exact ⟨hu, hl⟩

def rhRemoveExponent (z : ℂ) : RHMatrix :=
  rhDiagonal (Complex.exp (-rhRoot z)) (Complex.exp (rhRoot z))

private theorem analyticAt_rhRemoveExponent {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ rhRemoveExponent z :=
  analyticAt_rhDiagonal_comp (rhRoot_analyticAt hz).neg.cexp (rhRoot_analyticAt hz).cexp

/-- The holomorphic matrix after undoing the lateral jumps and removing
the exponential factor at infinity. -/
def rhNoExponent (a : ℝ) (Ψ : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  rhUnsectorOnSlit a Ψ z * rhRemoveExponent z

theorem analyticOnNhd_rhNoExponent {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) : AnalyticOnNhd ℂ (rhNoExponent a Ψ) Complex.slitPlane :=
  fun z hz => (analyticOnNhd_rhUnsectorOnSlit hΨ z hz).mul (analyticAt_rhRemoveExponent hz)

private theorem tendsto_rhRemoveExponent_of {L : Filter ℂ} {s : ℂ}
    (h : Tendsto rhRoot L (𝓝 s)) :
    Tendsto rhRemoveExponent L (𝓝 (rhDiagonal (Complex.exp (-s)) (Complex.exp s))) := by
  have hd : Continuous (fun p : ℂ × ℂ => rhDiagonal p.1 p.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal] <;> fun_prop
  exact (hd.tendsto _).comp
    ((Complex.continuous_exp.tendsto _).comp h.neg |>.prodMk_nhds
      ((Complex.continuous_exp.tendsto _).comp h))

/-- The reciprocal of the diagonal phase in the upper triangular jump is
the scalar multiplier in the later half-plane vanishing argument. -/
def rhAxisPhase (a r : ℝ) : ℂ :=
  rhPhase (-a) * Complex.exp (2 * ((Real.sqrt r : ℂ) * Complex.I))

theorem norm_rhAxisPhase (a r : ℝ) : ‖rhAxisPhase a r‖ = 1 := by
  simp [rhAxisPhase, rhPhase, Complex.norm_exp, Complex.mul_re]

private theorem inv_rhAxisPhase (a r : ℝ) :
    (rhAxisPhase a r)⁻¹ = rhPhase a * Complex.exp (-2 * ((Real.sqrt r : ℂ) * Complex.I)) := by
  have h := rhPhase_mul_neg a
  have hne : rhPhase (-a) ≠ 0 := Complex.exp_ne_zero _
  apply inv_eq_of_mul_eq_one_right
  unfold rhAxisPhase
  rw [show (-2 : ℂ) * ((Real.sqrt r : ℂ) * Complex.I) =
      -(2 * ((Real.sqrt r : ℂ) * Complex.I)) by ring, Complex.exp_neg]
  calc
    _ = (rhPhase (-a) * rhPhase a) *
        (Complex.exp (2 * ((Real.sqrt r : ℂ) * Complex.I)) *
          (Complex.exp (2 * ((Real.sqrt r : ℂ) * Complex.I)))⁻¹) := by ring
    _ = 1 := by rw [mul_comm (rhPhase (-a)), h, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]

theorem rhNoExponent_trace_negative {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {r : ℝ} (hr : 0 < r) :
    ∃ m p : RHMatrix,
      Tendsto (rhNoExponent a Ψ) (𝓝[rhRealSide false] (-(r : ℂ))) (𝓝 m) ∧
      Tendsto (rhNoExponent a Ψ) (𝓝[rhRealSide true] (-(r : ℂ))) (𝓝 p) ∧
      p = m * !![(rhAxisPhase a r)⁻¹, 1; 0, rhAxisPhase a r] := by
  obtain ⟨m, p, hm, hp, he⟩ := rhUnsectorOnSlit_trace_negative hΨ hr
  obtain ⟨hrPlus, hrMinus⟩ := rhRoot_traces hr
  let s := (Real.sqrt r : ℂ) * Complex.I
  have hEMinus := tendsto_rhRemoveExponent_of hrMinus
  have hEPlus := tendsto_rhRemoveExponent_of hrPlus
  refine ⟨_, _, hm.mul hEMinus, hp.mul hEPlus, ?_⟩
  change p * rhDiagonal (Complex.exp (-s)) (Complex.exp s) =
    (m * rhDiagonal (Complex.exp (-(-s))) (Complex.exp (-s))) *
      (!![(rhAxisPhase a r)⁻¹, 1; 0, rhAxisPhase a r] : RHMatrix)
  rw [he, neg_neg, mul_assoc, mul_assoc]
  congr 1
  have hexp : Complex.exp s * Complex.exp (-s) = 1 := by
    rw [Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  have heMinus : Complex.exp (-s) =
      Complex.exp s * Complex.exp (-2 * s) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hePlus : Complex.exp s = Complex.exp (-s) * Complex.exp (2 * s) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [inv_rhAxisPhase]
  change (!![rhPhase a, 1; 0, rhPhase (-a)] : RHMatrix) *
      rhDiagonal (Complex.exp (-s)) (Complex.exp s) =
    rhDiagonal (Complex.exp s) (Complex.exp (-s)) *
      !![rhPhase a * Complex.exp (-2 * s), 1; 0, rhPhase (-a) * Complex.exp (2 * s)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [show (-2 : ℂ) * s = -(2 * s) by ring] at heMinus
    linear_combination rhPhase a * heMinus
  · linear_combination rhPhase (-a) * hePlus

/-- The constant right rotation in Xu–Dai–Zhao (2.21). -/
def rhAxisRotation : RHMatrix := !![0, -1; 1, 0]

/-- The jump on the oriented real line in (2.23). -/
def rhAxisJump (a t : ℝ) : RHMatrix :=
  if t < 0 then !![1, -(rhAxisPhase a (-t))⁻¹; rhAxisPhase a (-t), 0]
  else rhAxisRotation

/-- The rotated real-axis problem. The boundary values are assigned separately. -/
def rhAxisFunction (a : ℝ) (Ψ : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  if 0 < z.im then rhNoExponent a Ψ z * rhAxisRotation else rhNoExponent a Ψ z

private theorem isOpen_rhRealSide (b : Bool) : IsOpen (rhRealSide b) := by
  cases b
  · exact isOpen_lt Complex.continuous_im continuous_const
  · exact isOpen_lt continuous_const Complex.continuous_im

private theorem rhRealSide_subset_slitPlane (b : Bool) : rhRealSide b ⊆ Complex.slitPlane := by
  intro z hz
  apply Complex.mem_slitPlane_iff.mpr
  right
  cases b
  · exact (show z.im < 0 from hz).ne
  · exact (show 0 < z.im from hz).ne'

theorem analyticOnNhd_rhAxisFunction {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) (b : Bool) :
    AnalyticOnNhd ℂ (rhAxisFunction a Ψ) (rhRealSide b) := by
  intro z hz
  have h := analyticOnNhd_rhNoExponent hΨ z (rhRealSide_subset_slitPlane b hz)
  have hnear := (isOpen_rhRealSide b).mem_nhds hz
  cases b
  · apply h.congr
    filter_upwards [hnear] with w hw
    exact (ite_eq_right (not_lt_of_ge (show w.im < 0 from hw).le)).symm
  · apply (h.mul analyticAt_const).congr
    filter_upwards [hnear] with w hw
    exact (ite_eq_left (show 0 < w.im from hw)).symm

private theorem rhAxisFunction_trace_of {a : ℝ} {Ψ : ℂ → RHMatrix} {t : ℂ}
    {m p : RHMatrix}
    (hm : Tendsto (rhNoExponent a Ψ) (𝓝[rhRealSide false] t) (𝓝 m))
    (hp : Tendsto (rhNoExponent a Ψ) (𝓝[rhRealSide true] t) (𝓝 p)) :
    Tendsto (rhAxisFunction a Ψ) (𝓝[rhRealSide false] t) (𝓝 m) ∧
    Tendsto (rhAxisFunction a Ψ) (𝓝[rhRealSide true] t) (𝓝 (p * rhAxisRotation)) := by
  constructor
  · apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ite_eq_right (not_lt_of_ge (show w.im < 0 from hw).le)).symm
  · apply (hp.mul_const rhAxisRotation).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ite_eq_left (show 0 < w.im from hw)).symm

theorem rhAxisFunction_traces {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {t : ℝ} (ht : t ≠ 0) :
    ∃ m p : RHMatrix,
      Tendsto (rhAxisFunction a Ψ) (𝓝[rhRealSide false] (t : ℂ)) (𝓝 m) ∧
      Tendsto (rhAxisFunction a Ψ) (𝓝[rhRealSide true] (t : ℂ)) (𝓝 p) ∧
      p = m * rhAxisJump a t := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · let r := -t
    have hr : 0 < r := neg_pos.mpr ht
    obtain ⟨m, p, hm, hp, he⟩ := rhNoExponent_trace_negative hΨ hr
    have hz : -(r : ℂ) = (t : ℂ) := by simp [r]
    rw [hz] at hm hp
    obtain ⟨hm', hp'⟩ := rhAxisFunction_trace_of hm hp
    refine ⟨m, p * rhAxisRotation, hm', hp', ?_⟩
    rw [he, mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhAxisJump, ht, rhAxisRotation, r,
      Matrix.mul_apply, Fin.sum_univ_two]
  · have hc := (analyticOnNhd_rhNoExponent hΨ (t : ℂ)
      (Complex.ofReal_mem_slitPlane.mpr ht)).continuousAt
    obtain ⟨hm, hp⟩ := rhAxisFunction_trace_of (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (hc.tendsto.mono_left nhdsWithin_le_nhds)
    refine ⟨_, _, hm, hp, ?_⟩
    exact congrArg ((rhNoExponent a Ψ (t : ℂ)) * ·) (ite_eq_right (not_lt_of_ge (le_of_lt ht))).symm

private theorem rhNoExponent_traces {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) : ∃ m p : ℝ → RHMatrix,
      (∀ (t : ℝ), t ≠ 0 → Tendsto (rhNoExponent a Ψ) (𝓝[rhRealSide false] (t : ℂ)) (𝓝 (m t))) ∧
      (∀ (t : ℝ), t ≠ 0 → Tendsto (rhNoExponent a Ψ) (𝓝[rhRealSide true] (t : ℂ)) (𝓝 (p t))) ∧
      (∀ t < 0, p t = m t * !![(rhAxisPhase a (-t))⁻¹, 1; 0, rhAxisPhase a (-t)]) ∧
      (∀ t > 0, m t = rhNoExponent a Ψ (t : ℂ) ∧ p t = rhNoExponent a Ψ (t : ℂ)) := by
  have hn (t : ℝ) : ∃ m p : RHMatrix,
      (t ≠ 0 → Tendsto (rhNoExponent a Ψ) (𝓝[rhRealSide false] (t : ℂ)) (𝓝 m)) ∧
      (t ≠ 0 → Tendsto (rhNoExponent a Ψ) (𝓝[rhRealSide true] (t : ℂ)) (𝓝 p)) ∧
      (t < 0 → p = m * !![(rhAxisPhase a (-t))⁻¹, 1; 0, rhAxisPhase a (-t)]) ∧
      (0 < t → m = rhNoExponent a Ψ (t : ℂ) ∧ p = rhNoExponent a Ψ (t : ℂ)) := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · obtain ⟨m, p, hm, hp, he⟩ := rhNoExponent_trace_negative hΨ (neg_pos.mpr ht)
      rw [Complex.ofReal_neg, neg_neg] at hm hp
      exact ⟨m, p, fun _ => hm, fun _ => hp, fun _ => he, fun h => (ht.not_gt h).elim⟩
    · exact ⟨0, 0, fun h => (h rfl).elim, fun h => (h rfl).elim,
        fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩
    · have h := (analyticOnNhd_rhNoExponent hΨ (t : ℂ)
        (Complex.ofReal_mem_slitPlane.mpr ht)).continuousAt.tendsto
      exact ⟨_, _, fun _ => h.mono_left nhdsWithin_le_nhds, fun _ => h.mono_left nhdsWithin_le_nhds,
        fun h => (ht.not_gt h).elim, fun _ => ⟨rfl, rfl⟩⟩
  choose m p hm hp hn ht using hn
  exact ⟨m, p, hm, hp, hn, ht⟩

section InfinityBounds

private def rhMixPlus : RHMatrix :=
  ((↑((Real.sqrt 2)⁻¹) : ℂ) • !![1, Complex.I; Complex.I, 1])

private def rhMixMinus : RHMatrix :=
  ((↑((Real.sqrt 2)⁻¹) : ℂ) • !![1, -Complex.I; -Complex.I, 1])

private theorem rhMixMinus_mul_plus : rhMixMinus * rhMixPlus = 1 := by
  have hbase : (!![1, -Complex.I; -Complex.I, 1] : RHMatrix) *
      !![1, Complex.I; Complex.I, 1] = (2 : ℂ) • (1 : RHMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  have hscalar : ((↑((Real.sqrt 2)⁻¹) : ℂ) * ↑((Real.sqrt 2)⁻¹)) * (2 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← pow_two, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold rhMixMinus rhMixPlus
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hbase, smul_smul, hscalar, one_smul]

private def rhGrowExponent (z : ℂ) : RHMatrix :=
  rhDiagonal (Complex.exp (rhRoot z)) (Complex.exp (-rhRoot z))

private theorem rhDiagonal_one : rhDiagonal 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal]

private theorem rhGrow_mul_remove (z : ℂ) :
    rhGrowExponent z * rhRemoveExponent z = 1 := by
  have he : Complex.exp (rhRoot z) * Complex.exp (-rhRoot z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [rhGrowExponent, rhRemoveExponent, rhDiagonal_mul_diagonal, he,
    mul_comm (Complex.exp (-rhRoot z)), he, rhDiagonal_one]

private theorem rhRemove_mul_grow (z : ℂ) :
    rhRemoveExponent z * rhGrowExponent z = 1 := by
  have he : Complex.exp (rhRoot z) * Complex.exp (-rhRoot z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [rhGrowExponent, rhRemoveExponent, rhDiagonal_mul_diagonal, he,
    mul_comm (Complex.exp (-rhRoot z)), he, rhDiagonal_one]

private def rhQuarterPlus (z : ℂ) : RHMatrix :=
  rhDiagonal (z ^ (1 / 4 : ℂ)) (z ^ (-1 / 4 : ℂ))

private def rhQuarterMinus (z : ℂ) : RHMatrix :=
  rhDiagonal (z ^ (-1 / 4 : ℂ)) (z ^ (1 / 4 : ℂ))

private theorem rhQuarter_mul_inverse {z : ℂ} (hz : z ≠ 0) :
    rhQuarterPlus z * rhQuarterMinus z = 1 := by
  have hp : z ^ (1 / 4 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  rw [rhQuarterPlus, rhQuarterMinus, rhDiagonal_mul_diagonal,
    show (-1 / 4 : ℂ) = -(1 / 4 : ℂ) by ring, Complex.cpow_neg,
    mul_inv_cancel₀ hp, inv_mul_cancel₀ hp, rhDiagonal_one]

private theorem rhInfinityNormalizer_rightInverse {z : ℂ} (hz : z ≠ 0) :
    rhInfinityNormalizer z * (rhQuarterMinus z * rhMixPlus * rhGrowExponent z) = 1 := by
  change (rhRemoveExponent z * rhMixMinus * rhQuarterPlus z) *
    (rhQuarterMinus z * rhMixPlus * rhGrowExponent z) = 1
  calc
    _ = rhRemoveExponent z * (rhMixMinus * (rhQuarterPlus z * rhQuarterMinus z) * rhMixPlus) *
        rhGrowExponent z := by noncomm_ring
    _ = 1 := by rw [rhQuarter_mul_inverse hz, mul_one, rhMixMinus_mul_plus,
      mul_one, rhRemove_mul_grow]

private theorem rhGrow_mul_lower_mul_remove (z p : ℂ) :
    rhGrowExponent z * rhLower p * rhRemoveExponent z =
      rhLower (p * Complex.exp (-2 * rhRoot z)) := by
  have he : Complex.exp (rhRoot z) * Complex.exp (-rhRoot z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hf : Complex.exp (-rhRoot z) * Complex.exp (-rhRoot z) =
      Complex.exp (-(2 * rhRoot z)) := by rw [← Complex.exp_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhGrowExponent, rhRemoveExponent, rhLower,
    rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two, he]
  · rw [mul_comm (Complex.exp (-rhRoot z)) p, mul_assoc, hf]
  · simpa only [mul_comm (Complex.exp (-rhRoot z))] using he

private theorem rhRoot_re_nonneg (z : ℂ) : 0 ≤ (rhRoot z).re := by
  rw [rhRoot, one_div, Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

private theorem norm_rhLower_le_two {p : ℂ} (hp : ‖p‖ ≤ 1) : ‖rhLower p‖ ≤ 2 := by
  rw [Matrix.linfty_opNorm_def]
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖rhLower p i j‖₊)) : ℝ)) ≤ ((2 : NNReal) : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  have hp' : ‖p‖₊ ≤ 1 := NNReal.coe_le_coe.mp hp
  fin_cases i <;> simp [rhLower, Fin.sum_univ_two]
  calc
    ‖p‖₊ + 1 ≤ 1 + 1 := add_le_add hp' le_rfl
    _ = 2 := one_add_one_eq_two

private theorem norm_rhConjugatedSector (a : ℝ) (z : ℂ) :
    ‖rhGrowExponent z * (rhSectorFactor a z).adjugate * rhRemoveExponent z‖ ≤ 2 := by
  have he : ‖Complex.exp (-2 * rhRoot z)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    rw [Complex.mul_re]
    norm_num
    linarith [rhRoot_re_nonneg z]
  have hphase (u : ℝ) : ‖rhPhase u‖ = 1 := by simp [rhPhase, Complex.norm_exp, Complex.mul_re]
  unfold rhSectorFactor
  split_ifs
  · rw [adjugate_rhLower, neg_neg, rhGrow_mul_lower_mul_remove]
    exact norm_rhLower_le_two (by rw [norm_mul, hphase, one_mul]; exact he)
  · rw [adjugate_rhLower, rhGrow_mul_lower_mul_remove]
    exact norm_rhLower_le_two (by rw [norm_mul, norm_neg, hphase, one_mul]; exact he)
  · rw [Matrix.adjugate_one, mul_one, rhGrow_mul_remove, norm_one]
    norm_num

private theorem norm_rhQuarterMinus_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖rhQuarterMinus z‖ ≤ ‖z‖ ^ (1 / 4 : ℝ) := by
  have hd : rhQuarterMinus z = Matrix.diagonal
      ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhQuarterMinus, rhDiagonal]
  rw [hd, Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖z ^ (-1 / 4 : ℂ)‖ ≤ ‖z‖ ^ (1 / 4 : ℝ)
    rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  · change ‖z ^ (1 / 4 : ℂ)‖ ≤ ‖z‖ ^ (1 / 4 : ℝ)
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]

set_option maxHeartbeats 650000 in
private theorem norm_rhNoExponent_le_on_domain {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ z ∈ rhDomain, R ≤ ‖z‖ →
      ‖rhNoExponent a Ψ z‖ ≤ C * ‖z‖ ^ (-3 / 4 : ℝ) := by
  obtain ⟨R, C, _, hC, hinf⟩ := hΨ.infinity
  refine ⟨max R 1, 2 * (‖rhMixPlus‖ + 1) * C, le_max_right _ _, by positivity,
    fun z hz hR => ?_⟩
  have hr : 0 < ‖z‖ := zero_lt_one.trans_le ((le_max_right R 1).trans hR)
  have hfac : rhNoExponent a Ψ z =
      (Ψ z * rhInfinityNormalizer z) * rhQuarterMinus z * rhMixPlus *
        (rhGrowExponent z * (rhSectorFactor a z).adjugate * rhRemoveExponent z) := by
    rw [rhNoExponent, rhUnsectorOnSlit_eq hΨ hz, rhUnsector, rhQuotient]
    let P := rhQuarterMinus z * rhMixPlus * rhGrowExponent z
    have h : (Ψ z * rhInfinityNormalizer z) * P = Ψ z := by
      rw [mul_assoc, rhInfinityNormalizer_rightInverse hz.1, mul_one]
    calc
      _ = ((Ψ z * rhInfinityNormalizer z) * P) * (rhSectorFactor a z).adjugate *
          rhRemoveExponent z := by rw [h]
      _ = _ := by simp only [P, mul_assoc]
  rw [hfac]
  calc
    _ ≤ ‖Ψ z * rhInfinityNormalizer z‖ * ‖rhQuarterMinus z‖ * ‖rhMixPlus‖ *
        ‖rhGrowExponent z * (rhSectorFactor a z).adjugate * rhRemoveExponent z‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _))
    _ ≤ C / ‖z‖ * ‖z‖ ^ (1 / 4 : ℝ) * (‖rhMixPlus‖ + 1) * 2 := by
      exact mul_le_mul_of_nonneg
        (mul_le_mul_of_nonneg
          (mul_le_mul_of_nonneg (hinf z hz ((le_max_left R 1).trans hR))
            (norm_rhQuarterMinus_le ((le_max_right R 1).trans hR))
            (norm_nonneg _) (by positivity))
          (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity))
        (norm_rhConjugatedSector a z) (by positivity) (by positivity)
    _ = _ := by
      have hpow : ‖z‖ ^ (-3 / 4 : ℝ) = ‖z‖ ^ (1 / 4 : ℝ) / ‖z‖ := by
        rw [show (-3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hr, Real.rpow_one]
      rw [hpow]
      ring

theorem norm_rhNoExponent_le_at_infinity {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ z ∈ Complex.slitPlane, R ≤ ‖z‖ →
      ‖rhNoExponent a Ψ z‖ ≤ C * ‖z‖ ^ (-3 / 4 : ℝ) := by
  obtain ⟨R, C, hR, hC, hb⟩ := norm_rhNoExponent_le_on_domain hΨ
  refine ⟨R + 1, C, by linarith, hC, fun z hz hzR => ?_⟩
  let : NeBot (𝓝[rhDomain] z) := mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain z)
  have hlt : R < ‖z‖ := by linarith
  have hg := (analyticOnNhd_rhNoExponent hΨ z hz).continuousAt.norm.tendsto
  have hp : ContinuousAt (fun w : ℂ => C * ‖w‖ ^ (-3 / 4 : ℝ)) z :=
    continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero hz))))
  apply le_of_tendsto_of_tendsto (b := 𝓝[rhDomain] z) (hg.mono_left nhdsWithin_le_nhds)
    (hp.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt)] with w hw hltw
  exact hb w hw hltw.le

end InfinityBounds

section OriginBounds

private theorem star_mem_slit {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    star z ∈ Complex.slitPlane := by
  simpa [Complex.mem_slitPlane_iff, Complex.star_def] using hz

private def rhReducedOriginGauge (a x : ℝ) (z : ℂ) : ℂ :=
  rhOriginGauge a x z * Complex.exp (-rhRoot z)

private theorem rhReducedOriginGauge_ne_zero {a x : ℝ} {z : ℂ} (hz : z ≠ 0) :
    rhReducedOriginGauge a x z ≠ 0 :=
  mul_ne_zero (rhOriginGauge_ne_zero hz) (Complex.exp_ne_zero _)

private theorem rhReducedOriginGauge_star {a x : ℝ} {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    star (rhReducedOriginGauge a x (star z)) = rhReducedOriginGauge a x z := by
  have harg := Complex.slitPlane_arg_ne_pi hz
  have ha : ((a : ℂ) / 2) = ((a / 2 : ℝ) : ℂ) := by push_cast; norm_num
  have hf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp only [rhReducedOriginGauge, rhOriginGauge, rhRoot, ha, hf, Complex.star_def,
    ← Complex.exp_conj, map_mul, map_div₀, map_neg, Complex.conj_conj, Complex.conj_ofReal]
  have hn : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  simp [Complex.conj_cpow z _ harg, hn]

private theorem rhReducedOrigin_at_slit {a x δ : ℝ} {Ψ A : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) (ha : -1 < a) (hx : 0 < x)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 δ))
    (he : ∀ z ∈ rhDomain ∩ Metric.ball 0 δ, Ψ z = A z * rhOriginFactor a x z)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hb : z ∈ Metric.ball 0 δ) :
    rhNoExponent a Ψ z = (A z * rhUpper (rhOriginCauchy a x z)) *
      rhDiagonal (rhReducedOriginGauge a x z) (rhReducedOriginGauge a x z)⁻¹ := by
  let Q : ℂ → RHMatrix := fun w => (A w * rhUpper (rhOriginCauchy a x w)) *
    rhDiagonal (rhReducedOriginGauge a x w) (rhReducedOriginGauge a x w)⁻¹
  have hg : AnalyticAt ℂ (rhReducedOriginGauge a x) z :=
    (analyticAt_rhOriginGauge hz).mul (rhRoot_analyticAt hz).neg.cexp
  have hQa : AnalyticAt ℂ Q z :=
    ((hA z hb).mul (analyticAt_rhUpper_comp (analyticOnNhd_rhOriginCauchy ha hx.le z hz))).mul
      (analyticAt_rhDiagonal_comp hg (hg.inv (rhReducedOriginGauge_ne_zero (Complex.slitPlane_ne_zero hz))))
  let : NeBot (𝓝[rhDomain] z) := mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain z)
  apply tendsto_nhds_unique
    ((analyticOnNhd_rhNoExponent hΨ z hz).continuousAt.tendsto.mono_left
      (show 𝓝[rhDomain] z ≤ 𝓝 z from nhdsWithin_le_nhds))
  apply (hQa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hb)] with w hw hwb
  have hS : rhSectorFactor a w * (rhSectorFactor a w).adjugate = 1 := by
    rw [Matrix.mul_adjugate, det_rhSectorFactor, one_smul]
  rw [rhNoExponent, rhUnsectorOnSlit_eq hΨ hw, rhUnsector, rhQuotient, he w ⟨hw, hwb⟩,
    rhOriginFactor_eq_gauge]
  simp only [mul_assoc, hS, mul_one]
  change Q w = _
  dsimp only [Q, rhReducedOriginGauge]
  rw [rhRemoveExponent, rhDiagonal_mul_diagonal, mul_inv, Complex.exp_neg, inv_inv]
  simp only [mul_assoc]

private theorem rhDiagonal_conjTranspose (d e : ℂ) :
    (rhDiagonal d e).conjTranspose = rhDiagonal (star d) (star e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal]

private theorem rhDiagonal_rotation_cancel {d : ℂ} (hd : d ≠ 0) :
    rhDiagonal d d⁻¹ * rhAxisRotation * rhDiagonal d d⁻¹ = rhAxisRotation := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhDiagonal, rhAxisRotation, Matrix.mul_apply, Fin.sum_univ_two, hd]

private theorem norm_rhUpper_le (c : ℂ) : ‖rhUpper c‖ ≤ 1 + ‖c‖ := by
  rw [Matrix.linfty_opNorm_def]
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖rhUpper c i j‖₊)) : ℝ)) ≤
    ((↑(1 + ‖c‖₊) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  fin_cases i <;> simp [rhUpper, Fin.sum_univ_two]

private def rhHermitianOnSlit (a : ℝ) (Ψ : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  rhNoExponent a Ψ z * rhAxisRotation * (rhNoExponent a Ψ (star z)).conjTranspose

private theorem rhHermitianOnSlit_origin {a x δ : ℝ} {Ψ A : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) (ha : -1 < a) (hx : 0 < x)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 δ))
    (he : ∀ z ∈ rhDomain ∩ Metric.ball 0 δ, Ψ z = A z * rhOriginFactor a x z)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hb : z ∈ Metric.ball 0 δ) :
    rhHermitianOnSlit a Ψ z = (A z * rhUpper (rhOriginCauchy a x z)) * rhAxisRotation *
      (A (star z) * rhUpper (rhOriginCauchy a x (star z))).conjTranspose := by
  have hb' : star z ∈ Metric.ball 0 δ := by simpa [Metric.mem_ball, dist_zero_right] using hb
  rw [rhHermitianOnSlit, rhReducedOrigin_at_slit hΨ ha hx hA he hz hb,
    rhReducedOrigin_at_slit hΨ ha hx hA he (star_mem_slit hz) hb',
    Matrix.conjTranspose_mul, rhDiagonal_conjTranspose, star_inv₀,
    rhReducedOriginGauge_star hz]
  let B := A z * rhUpper (rhOriginCauchy a x z)
  let B' := (A (star z) * rhUpper (rhOriginCauchy a x (star z))).conjTranspose
  let d := rhReducedOriginGauge a x z
  change B * rhDiagonal d d⁻¹ * rhAxisRotation * (rhDiagonal d d⁻¹ * B') =
      B * rhAxisRotation * B'
  calc
    _ = B * (rhDiagonal d d⁻¹ * rhAxisRotation * rhDiagonal d d⁻¹) * B' := by noncomm_ring
    _ = _ := by rw [rhDiagonal_rotation_cancel (rhReducedOriginGauge_ne_zero (Complex.slitPlane_ne_zero hz))]

end OriginBounds

section AxisIntegral

private theorem continuousOn_rhNoExponent_side {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) (b : Bool) :
    ContinuousOn (rhNoExponent a Ψ) (rhRealSide b) :=
  (analyticOnNhd_rhNoExponent hΨ).continuousOn.mono (rhRealSide_subset_slitPlane b)

private def rhHermitianTrace (G : ℂ → RHMatrix) (m p : ℝ → RHMatrix) (z : ℂ) : RHMatrix :=
  rhRealTraceExtension G p z * rhAxisRotation * (rhRealTraceExtension G m (star z)).conjTranspose

private theorem rhHermitianTrace_eq_on_upper {a : ℝ} {Ψ : ℂ → RHMatrix} (m p : ℝ → RHMatrix)
    {z : ℂ} (hz : 0 < z.im) :
    rhHermitianTrace (rhNoExponent a Ψ) m p z = rhHermitianOnSlit a Ψ z := by
  have hz' : (star z).im ≠ 0 := by simpa [Complex.star_def] using hz.ne'
  rw [rhHermitianTrace, rhHermitianOnSlit, rhRealTraceExtension_of_im_ne_zero _ _ hz.ne',
    rhRealTraceExtension_of_im_ne_zero _ _ hz']

private theorem continuousOn_rhHermitianTrace {G : ℂ → RHMatrix} {m p : ℝ → RHMatrix}
    (hp : ContinuousOn (rhRealTraceExtension G p) {z | 0 ≤ z.im ∧ z ≠ 0})
    (hm : ContinuousOn (rhRealTraceExtension G m) {z | z.im ≤ 0 ∧ z ≠ 0}) :
    ContinuousOn (rhHermitianTrace G m p) {z | 0 ≤ z.im ∧ z ≠ 0} := by
  apply (hp.mul continuousOn_const).mul
  apply continuous_id.matrix_conjTranspose.comp_continuousOn
  apply hm.comp (Complex.continuous_conj.continuousOn)
  intro z hz
  simpa [Complex.star_def] using hz

private theorem norm_le_on_closed_upper {H : ℂ → RHMatrix} {z : ℂ} {B : ℂ → ℝ}
    (hH : ContinuousOn H {w | 0 ≤ w.im ∧ w ≠ 0})
    (hz : 0 ≤ z.im) (hz₀ : z ≠ 0) (hB : ContinuousAt B z)
    (he : ∀ᶠ w in 𝓝 z, 0 < w.im → ‖H w‖ ≤ B w) :
    ‖H z‖ ≤ B z := by
  rcases hz.eq_or_lt with hz | hz
  · have hreal : (z.re : ℂ) = z := by apply Complex.ext <;> simp [← hz]
    let : NeBot (𝓝[{w : ℂ | 0 < w.im}] z) := hreal ▸ nhdsWithin_upper_real_neBot z.re
    have hs : {w : ℂ | 0 < w.im} ⊆ {w : ℂ | 0 ≤ w.im ∧ w ≠ 0} := by
      intro w hw
      exact ⟨hw.le, fun hw₀ => by simp [hw₀] at hw⟩
    have ht := ((hH z ⟨hz.le, hz₀⟩).mono hs).norm
    apply le_of_tendsto_of_tendsto ht (hB.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with w hw h
    exact h hw
  · exact he.self_of_nhds hz

private theorem rhNoExponent_extension_eq_on_slit {a : ℝ} {Ψ : ℂ → RHMatrix}
    {p : ℝ → RHMatrix} (hp : ∀ t > 0, p t = rhNoExponent a Ψ (t : ℂ))
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    rhRealTraceExtension (rhNoExponent a Ψ) p z = rhNoExponent a Ψ z := by
  by_cases hi : z.im = 0
  · have hreal : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have hpos : 0 < z.re := (Complex.mem_slitPlane_iff.mp hz).resolve_right (fun h => h hi)
    rw [← hreal, rhRealTraceExtension_ofReal, hp _ hpos]
  · exact rhRealTraceExtension_of_im_ne_zero _ _ hi

private theorem rhHermitianTrace_differentiableOn {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) (m p : ℝ → RHMatrix) :
    DifferentiableOn ℂ (rhHermitianTrace (rhNoExponent a Ψ) m p) {z | 0 < z.im} := by
  intro z hz
  have hs := rhRealSide_subset_slitPlane true hz
  have h := analyticOnNhd_rhNoExponent hΨ
  have hD : DifferentiableAt ℂ (rhHermitianOnSlit a Ψ) z :=
    (((h z hs).differentiableAt.mul (differentiableAt_const rhAxisRotation)).mul
      (differentiableAt_rhReflection (h (star z) (star_mem_slit hs)).differentiableAt))
  apply (hD.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_rhRealSide true).mem_nhds hz] with w hw
  exact rhHermitianTrace_eq_on_upper m p hw

private theorem rhHermitianTrace_bound_origin {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) (ha : -1 < a) (hx : 0 < x) {m p : ℝ → RHMatrix}
    (hH : ContinuousOn (rhHermitianTrace (rhNoExponent a Ψ) m p) {z | 0 ≤ z.im ∧ z ≠ 0}) :
    ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → ‖z‖ < δ → ‖rhHermitianTrace (rhNoExponent a Ψ) m p z‖ ≤ M := by
  obtain ⟨δ, A, hδ, hA, he⟩ := hΨ.origin
  have h0 : (0 : ℂ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have hAb := (hA 0 h0).continuousAt.norm.tendsto.eventually
    (gt_mem_nhds (lt_add_of_pos_right ‖A 0‖ zero_lt_one))
  obtain ⟨η, hη, hAn⟩ := Metric.mem_nhds_iff.mp hAb
  obtain ⟨C, hC, hc⟩ := exists_norm_rhOriginCauchy_le_near_zero a hx
  let d := min (min δ η) (1 / 2 : ℝ)
  let B := (‖A 0‖ + 1) * (1 + C)
  let M := B * ‖rhAxisRotation‖ * (2 * B)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd : 0 < d := lt_min (lt_min hδ hη) (by norm_num)
  refine ⟨d, hd, M, by dsimp [M]; positivity, fun z hz hz₀ hzd => ?_⟩
  apply norm_le_on_closed_upper hH hz hz₀ (B := fun _ => M) continuousAt_const
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hzd] with w hw hwu
  have hws := rhRealSide_subset_slitPlane true hwu
  have hwδ : w ∈ Metric.ball 0 δ := by
    simpa [Metric.mem_ball, dist_zero_right] using (lt_min_iff.mp ((lt_min_iff.mp hw).1)).1
  have hBw (v : ℂ) (hvs : v ∈ Complex.slitPlane) (hv : ‖v‖ < d) :
      ‖A v * rhUpper (rhOriginCauchy a x v)‖ ≤ B := by
    have hvη : v ∈ Metric.ball 0 η := by
      simpa [Metric.mem_ball, dist_zero_right] using (lt_min_iff.mp ((lt_min_iff.mp hv).1)).2
    have hAv : ‖A v‖ < ‖A 0‖ + 1 := hAn hvη
    have hCv := hc v hvs ((lt_min_iff.mp hv).2.le)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg hAv.le
      ((norm_rhUpper_le _).trans (add_le_add_right hCv 1)) (norm_nonneg _) (by positivity))
  rw [rhHermitianTrace_eq_on_upper m p hwu, rhHermitianOnSlit_origin hΨ ha hx hA he hws hwδ]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hBw w hws hw) (norm_nonneg _)))
    ((norm_rhConjTranspose_le _).trans (mul_le_mul_of_nonneg_left
      (hBw (star w) (star_mem_slit hws) (by simpa using hw)) (by norm_num))) (norm_nonneg _) (by positivity))

private theorem rhHermitianTrace_bound_infinity {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) {m p : ℝ → RHMatrix}
    (hH : ContinuousOn (rhHermitianTrace (rhNoExponent a Ψ) m p) {z | 0 ≤ z.im ∧ z ≠ 0}) :
    ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ →
      ‖rhHermitianTrace (rhNoExponent a Ψ) m p z‖ ≤ C * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  obtain ⟨R, C, hR, hC, hb⟩ := norm_rhNoExponent_le_at_infinity hΨ
  let B := C * ‖rhAxisRotation‖ * (2 * C)
  refine ⟨R + 1, by linarith, B, by dsimp [B]; positivity, fun z hz hzd => ?_⟩
  have hzn : 0 < ‖z‖ := by linarith
  have hz₀ := norm_pos_iff.mp hzn
  have hB : ContinuousAt (fun w : ℂ => B * ‖w‖ ^ (-(3 / 2) : ℝ)) z :=
    continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inl hzn.ne'))
  apply norm_le_on_closed_upper hH hz hz₀ hB
  have hzR : R < ‖z‖ := by linarith
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hzR] with w hw hwu
  have hwR : R < ‖w‖ := hw
  have hwp : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one (hR.trans hwR.le)
  have hws := rhRealSide_subset_slitPlane true hwu
  have hb' : ‖rhNoExponent a Ψ (star w)‖ ≤ C * ‖w‖ ^ (-3 / 4 : ℝ) := by
    simpa using hb (star w) (star_mem_slit hws) (by simpa using hwR.le)
  rw [rhHermitianTrace_eq_on_upper m p hwu, rhHermitianOnSlit]
  calc
    _ ≤ (C * ‖w‖ ^ (-3 / 4 : ℝ)) * ‖rhAxisRotation‖ * (2 * (C * ‖w‖ ^ (-3 / 4 : ℝ))) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb w hws hwR.le) (norm_nonneg _)))
        ((norm_rhConjTranspose_le _).trans (mul_le_mul_of_nonneg_left hb' (by norm_num)))
        (norm_nonneg _) (by positivity))
    _ = _ := by
      rw [show (-(3 / 2) : ℝ) = -3 / 4 + -3 / 4 by norm_num, Real.rpow_add hwp]
      dsimp [B]
      ring

end AxisIntegral

/-- Homogeneous vanishing for the refined model RHP at every positive time
and every admissible shape. The real-axis Hermitian integral kills the first
column of the unrotated matrix, and the scalar continuation kills the second. -/
theorem ModelRHHomogeneous.eq_zero {a x : ℝ} {Ψ : ℂ → RHMatrix}
    (hΨ : ModelRHHomogeneous a x Ψ) (ha : -1 < a) (hx : 0 < x) : Ψ = 0 := by
  let G : ℂ → RHMatrix := rhNoExponent a Ψ
  obtain ⟨m, p, hm, hp, hNeg, hPos⟩ := rhNoExponent_traces hΨ
  let lowerG : ℂ → RHMatrix := rhRealTraceExtension G m
  let upperG : ℂ → RHMatrix := rhRealTraceExtension G p
  let H : ℂ → RHMatrix := rhHermitianTrace G m p
  let q : ℝ → ℂ := fun t => rhAxisPhase a (-t)
  have hmC : ContinuousOn lowerG {z : ℂ | z.im ≤ 0 ∧ z ≠ 0} := by
    exact continuousOn_rhRealTraceExtension_lower (f := G) (bnd := m)
      (continuousOn_rhNoExponent_side hΨ false) hm
  have hpC : ContinuousOn upperG {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
    exact continuousOn_rhRealTraceExtension_upper (f := G) (bnd := p)
      (continuousOn_rhNoExponent_side hΨ true) hp
  have hHC := continuousOn_rhHermitianTrace hpC hmC
  have hNegRot (t : ℝ) (ht : t < 0) :
      p t * rhAxisRotation = m t * rhVanishingNegativeJump (q t) := by
    rw [hNeg t ht, mul_assoc]
    congr 1
    change (!![(q t)⁻¹, 1; 0, q t] : RHMatrix) * rhAxisRotation = rhVanishingNegativeJump (q t)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhAxisRotation, rhVanishingNegativeJump,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hPosRot (t : ℝ) (ht : 0 < t) :
      p t * rhAxisRotation = m t * rhVanishingPositiveJump := by
    obtain ⟨he, he'⟩ := hPos t ht
    rw [he, he']
    rfl
  have hHBoundary (t : ℝ) (_ : t ≠ 0) : H (t : ℂ) = (p t * rhAxisRotation) * (m t).conjTranspose := by
    rw [show H = rhHermitianTrace G m p by rfl, rhHermitianTrace, Complex.star_def, Complex.conj_ofReal,
      rhRealTraceExtension_ofReal, rhRealTraceExtension_ofReal]
  have hmTrace : ContinuousOn m (Iio 0) :=
    (continuousOn_realTrace_lower (continuousOn_rhNoExponent_side hΨ false) hm).mono
      (fun t h => by simpa using (show t < 0 from h).ne)
  have hKill := rhVanishing_columns_of_upperHalfPlane (fun t => p t * rhAxisRotation) m H q
    (p := 3 / 2) (by norm_num) (rhHermitianTrace_differentiableOn hΨ m p) hHC
    (rhHermitianTrace_bound_origin hΨ ha hx hHC) (rhHermitianTrace_bound_infinity hΨ hHC)
    (fun t _ => norm_rhAxisPhase a (-t)) hNegRot hPosRot hHBoundary hmTrace
  have hG := analyticOnNhd_rhNoExponent hΨ
  have hClosedSlit := (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
  have hGEntry (i j : Fin 2) : AnalyticOnNhd ℂ (fun z => G z i j) Complex.slitPlane :=
    fun z hz => (rhEntryCLM i j).analyticAt _ |>.comp (hG z hz)
  have hOffReal (b : ℝ → RHMatrix) {z : ℂ} (hz : z.im ≠ 0) :
      rhRealTraceExtension G b z = G z := rhRealTraceExtension_of_im_ne_zero _ _ hz
  have hLower (i : Fin 2) : EqOn (fun z => lowerG z i 0) 0 {z : ℂ | z.im < 0} := by
    apply eqOn_lowerHalfPlane_zero_of_negative_boundary
    · intro z hz
      have hd := (hGEntry i 0 z (rhRealSide_subset_slitPlane false hz)).differentiableAt
      apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [(isOpen_rhRealSide false).mem_nhds hz] with w hw
      exact congrArg (fun M : RHMatrix => M i 0) (hOffReal m (show w.im < 0 from hw).ne)
    · exact (rhEntryCLM i 0).continuous.comp_continuousOn hmC
    · intro t ht
      change rhRealTraceExtension G m (t : ℂ) i 0 = 0
      rw [rhRealTraceExtension_ofReal]
      exact (hKill t ht i).1
  have hFirst (i : Fin 2) : EqOn (fun z => G z i 0) 0 Complex.slitPlane := by
    have hzL : -Complex.I ∈ rhRealSide false := by simp [rhRealSide]
    apply (hGEntry i 0).eqOn_zero_of_preconnected_of_eventuallyEq_zero hClosedSlit
      (rhRealSide_subset_slitPlane false hzL)
    filter_upwards [(isOpen_rhRealSide false).mem_nhds hzL] with z hz
    have h := hLower i hz
    change lowerG z i 0 = 0 at h
    change G z i 0 = 0
    rwa [show lowerG z = G z from hOffReal m (show z.im < 0 from hz).ne] at h
  have hTail (i : Fin 2) : ∃ R C : ℝ,
      ∀ z ∈ Complex.slitPlane, R ≤ ‖z‖ → ‖G z i 1‖ ≤ C := by
    obtain ⟨R, C, hR, hC, hb⟩ := norm_rhNoExponent_le_at_infinity hΨ
    refine ⟨R, C, fun z hz hzR => ?_⟩
    have hpow : ‖z‖ ^ (-3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hR.trans hzR) (by norm_num)
    exact (norm_rhEntry_le _ _ _).trans ((hb z hz hzR).trans (mul_le_of_le_one_right hC.le hpow))
  have hSecond (i : Fin 2) : ∀ z ∈ Complex.slitPlane, G z i 1 = 0 := by
    have hData : ScalarSlitTraceData a (fun z => G z i 1) (fun z => upperG z i 1) (fun z => lowerG z i 1) := by
      refine ⟨hGEntry i 1, (rhEntryCLM i 1).continuous.comp_continuousOn hpC,
        (rhEntryCLM i 1).continuous.comp_continuousOn hmC, ?_, ?_, ?_⟩
      · intro z hz _
        exact congrArg (fun A : RHMatrix => A i 1)
          (rhNoExponent_extension_eq_on_slit (fun t ht => (hPos t ht).2) hz)
      · intro z hz _
        exact congrArg (fun A : RHMatrix => A i 1)
          (rhNoExponent_extension_eq_on_slit (fun t ht => (hPos t ht).1) hz)
      · intro r hr
        have hrt : (-r : ℝ) < 0 := neg_neg_of_pos hr
        have he := congrArg (fun A : RHMatrix => A i 1) (hNeg (-r) hrt)
        change p (-r) i 1 = (m (-r) * !![(rhAxisPhase a (-(-r)))⁻¹, 1; 0, rhAxisPhase a (-(-r))]) i 1 at he
        simp only [neg_neg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          (hKill (-r) hrt i).1, zero_mul, zero_add] at he
        change rhRealTraceExtension G p (-(r : ℂ)) i 1 =
          rhRealTraceExtension G m (-(r : ℂ)) i 1 * _
        rw [← Complex.ofReal_neg, rhRealTraceExtension_ofReal, rhRealTraceExtension_ofReal, he]
        unfold rhAxisPhase
        rw [← mul_assoc (2 : ℂ)]
    obtain ⟨R, C, hB⟩ := hTail i
    exact hData.eq_zero_of_tail_bound hB
  have hZero (z : ℂ) (hz : z ∈ Complex.slitPlane) : G z = 0 := by
    ext i j
    fin_cases j
    · exact hFirst i hz
    · exact hSecond i z hz
  funext z
  change Ψ z = (0 : RHMatrix)
  by_cases hz : z ∈ rhDomain
  · have h := hZero z (slit_of_mem_rhDomain hz)
    have hQ : rhUnsector a Ψ z = 0 := by
      change rhUnsectorOnSlit a Ψ z * rhRemoveExponent z = 0 at h
      rw [rhUnsectorOnSlit_eq hΨ hz] at h
      have h' := congrArg (fun A : RHMatrix => A * rhGrowExponent z) h
      simpa only [mul_assoc, rhRemove_mul_grow, mul_one, zero_mul] using h'
    change Ψ z * (rhSectorFactor a z).adjugate = 0 at hQ
    have h' := congrArg (fun A : RHMatrix => A * rhSectorFactor a z) hQ
    simpa only [mul_assoc, Matrix.adjugate_mul, det_rhSectorFactor, one_smul, mul_one, zero_mul] using h'
  · exact hΨ.extension z hz

end

end PainleveOrthogonalSymplectic
