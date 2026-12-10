module

public import PainleveOrthogonalSymplectic.JacobiHardEdgePhase
public import PainleveOrthogonalSymplectic.RHOriginFlat
public import PainleveOrthogonalSymplectic.RHLocalMatching
import all PainleveOrthogonalSymplectic.RHOriginJump
import all PainleveOrthogonalSymplectic.RHModelVanishing
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Equation (165) with the lower sector from RHP 2.1 and the diagonal in (167). -/

open Filter Set
open scoped Classical Topology Matrix Matrix.Norms.Operator

open private tendsto_rhOriginGauge_at_neg tendsto_rhOriginFactor_of_parts
  nhdsWithin_rhSide_middle_lower continuous_rhUpper continuous_rhDiagonalPair rhMiddleMagnitude
  rhMiddleMagnitude_ne_zero from PainleveOrthogonalSymplectic.RHOriginJump
open private rhSide_middle_nhds from PainleveOrthogonalSymplectic.RHModelVanishing

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The positive radius on the model's oriented negative ray. -/
def jacobiHardEdgeRadius (N : ℕ) (w : ℝ) : ℝ := -(N : ℝ) ^ 2 * jacobiHardEdgeCoordinate w

theorem jacobiHardEdgeRadius_pos {N : ℕ} (hN : 0 < N) {w : ℝ} (hw : 0 < w) :
    0 < jacobiHardEdgeRadius N w := by
  unfold jacobiHardEdgeRadius
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos (Nat.cast_pos.mpr hN) 2))
    (jacobiHardEdgeCoordinate_neg hw)

/-- The scalar entry of the factor involving the inverse square root of the weight in (162). -/
def jacobiHardEdgeWeightInverseHalf (a b t w : ℝ) : ℂ :=
  ((w ^ (-a / 2) * (1 - w) ^ (-b / 2) * Real.exp (t / (2 * w)) : ℝ) : ℂ)

/-- The lower Cauchy trace at radius `r` on the oriented negative ray. -/
def rhOriginLowerCauchyTrace {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) (r : ℝ) : ℂ :=
  if hr : 0 < r then (rhOriginCauchy_trace_jump ha hx hr).choose_spec.choose else rhOriginCauchy a x 0

theorem tendsto_rhOriginCauchy_lowerTrace {a x r : ℝ} (ha : -1 < a) (hx : 0 ≤ x) (hr : 0 < r) :
    Tendsto (rhOriginCauchy a x) (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ)))
      (𝓝 (rhOriginLowerCauchyTrace ha hx r)) := by
  rw [rhOriginLowerCauchyTrace, dite_eq_left hr]
  exact (rhOriginCauchy_trace_jump ha hx hr).choose_spec.choose_spec.2.1

private theorem nhdsWithin_lower_at_negative_neBot (r : ℝ) :
    NeBot (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) := by
  let f (s : ℝ) := -(r : ℂ) - (s : ℂ) * Complex.I
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf₀ : f 0 = -(r : ℂ) := by simp [f]
  have hlim := ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  rw [hf₀] at hlim
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ {z : ℂ | z.im < 0} := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [f, Complex.sub_im, Complex.mul_im] using (neg_lt_zero.mpr (show 0 < s from hs))
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hlim hmem).neBot

/-- The full lower Cauchy traces converge to the actual convergent integral at zero. -/
theorem tendsto_rhOriginLowerCauchyTrace_zero {a x : ℝ} (ha : -1 < a) (hx : 0 < x) :
    Tendsto (rhOriginLowerCauchyTrace ha hx.le) (𝓝[>] 0) (𝓝 (rhOriginCauchy a x 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_rhOriginCauchy_zero a hx) (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hrδ
  have hr₀ : 0 < r := hr
  have hball : -(r : ℂ) ∈ Metric.ball 0 δ := by
    simpa [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr₀.le] using hrδ
  have hevent : ∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ)), z ∈ Metric.ball 0 δ :=
    mem_nhdsWithin_of_mem_nhds
    (Metric.isOpen_ball.mem_nhds hball)
  have hlower : ∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ)),
      dist (rhOriginCauchy a x z) (rhOriginCauchy a x 0) ≤ ε / 2 := by
    filter_upwards [self_mem_nhdsWithin, hevent] with z hz hzball
    have hzslit : z ∈ Complex.slitPlane := Or.inr (ne_of_lt hz)
    exact (hc hzslit hzball).le
  have _ := nhdsWithin_lower_at_negative_neBot r
  have h := (tendsto_rhOriginCauchy_lowerTrace ha hx.le hr₀).dist
    (tendsto_const_nhds (x := rhOriginCauchy a x 0))
  exact (le_of_tendsto h hlower).trans_lt (half_lt_self hε)

/-- The actual lower model-origin factor on the negative ray with its explicit phase. -/
def rhOriginLowerGauge (a x r : ℝ) : ℂ :=
  ((Real.exp (-(x / r)) * r ^ (a / 2) : ℝ) : ℂ) * (rhPhase (a / 2))⁻¹

theorem rhOriginFactor_lowerTrace_middle {a x r : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    (hr : 0 < r) : rhTrace (rhOriginFactor a x) 1 (-(r : ℂ)) false
      (rhUpper (rhOriginLowerCauchyTrace ha hx r) *
        rhDiagonal (rhOriginLowerGauge a x r) (rhOriginLowerGauge a x r)⁻¹ * rhLower (rhPhase (-a))) := by
  have hL := tendsto_rhOriginCauchy_lowerTrace ha hx hr
  have hG := (tendsto_rhOriginGauge_at_neg a x hr).2
  have hS := (eventually_rhSectorFactor_middle hr a).2
  have hne : rhMiddleMagnitude a x r * (rhPhase (a / 2))⁻¹ ≠ 0 :=
    mul_ne_zero (rhMiddleMagnitude_ne_zero (x := x) (a := a) hr)
    (inv_ne_zero (Complex.exp_ne_zero _))
  exact (tendsto_rhOriginFactor_of_parts hL hG hne hS).mono_left (nhdsWithin_rhSide_middle_lower r)

private theorem rhPhase_sq_rotation (a : ℝ) : rhPhase ((a - 1) / 2) ^ 2 = -rhPhase a := by
  unfold rhPhase
  rw [pow_two, ← Complex.exp_add,
    show (↑(Real.pi * ((a - 1) / 2)) : ℂ) * Complex.I + ↑(Real.pi * ((a - 1) / 2)) * Complex.I =
      (↑(Real.pi * a) : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_sub_pi_mul_I]

/-- The lower-sector shear cancels the triangular matrix in (162) after rotation. -/
theorem jacobiHardEdge_lowerShear_cancel (a : ℝ) :
    let p := rhPhase ((a - 1) / 2)
    rhLower (rhPhase (-a)) * rhDiagonal p p⁻¹ * rhLower 1 = rhDiagonal p p⁻¹ := by
  dsimp only
  let p := rhPhase ((a - 1) / 2)
  have hp : p ≠ 0 := Complex.exp_ne_zero _
  have hPhase : rhPhase (-a) * rhPhase a = 1 := by
    unfold rhPhase
    rw [← Complex.exp_add, show (↑(Real.pi * -a) : ℂ) * Complex.I +
      (↑(Real.pi * a) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
  have hcancel : rhPhase (-a) * p + p⁻¹ = 0 := by
    apply (mul_right_cancel₀ hp)
    rw [zero_mul, add_mul, inv_mul_cancel₀ hp, mul_assoc, ← pow_two, rhPhase_sq_rotation,
      mul_neg, hPhase, neg_add_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rhLower, rhDiagonal]
  exact hcancel

private theorem rhHardEdgePhase_product (a : ℝ) :
    (rhPhase (a / 2))⁻¹ * rhPhase ((a - 1) / 2) = -Complex.I := by
  unfold rhPhase
  rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_neg_pi_div_two_mul_I]
  congr 1
  push_cast
  ring

/-- The explicit scalar from the lower model gauge and Jacobi weight is the
regularized scalar used in (167). -/
theorem jacobiHardEdge_lowerGauge_mul (N : ℕ) (hN : 0 < N) (a b t : ℝ)
    {w : ℝ} (hw : 0 < w) :
    rhOriginLowerGauge a (2 * (N : ℝ) ^ 2 * t) (jacobiHardEdgeRadius N w) *
      rhPhase ((a - 1) / 2) * jacobiHardEdgeWeightInverseHalf a b t w =
        jacobiHardEdgeDiagonalFactor N a b t w := by
  let r := jacobiHardEdgeRadius N w
  have hr : 0 < r := jacobiHardEdgeRadius_pos hN hw
  have hN₀ : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have ht : -(2 * (N : ℝ) ^ 2 * t / r) = 2 * t / jacobiHardEdgeCoordinate w := by
    dsimp [r, jacobiHardEdgeRadius]
    field_simp [hN₀, (jacobiHardEdgeCoordinate_neg hw).ne]
  have hp : r ^ (a / 2) * w ^ (-a / 2) = (r / w) ^ (a / 2) := by
    rw [show (-a / 2 : ℝ) = -(a / 2) by ring, Real.rpow_neg hw.le]
    simpa only [div_eq_mul_inv] using (Real.div_rpow (z := a / 2) hr.le hw.le).symm
  unfold rhOriginLowerGauge jacobiHardEdgeWeightInverseHalf jacobiHardEdgeDiagonalFactor
  change ((((Real.exp (-(2 * (N : ℝ) ^ 2 * t / r)) * r ^ (a / 2) : ℝ) : ℂ) * _) * _) * _ = _
  rw [ht, mul_assoc ((Real.exp _ * r ^ (a / 2) : ℝ) : ℂ), rhHardEdgePhase_product]
  rw [mul_comm _ (-Complex.I), mul_assoc, ← Complex.ofReal_mul]
  congr 2
  change (Real.exp (2 * t / jacobiHardEdgeCoordinate w) * r ^ (a / 2)) *
    (w ^ (-a / 2) * (1 - w) ^ (-b / 2) * Real.exp (t / (2 * w))) =
    (r / w) ^ (a / 2) * (1 - w) ^ (-b / 2) * Real.exp (2 * t / jacobiHardEdgeCoordinate w + t / (2 * w))
  rw [← hp, Real.exp_add]
  ring

/-- The lower boundary matrix of the local model factor on the negative ray. -/
def rhOriginLowerBoundary {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) (r : ℝ) : RHMatrix :=
  rhUpper (rhOriginLowerCauchyTrace ha hx r) *
    rhDiagonal (rhOriginLowerGauge a x r) (rhOriginLowerGauge a x r)⁻¹ * rhLower (rhPhase (-a))

/-- The lower trace of any local model solution agrees with the actual sector
factor multiplied by its analytic prefactor at the boundary point. -/
theorem eq_rhOriginLowerBoundary_of_trace {a x δ r : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    (hr : 0 < r) (hrδ : r < δ) {A Ψ : ℂ → RHMatrix} {M : RHMatrix}
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 δ))
    (hfactor : ∀ ξ ∈ rhDomain ∩ Metric.ball 0 δ, Ψ ξ = A ξ * rhOriginFactor a x ξ)
    (hM : rhTrace Ψ 1 (-(r : ℂ)) false M) : M = A (-(r : ℂ)) * rhOriginLowerBoundary ha hx r := by
  have hrB : -(r : ℂ) ∈ Metric.ball 0 δ := by
    simpa [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr.le] using hrδ
  have hAtrace := (hA _ hrB).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := rhSide 1 (-(r : ℂ)) false))
  have h := hAtrace.mul (rhOriginFactor_lowerTrace_middle ha hx hr)
  have hPsi : rhTrace Ψ 1 (-(r : ℂ)) false (A (-(r : ℂ)) * rhOriginLowerBoundary ha hx r) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.isOpen_ball.mem_nhds hrB)] with z hz hzB
    exact (hfactor z ⟨hz.1, hzB⟩).symm
  have _ : NeBot (𝓝[rhSide 1 (-(r : ℂ)) false] (-(r : ℂ))) := by
    rw [rhSide_middle_nhds hr false]
    exact nhdsWithin_lower_at_negative_neBot r
  exact tendsto_nhds_unique hM hPsi

/-- The branch-exact cancellation of the three right factors in (165). -/
theorem jacobiHardEdge_modelBoundary_matching (N : ℕ) (hN : 0 < N) {a b t w : ℝ}
    (ha : -1 < a) (ht : 0 ≤ t) (hw : 0 < w) :
    let x : ℝ := 2 * (N : ℝ) ^ 2 * t
    let hx : 0 ≤ x := by dsimp [x]; positivity
    let r := jacobiHardEdgeRadius N w
    let p := rhPhase ((a - 1) / 2)
    let d := jacobiHardEdgeDiagonalFactor N a b t w
    let weight := jacobiHardEdgeWeightInverseHalf a b t w
    rhOriginLowerBoundary ha hx r * rhDiagonal p p⁻¹ * rhLower 1 * rhDiagonal weight weight⁻¹ =
      rhUpper (rhOriginLowerCauchyTrace ha hx r) * rhDiagonal d d⁻¹ := by
  dsimp only
  let x := 2 * (N : ℝ) ^ 2 * t
  let hx : 0 ≤ x := by dsimp [x]; positivity
  let r := jacobiHardEdgeRadius N w
  let p := rhPhase ((a - 1) / 2)
  let g := rhOriginLowerGauge a x r
  let d := jacobiHardEdgeDiagonalFactor N a b t w
  let W := jacobiHardEdgeWeightInverseHalf a b t w
  let U := rhUpper (rhOriginLowerCauchyTrace ha hx r)
  change (U * rhDiagonal g g⁻¹ * rhLower (rhPhase (-a))) * rhDiagonal p p⁻¹ * rhLower 1 *
    rhDiagonal W W⁻¹ = U * rhDiagonal d d⁻¹
  calc
    _ = U * (rhDiagonal g g⁻¹ * (rhLower (rhPhase (-a)) * rhDiagonal p p⁻¹ * rhLower 1) *
          rhDiagonal W W⁻¹) := by simp only [mul_assoc]
    _ = U * rhDiagonal d d⁻¹ := by
      rw [jacobiHardEdge_lowerShear_cancel a, rhDiagonal_mul_diagonal, rhDiagonal_mul_diagonal,
        ← mul_inv, ← mul_inv, jacobiHardEdge_lowerGauge_mul N hN a b t hw]

theorem tendsto_jacobiHardEdgeRadius_zero_right (N : ℕ) (hN : 0 < N) :
    Tendsto (jacobiHardEdgeRadius N) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have hW : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (hW.mul tendsto_jacobiHardEdgeRatio).const_mul (4 * (N : ℝ) ^ 2)
    simp only [mul_one, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [jacobiHardEdgeRadius, jacobiHardEdgeCoordinate_eq_ratio (show 0 < w from hw)]
    ring
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact jacobiHardEdgeRadius_pos hN hw

/-- The full product in (165) after canceling its singular scalar and phases. -/
theorem tendsto_jacobiHardEdge_modelBoundary_matching {N : ℕ} (hN : 0 < N) {a b t : ℝ}
    (ha : -1 < a) (ht : 0 < t) :
    let x : ℝ := 2 * (N : ℝ) ^ 2 * t
    let hx : 0 < x := by dsimp [x]; positivity
    let p := rhPhase ((a - 1) / 2)
    let d := -Complex.I * (((2 * (N : ℝ)) ^ a * Real.exp (t / 6) : ℝ) : ℂ)
    Tendsto (fun w => rhOriginLowerBoundary ha hx.le (jacobiHardEdgeRadius N w) *
      rhDiagonal p p⁻¹ * rhLower 1 * rhDiagonal (jacobiHardEdgeWeightInverseHalf a b t w)
        (jacobiHardEdgeWeightInverseHalf a b t w)⁻¹) (𝓝[>] 0)
      (𝓝 (rhUpper (rhOriginCauchy a x 0) * rhDiagonal d d⁻¹)) := by
  dsimp only
  let x := 2 * (N : ℝ) ^ 2 * t
  have hx : 0 < x := by dsimp [x]; positivity
  let d := -Complex.I * (((2 * (N : ℝ)) ^ a * Real.exp (t / 6) : ℝ) : ℂ)
  have hn : d ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (by positivity))
  have hU := (continuous_rhUpper.tendsto (rhOriginCauchy a x 0)).comp
    ((tendsto_rhOriginLowerCauchyTrace_zero ha hx).comp (tendsto_jacobiHardEdgeRadius_zero_right N hN))
  have hd := tendsto_jacobiHardEdgeDiagonalFactor hN a b t
  have hD := (continuous_rhDiagonalPair.tendsto (d, d⁻¹)).comp (hd.prodMk_nhds (hd.inv₀ hn))
  refine (hU.mul hD).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (jacobiHardEdge_modelBoundary_matching N hN ha ht.le hw).symm

end PainleveOrthogonalSymplectic
