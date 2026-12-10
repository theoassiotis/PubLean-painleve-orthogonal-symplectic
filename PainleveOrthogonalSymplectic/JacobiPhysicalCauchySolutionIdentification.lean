import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyMinusOrdinary
import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyVertexGrowth
import PainleveOrthogonalSymplectic.JacobiPhysicalJumpDensity

/-! Identifying the actual error with the physical small-norm solution,
using the ordinary minus traces of its Cauchy representation. -/

open Complex Filter MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.Operator ContDiff ENNReal

noncomputable section
namespace PainleveOrthogonalSymplectic

open private circleRadialPoint_injective from PainleveOrthogonalSymplectic.RHMatchingAngular

namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

local notation "Data" => FiniteErrorContourL2 (Fin 2) Piece P.length
local notation "Chart" => AddCircle (2*Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) _)

theorem ae_circlePoint_notMem_finite (q : Fin 2) {V : Set ℂ} (hV : V.Finite) :
    ∀ᵐ t ∂μC, P.circlePoint q t ∉ V := by
  let T := 2 * Real.pi
  have hT : 0 < T := Real.two_pi_pos
  have : NullSingletonClass μC := by
    constructor
    intro t
    have hv : (volume : Measure (AddCircle T)) {t} = 0 := by
      rw [← Metric.closedBall_zero]
      simp only [AddCircle.volume_closedBall, mul_zero, min_eq_right hT.le, ENNReal.ofReal_zero]
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (ENNReal.ofReal_pos.mpr hT).ne'
  have hInj : Function.Injective (P.circlePoint q) := fun _ _ h =>
    circleRadialPoint_injective hT.ne' P.upper.radius_pos.ne' (add_left_cancel h)
  have hPre : {t : Chart | P.circlePoint q t ∈ V}.Finite := hV.preimage hInj.injOn
  rw [ae_iff]
  simpa only [not_not] using hPre.measure_zero μC

private theorem eventually_offContour_circle_interior (q : Fin 2) (t : Chart)
    (hReg : P.circlePoint q t ∉ P.errorVertices) :
    ∀ᶠ z in 𝓝[{z | ‖z-center q‖ < r}] (P.circlePoint q t), z ∉ P.errorContour := by
  have ht : P.circlePoint q t ∈ Metric.sphere (center q) r := by
    simp [circlePoint, norm_circleRadialPoint, abs_of_pos P.upper.radius_pos]
  obtain ⟨U,hU,htU,hLoc⟩ := P.exists_isOpen_errorContour_iff_sphere (j := q) ht hReg
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU),self_mem_nhdsWithin]
    with z hz hzSide
  intro hC
  have hNorm : ‖z-center q‖ = r := by
    simpa only [Metric.mem_sphere, dist_eq_norm] using (hLoc z hz).mp hC
  exact (ne_of_lt hzSide) hNorm

private theorem eventually_offContour_segment_side (k : Piece) {s : ℝ}
    (hs : s ∈ Ioo 0 (P.length k)) (upper : Bool) :
    ∀ᶠ z in 𝓝[affineSegmentSide (P.attachment k) (P.direction k) upper] (P.point k s),
      z ∉ P.errorContour := by
  obtain ⟨U,hU,hsU,hLoc⟩ := P.exists_isOpen_errorContour_iff_affine_line
    (k := k) (mem_image_of_mem _ (Ioo_subset_Icc_self hs))
    (P.point_notMem_errorVertices_of_strict_parameter k hs)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hsU),self_mem_nhdsWithin]
    with z hz hzSide
  intro hC
  have hLine := (hLoc z hz).1.mp hC
  cases upper <;> simp [affineSegmentSide,hLine] at hzSide

private theorem literalCauchy_entry_of_trace (f : Data) {R : ℂ → RHMatrix} {l : Filter ℂ}
    {M : RHMatrix} (hRep : EqOn R (fun z => 1 + P.literalCauchy f z) P.errorContourᶜ)
    (hOff : ∀ᶠ z in l, z ∉ P.errorContour) (hR : Tendsto R l (𝓝 M)) (i j : Fin 2) :
    Tendsto (fun z => P.literalCauchy f z i j) l (𝓝 ((M - 1) i j)) := by
  have hRC : Tendsto (P.literalCauchy f) l (𝓝 (M-1)) := by
    apply (hR.sub (tendsto_const_nhds (x := (1 : RHMatrix)))).congr'
    filter_upwards [hOff] with z hz
    rw [hRep hz]
    exact add_sub_cancel_left _ _
  exact (rhEntryCLM i j).continuous.continuousAt.tendsto.comp hRC

/-- A Cauchy representation for the actual error makes the ordinary minus
values the a.e. representatives of the identity plus the assembled minus
operator. The exceptional angular set may be any null set containing the
vertices. -/
theorem represents_cauchyMinus_of_ordinary_error_traces
    (f : Data) {R : ℂ → RHMatrix}
    (hRep : EqOn R (fun z => 1 + P.literalCauchy f z) P.errorContourᶜ)
    {V₀ V₁ : Chart → RHMatrix} {Vₛ : Piece → ℝ → RHMatrix}
    (h₀ : ∀ᵐ t ∂μC, Tendsto R (𝓝[{z | ‖z-center 0‖ < r}] (P.circlePoint 0 t)) (𝓝 (V₀ t)))
    (h₁ : ∀ᵐ t ∂μC, Tendsto R (𝓝[{z | ‖z-center 1‖ < r}] (P.circlePoint 1 t)) (𝓝 (V₁ t)))
    (hₛ : ∀ k, ∀ s ∈ Ioo 0 (P.length k), Tendsto R
      (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (!P.outward k)] (P.point k s))
      (𝓝 (Vₛ k s))) :
    P.RepresentsValues (P.cauchyMinus (Fin 2) f)
      (fun t => V₀ t-1) (fun t => V₁ t-1) (fun k s => Vₛ k s-1) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    apply P.coeFn_cauchyMinus_eq_ordinary_circle_zero f i j
    filter_upwards [P.ae_circlePoint_notMem_finite 0 P.finite_errorVertices,h₀] with t ht hT
    exact ⟨ht, P.literalCauchy_entry_of_trace f hRep (P.eventually_offContour_circle_interior 0 t ht)
      hT i j⟩
  · intro i j
    apply P.coeFn_cauchyMinus_eq_ordinary_circle_one f i j
    filter_upwards [P.ae_circlePoint_notMem_finite 1 P.finite_errorVertices,h₁] with t ht hT
    exact ⟨ht, P.literalCauchy_entry_of_trace f hRep (P.eventually_offContour_circle_interior 1 t ht)
      hT i j⟩
  · intro k i j
    exact P.coeFn_cauchyMinus_eq_ordinary_segment f i j k
      (fun s hs => ⟨P.point_notMem_errorVertices_of_strict_parameter k hs,
        P.literalCauchy_entry_of_trace f hRep (P.eventually_offContour_segment_side k hs (!P.outward k))
          (hₛ k s hs) i j⟩)

/-- If the physical jump difference is the Cauchy density, the
ordinary minus traces of the Jacobi error give the exact density equation. -/
theorem density_equation_of_ordinary_error_jumps
    {N : ℕ} {a b x : ℝ} {Ψ : ℝ → ℂ → RHMatrix}
    {D : FiniteErrorContourLInf P.length} (hD : P.RepresentsSymbol N a b Ψ x D)
    (f : Data) {R : ℂ → RHMatrix}
    (hRep : EqOn R (fun z => 1 + P.literalCauchy f z) P.errorContourᶜ)
    {V₀ V₁ W₀ W₁ : Chart → RHMatrix} {Vₛ Wₛ : Piece → ℝ → RHMatrix}
    (hf : P.RepresentsValues f (fun t => W₀ t-V₀ t) (fun t => W₁ t-V₁ t)
      (fun k s => Wₛ k s-Vₛ k s))
    (h₀ : ∀ᵐ t ∂μC, Tendsto R (𝓝[{z | ‖z-center 0‖ < r}] (P.circlePoint 0 t)) (𝓝 (V₀ t)))
    (h₁ : ∀ᵐ t ∂μC, Tendsto R (𝓝[{z | ‖z-center 1‖ < r}] (P.circlePoint 1 t)) (𝓝 (V₁ t)))
    (hₛ : ∀ k, ∀ s ∈ Ioo 0 (P.length k), Tendsto R
      (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (!P.outward k)] (P.point k s))
      (𝓝 (Vₛ k s)))
    (hJ₀ : ∀ᵐ t ∂μC, W₀ t=V₀ t*(1+leftSymbolMatrix (r := r) N a b Ψ x t))
    (hJ₁ : ∀ᵐ t ∂μC, W₁ t=V₁ t*(1+rightSymbolMatrix (r := r) N a b t))
    (hJₛ : ∀ k, ∀ᵐ s ∂finiteSegmentJumpMeasure (P.length k),
      Wₛ k s=Vₛ k s*(1+P.lensDefect N a b k s)) :
    f = finiteErrorContourRealRightJumpCLM P.length D
      (P.contourIdentity + P.cauchyMinus (Fin 2) f) :=
  P.density_eq_rightJump_of_jump_difference hD
    (P.represents_cauchyMinus_of_ordinary_error_traces f hRep h₀ h₁ hₛ) hf hJ₀ hJ₁ hJₛ

/-- The evaluated Cauchy transform of any density satisfying the physical
jump and trace equations agrees with that of the constructed solution. -/
theorem eqOn_error_of_density_equation {R : ℂ → RHMatrix} (f : Data)
    (D : FiniteErrorContourLInf P.length)
    (hSmall : ‖((P.cauchyMinus (Fin 2)).restrictScalars ℝ).comp
      (finiteErrorContourRealRightJumpCLM P.length D)‖ < 1)
    (hRep : EqOn R (fun z => 1 + P.literalCauchy f z) P.errorContourᶜ)
    (hD : f = finiteErrorContourRealRightJumpCLM P.length D
      (P.contourIdentity + P.cauchyMinus (Fin 2) f)) :
    EqOn R (fun z => 1 + P.literalCauchy (P.solutionDensity D) z) P.errorContourᶜ := by
  simpa only [P.eq_solutionDensity_of_cauchyMinus D hSmall hD] using hRep

/-- The time jets of the actual zero evaluation follow from the physical
jump-symbol jets as soon as the actual error has the contour representation
and satisfies the checked density equation. -/
theorem exists_rank_error_zero_jets_of_density_equation {a : ℝ} (ha : -1 < a)
    {ε : ℝ} (hε : ε ≤ 1)
    (D : ℕ → ℝ → FiniteErrorContourLInf P.length) {N₀ : ℕ}
    (hSmooth : ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε, ContDiffAt ℝ ∞ (D N) x)
    (hJet : ∀ m : ℕ, ∃ B > 0, ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε,
      ‖iteratedDeriv m (D N) x‖ ≤ B * rho a m x / (N : ℝ))
    (R : ℕ → ℝ → ℂ → RHMatrix) (f : ℕ → ℝ → Data)
    (hRep : ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε,
      EqOn (R N x) (fun z => 1 + P.literalCauchy (f N x) z) P.errorContourᶜ)
    (hD : ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε,
      f N x = finiteErrorContourRealRightJumpCLM P.length (D N x)
        (P.contourIdentity + P.cauchyMinus (Fin 2) (f N x))) :
    ∃ N₁ > N₀,
      (∀ N ≥ N₁, ContDiffOn ℝ ∞ (fun x => R N x 0) (Ioo 0 ε)) ∧
      ∀ m : ℕ, ∃ C > 0, ∀ N ≥ N₁, ∀ x ∈ Ioo 0 ε,
        ‖iteratedDeriv m (fun y => R N y 0 - 1) x‖ ≤ C * rho a m x / (N : ℝ) := by
  obtain ⟨N₁,hN₁,hSmall,hDiff,hB⟩ := P.exists_rank_solutionDensity_zero_jets ha hε D hSmooth hJet
  have hZ (N : ℕ) (hN : N ≥ N₁) (x : ℝ) (hx : x ∈ Ioo 0 ε) :
      R N x 0 = 1 + P.cauchyEvaluationAtZero (P.solutionDensity (D N x)) := by
    have hRep' := P.eqOn_error_of_density_equation (f N x) (D N x)
      ((hSmall N hN x hx).trans_lt (by norm_num))
      (hRep N (hN₁.le.trans hN) x hx) (hD N (hN₁.le.trans hN) x hx)
    have h : R N x 0 = 1 + P.literalCauchy (P.solutionDensity (D N x)) 0 :=
      hRep' P.zero_notMem_errorContour
    rw [P.literalCauchy_eq_evaluation _ _ P.zero_notMem_errorContour] at h
    exact h
  refine ⟨N₁,hN₁,?_,?_⟩
  · intro N hN
    have hEval : ContDiffOn ℝ ∞ (fun x => P.cauchyEvaluationAtZero
        (P.solutionDensity (D N x))) (Ioo 0 ε) :=
      (P.cauchyEvaluationAtZero.restrictScalars ℝ).contDiff.contDiffOn.comp
        (hDiff N hN) (mapsTo_univ _ _)
    exact (contDiffOn_const.add hEval).congr (hZ N hN)
  · intro m
    obtain ⟨C,hC,hCB⟩ := hB m
    refine ⟨C,hC,fun N hN x hx => ?_⟩
    have hEq : (fun y => R N y 0 - 1) =ᶠ[𝓝 x]
        fun y => P.cauchyEvaluationAtZero (P.solutionDensity (D N y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [hZ N hN y hy]
      abel
    rw [hEq.iteratedDeriv_eq m]
    exact (hCB N hN x hx).2.2

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
