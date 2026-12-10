import PainleveOrthogonalSymplectic.JacobiExteriorLensSymbol
import PainleveOrthogonalSymplectic.RHFiniteSegmentInteractions
import Mathlib.Tactic

/-! Actual minus traces and Cauchy densities on the four exterior Jacobi arms.
Each arm uses its own analytic branch through the attachment and bridge.
The trace identification keeps the geometric side hypotheses explicit. -/

open Complex Filter MeasureTheory Set
open scoped Topology ENNReal Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

set_option maxHeartbeats 1000000
open private analyticAt_jacobiLensWeight from PainleveOrthogonalSymplectic.JacobiLensOpening

/-- A common open neighborhood of all closed exterior arms. -/
def jacobiExteriorAnalyticDomain : Set ℂ :=
  jacobiOuterDomain ∩ slitPlane ∩ {z | 1-z ∈ slitPlane}

theorem isOpen_jacobiExteriorAnalyticDomain : IsOpen jacobiExteriorAnalyticDomain := by
  have hO : IsOpen jacobiOuterDomain :=
    (isOpen_ne_fun Complex.continuous_im continuous_const).union
      ((isOpen_lt Complex.continuous_re continuous_const).union
        (isOpen_lt continuous_const Complex.continuous_re))
  exact (hO.inter isOpen_slitPlane).inter
    (isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

private theorem exterior_analytic_lower {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => rhLower (f w)) z := by
  have he : (fun w => rhLower (f w)) =
      fun w => (1 : RHMatrix) + f w • Matrix.single 1 0 (1 : ℂ) := by
    funext w
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhLower]
  rw [he]
  exact analyticAt_const.add (hf.smul analyticAt_const)

private theorem exterior_analytic_decay (N : ℕ) (a b : ℝ) {z : ℂ}
    (hz : z ∈ jacobiExteriorAnalyticDomain) : AnalyticAt ℂ (jacobiLensDecay N a b) z := by
  exact ((analyticOnNhd_jacobiLensPhase z hz.1.1).pow (2*N)).inv
    (pow_ne_zero _ (jacobiLensPhase_ne_zero hz.1.1)) |>.div
      (analyticAt_jacobiLensWeight a b hz.1.2 hz.2)
      (jacobiLensWeight_ne_zero a b hz.1.1)

private theorem exterior_analytic_inverse (a b : ℝ) {z : ℂ}
    (hz : z ∈ jacobiExteriorAnalyticDomain) :
    AnalyticAt ℂ (fun w => (jacobiOuterParametrix a b w)⁻¹) z := by
  have hO := analyticAt_jacobiOuterParametrix a b hz.1.1
  have hA := analyticAt_rhQuotient (f := fun _ : ℂ => (1 : RHMatrix)) analyticAt_const hO
  apply hA.congr
  filter_upwards [isOpen_jacobiExteriorAnalyticDomain.mem_nhds hz] with w hw
  simp [Matrix.inv_def, det_jacobiOuterParametrix a b hw.1.1, rhQuotient]

/-- The physical minus trace is the inside branch on the upper lip and
outside branch on the lower lip, both lips oriented from zero to one. -/
def jacobiExteriorMinus {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t)
    (n : ℕ) (isUpper : Bool) (z : ℂ) : RHMatrix :=
  (if isUpper then jacobiLensT ha hb ht n z * rhLower (-jacobiLensDecay (n+1) a b z)
    else jacobiLensT ha hb ht n z) * (jacobiOuterParametrix a b z)⁻¹

/-- The complementary physical positive trace on the same oriented lip. -/
def jacobiExteriorPlus {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t)
    (n : ℕ) (isUpper : Bool) (z : ℂ) : RHMatrix :=
  (if isUpper then jacobiLensT ha hb ht n z
    else jacobiLensT ha hb ht n z * rhLower (jacobiLensDecay (n+1) a b z)) *
      (jacobiOuterParametrix a b z)⁻¹

/-- The actual exterior density R₋(J−I). -/
def jacobiExteriorDensity {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t)
    (n : ℕ) (isUpper : Bool) (z : ℂ) : RHMatrix :=
  jacobiExteriorMinus ha hb ht n isUpper z * (jacobiFiniteErrorLensJump (n+1) a b z - 1)

theorem jacobiExteriorPlus_eq_minus_mul_jump {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (isUpper : Bool) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) :
    jacobiExteriorPlus ha hb ht n isUpper z =
      jacobiExteriorMinus ha hb ht n isUpper z * jacobiFiniteErrorLensJump (n+1) a b z := by
  have h := jacobiFiniteError_lens_jump (T := jacobiLensT ha hb ht n z)
    (det_jacobiOuterParametrix a b hz) (jacobiLensDecay (n+1) a b z)
  cases isUpper
  · exact h.2.symm
  · exact h.1.symm

theorem jacobiExteriorDensity_eq_trace_difference {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (isUpper : Bool) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) :
    jacobiExteriorDensity ha hb ht n isUpper z =
      jacobiExteriorPlus ha hb ht n isUpper z - jacobiExteriorMinus ha hb ht n isUpper z := by
  rw [jacobiExteriorDensity, mul_sub, mul_one, jacobiExteriorPlus_eq_minus_mul_jump ha hb ht n isUpper hz]

theorem analyticOnNhd_jacobiExteriorMinus {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (isUpper : Bool) :
    AnalyticOnNhd ℂ (jacobiExteriorMinus ha hb ht n isUpper) jacobiExteriorAnalyticDomain := by
  intro z hz
  have hT := analyticOnNhd_jacobiLensT ha hb ht n z hz.1.1
  have hInv := exterior_analytic_inverse a b hz
  cases isUpper
  · exact hT.mul hInv
  · exact (hT.mul (exterior_analytic_lower (exterior_analytic_decay (n+1) a b hz).neg)).mul hInv

theorem analyticOnNhd_jacobiExteriorLensJump (N : ℕ) (a b : ℝ) :
    AnalyticOnNhd ℂ (jacobiFiniteErrorLensJump N a b) jacobiExteriorAnalyticDomain := by
  intro z hz
  exact ((analyticAt_jacobiOuterParametrix a b hz.1.1).mul
    (exterior_analytic_lower (exterior_analytic_decay N a b hz))).mul
      (exterior_analytic_inverse a b hz)

theorem analyticOnNhd_jacobiExteriorDensity {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (isUpper : Bool) :
    AnalyticOnNhd ℂ (jacobiExteriorDensity ha hb ht n isUpper) jacobiExteriorAnalyticDomain := by
  intro z hz
  exact (analyticOnNhd_jacobiExteriorMinus ha hb ht n isUpper z hz).mul
    ((analyticOnNhd_jacobiExteriorLensJump (n+1) a b z hz).sub analyticAt_const)

/-- Ordinary physical minus trace, under geometric membership assumptions
only. At attachments the analytic branch remains defined independently
of whether a full physical side filter still selects the exterior piece. -/
theorem jacobiExteriorMinus_actual_trace {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (r : ℝ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ) {z : ℂ}
    (hz : z ∈ jacobiExteriorAnalyticDomain) {lin lout : Filter ℂ}
    (hin : lin ≤ 𝓝 z) (hout : lout ≤ 𝓝 z) (isUpper : Bool)
    (hinSet : ∀ᶠ w in lin, if isUpper then w ∈ upper else w ∉ upper ∧ w ∈ lower)
    (houtSet : ∀ᶠ w in lout, w ∉ upper ∧ w ∉ lower)
    (hOin : ∀ᶠ w in lin, w ∈ jacobiOuterDomain ∧
      w ∉ Metric.ball (0 : ℂ) r ∧ w ∉ Metric.ball (1 : ℂ) r)
    (hOout : ∀ᶠ w in lout, w ∈ jacobiOuterDomain ∧
      w ∉ Metric.ball (0 : ℂ) r ∧ w ∉ Metric.ball (1 : ℂ) r) :
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
      (if isUpper then lin else lout) (𝓝 (jacobiExteriorMinus ha hb ht n isUpper z)) := by
  have h := jacobiFiniteError_exterior_lens_traces ha hb ht n r Ψ upper lower
    hz.1.1 hz.1.2 hz.2 hin hout isUpper hinSet houtSet hOin hOout
  cases isUpper
  · exact h.2.1
  · exact h.1

/-- Both ordinary traces in their oriented minus/plus order, with the
explicit physical jump and density difference. The side filters are free;
only their geometric branch and exterior-parametrix selection is assumed. -/
theorem jacobiExterior_actual_traces {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (r : ℝ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ) {z : ℂ}
    (hz : z ∈ jacobiExteriorAnalyticDomain) {lin lout : Filter ℂ}
    (hin : lin ≤ 𝓝 z) (hout : lout ≤ 𝓝 z) (isUpper : Bool)
    (hinSet : ∀ᶠ w in lin, if isUpper then w ∈ upper else w ∉ upper ∧ w ∈ lower)
    (houtSet : ∀ᶠ w in lout, w ∉ upper ∧ w ∉ lower)
    (hOin : ∀ᶠ w in lin, w ∈ jacobiOuterDomain ∧
      w ∉ Metric.ball (0 : ℂ) r ∧ w ∉ Metric.ball (1 : ℂ) r)
    (hOout : ∀ᶠ w in lout, w ∈ jacobiOuterDomain ∧
      w ∉ Metric.ball (0 : ℂ) r ∧ w ∉ Metric.ball (1 : ℂ) r) :
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
      (if isUpper then lin else lout) (𝓝 (jacobiExteriorMinus ha hb ht n isUpper z)) ∧
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
      (if isUpper then lout else lin) (𝓝 (jacobiExteriorPlus ha hb ht n isUpper z)) ∧
    jacobiExteriorDensity ha hb ht n isUpper z =
      jacobiExteriorPlus ha hb ht n isUpper z - jacobiExteriorMinus ha hb ht n isUpper z := by
  have h := jacobiFiniteError_exterior_lens_traces ha hb ht n r Ψ upper lower
    hz.1.1 hz.1.2 hz.2 hin hout isUpper hinSet houtSet hOin hOout
  refine ⟨jacobiExteriorMinus_actual_trace ha hb ht n r Ψ upper lower hz hin hout isUpper
    hinSet houtSet hOin hOout, ?_,
    jacobiExteriorDensity_eq_trace_difference ha hb ht n isUpper hz.1.1⟩
  cases isUpper
  · exact h.1
  · exact h.2.1

namespace JacobiExteriorContour
variable {r : ℝ} (P : JacobiExteriorContour r)

theorem polygon_subset_exteriorAnalyticDomain : P.polygon ⊆ jacobiExteriorAnalyticDomain := by
  intro z hz
  have hi := P.polygon_im_ne_zero hz
  exact ⟨⟨P.polygon_subset_outerDomain hz, mem_slitPlane_iff.mpr (Or.inr hi)⟩,
    mem_slitPlane_iff.mpr (Or.inr (by simpa [Complex.sub_im] using hi))⟩

theorem analyticAt_exteriorMinus_closed_arm {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (k : Piece)
    {s : ℝ} (hs : s ∈ Icc 0 (P.length k)) :
    AnalyticAt ℂ (jacobiExteriorMinus ha hb ht n k.1) (P.point k s) :=
  analyticOnNhd_jacobiExteriorMinus ha hb ht n k.1 _
    (P.polygon_subset_exteriorAnalyticDomain (P.point_mem_full_polygon k hs))

/-- The density branch is analytic in a neighborhood of each whole closed
arm, including its circle attachment and its bridge endpoint. -/
theorem analyticAt_exteriorDensity_closed_arm {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (k : Piece)
    {s : ℝ} (hs : s ∈ Icc 0 (P.length k)) :
    AnalyticAt ℂ (jacobiExteriorDensity ha hb ht n k.1) (P.point k s) :=
  analyticOnNhd_jacobiExteriorDensity ha hb ht n k.1 _
    (P.polygon_subset_exteriorAnalyticDomain (P.point_mem_full_polygon k hs))

theorem continuousOn_exteriorDensity_arm {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (k : Piece) :
    ContinuousOn (fun s => jacobiExteriorDensity ha hb ht n k.1 (P.point k s))
      (Icc 0 (P.length k)) := by
  have hc : Continuous (P.point k) := continuous_const.add
    (continuous_const.mul Complex.continuous_ofReal)
  exact ((analyticOnNhd_jacobiExteriorDensity ha hb ht n k.1).continuousOn.mono
    P.polygon_subset_exteriorAnalyticDomain).comp hc.continuousOn
      (fun _ hs => P.point_mem_full_polygon k hs)

theorem exists_exteriorDensity_arm_bound {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (k : Piece) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 (P.length k),
      ‖jacobiExteriorDensity ha hb ht n k.1 (P.point k s)‖ ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn (P.continuousOn_exteriorDensity_arm ha hb ht n k)

private instance (L : ℝ) : IsFiniteMeasure (finiteSegmentJumpMeasure L) := by
  rw [show finiteSegmentJumpMeasure L = volume.restrict (Ioc 0 L) from finiteSegmentMeasure_eq L]
  exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

theorem memLp_exteriorDensity_arm {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (k : Piece) (i j : Fin 2) :
    MemLp (fun s => jacobiExteriorDensity ha hb ht n k.1 (P.point k s) i j)
      2 (finiteSegmentJumpMeasure (P.length k)) := by
  obtain ⟨C, hC⟩ := P.exists_exteriorDensity_arm_bound ha hb ht n k
  have hCont := (rhEntryCLM i j).continuous.comp_continuousOn
    (P.continuousOn_exteriorDensity_arm ha hb ht n k)
  have hIoc : ∀ᵐ s : ℝ ∂finiteSegmentJumpMeasure (P.length k), s ∈ Ioc 0 (P.length k) := by
    rw [show finiteSegmentJumpMeasure (P.length k) = volume.restrict (Ioc 0 (P.length k))
      from finiteSegmentMeasure_eq _]
    exact ae_restrict_mem measurableSet_Ioc
  refine MemLp.of_bound ?_ C ?_
  · have hm := hCont.measurable_piecewise (g := fun _ => (0 : ℂ))
      continuousOn_const measurableSet_Icc
    apply hm.aestronglyMeasurable.congr
    filter_upwards [hIoc] with s hs
    exact Set.piecewise_eq_of_mem _ _ _ (Ioc_subset_Icc_self hs)
  · filter_upwards [hIoc] with s hs
    exact (norm_rhEntry_le _ _ _).trans (hC s (Ioc_subset_Icc_self hs))

/-- Concrete entrywise L² representatives of the physical Cauchy density. -/
theorem exists_exteriorDensityL2 {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) :
    ∃ f : (k : Piece) → Fin 2 → Fin 2 → FiniteSegmentL2 (P.length k),
      ∀ k i j, (f k i j : ℝ → ℂ) =ᵐ[finiteSegmentJumpMeasure (P.length k)]
        fun s => jacobiExteriorDensity ha hb ht n k.1 (P.point k s) i j := by
  refine ⟨fun k i j => (P.memLp_exteriorDensity_arm ha hb ht n k i j).toLp _, ?_⟩
  intro k i j
  exact (P.memLp_exteriorDensity_arm ha hb ht n k i j).coeFn_toLp

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
