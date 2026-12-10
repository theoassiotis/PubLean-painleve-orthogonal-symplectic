import PainleveOrthogonalSymplectic.JacobiRightCircleSymbol
import PainleveOrthogonalSymplectic.JacobiRightErrorZero
import PainleveOrthogonalSymplectic.JacobiFiniteErrorGluing
import PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Exact physical right-disk sectors, their finite opening/model-sector
coherence, and actual interval traces. These are geometric support facts
for S and P1, distinct from their already constructed matching-circle L∞ symbol. -/

open Filter Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 1200000

/-- The physical upper interior selected by the actual right model angle. -/
def jacobiRightUpperModelSector (N : ℕ) : Set ℂ :=
  {z | 0<z.im ∧ 2*Real.pi/3<(jacobiRightCoordinate N z).arg}

/-- The physical lower interior selected by the actual right model angle. -/
def jacobiRightLowerModelSector (N : ℕ) : Set ℂ :=
  {z | z.im<0 ∧ (jacobiRightCoordinate N z).arg< -2*Real.pi/3}

/-- Upper physical model-sector support inside the right endpoint disk. -/
def jacobiRightUpperDiskSector (r : ℝ) (N : ℕ) : Set ℂ :=
  Metric.ball (1:ℂ) r ∩ jacobiRightUpperModelSector N

/-- Lower physical model-sector support inside the right endpoint disk. -/
def jacobiRightLowerDiskSector (r : ℝ) (N : ℕ) : Set ℂ :=
  Metric.ball (1:ℂ) r ∩ jacobiRightLowerModelSector N

theorem disjoint_jacobiRightModelSectors (N : ℕ) :
    Disjoint (jacobiRightUpperModelSector N) (jacobiRightLowerModelSector N) := by
  rw [Set.disjoint_left]
  intro z hzU hzL
  exact (not_lt_of_ge hzU.1.le) hzL.1

/-- The right conformal map assigns the actual physical half-plane to
each model sector, uniformly for every positive finite degree. -/
theorem eventually_jacobiRightModelSector_physical :
    ∀ᶠ z in 𝓝 (1:ℂ), ∀ N : ℕ, 0<N → z.im≠0 →
      (z∈jacobiRightUpperModelSector N ↔ 2*Real.pi/3<(jacobiRightCoordinate N z).arg) ∧
      (z∈jacobiRightLowerModelSector N ↔ (jacobiRightCoordinate N z).arg< -2*Real.pi/3) := by
  filter_upwards [eventually_jacobiRightCoordinate_sides] with z hz N hN hzIm
  have hPi : 0<2*Real.pi/3 := by positivity
  constructor
  · refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    rcases lt_or_gt_of_ne hzIm with hNeg | hPos
    · have hArg := Complex.arg_neg_iff.mpr ((hz N hN).2 hNeg)
      linarith
    · exact hPos
  · refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    rcases lt_or_gt_of_ne hzIm with hNeg | hPos
    · exact hNeg
    · have hArg := Complex.arg_nonneg_iff.mpr ((hz N hN).1 hPos).le
      linarith

private theorem rightSector_diagonal_lower {w W p c : ℂ} (s : ℂ)
    (hw : w≠0) (hW : W≠0) (hp : p≠0) (hSq : W^2=c*w) :
    rhDiagonal p⁻¹ p * rhLower (s*((p^2)⁻¹/w)) =
      rhDiagonal W W⁻¹ * rhLower (s*c) * rhDiagonal W⁻¹ W * rhDiagonal p⁻¹ p := by
  have hc : c=W^2/w := (eq_div_iff hw).mpr hSq.symm
  rw [hc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhDiagonal,rhLower,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp

/-- Pointwise opening/sector coherence after the physical angle support
has been identified. -/
theorem jacobiRightOpeningFactor_coherent (a b : ℝ) {N : ℕ} (_hN : 0<N) {z : ℂ}
    (hzIm : z.im≠0)
    (hU : z∈jacobiRightUpperModelSector N ↔ 2*Real.pi/3<(jacobiRightCoordinate N z).arg)
    (hL : z∈jacobiRightLowerModelSector N ↔ (jacobiRightCoordinate N z).arg< -2*Real.pi/3) :
    rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) *
      jacobiRightOpeningFactor N a b (jacobiRightUpperModelSector N) (jacobiRightLowerModelSector N) z =
      rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
        rhSectorFactor b (jacobiRightCoordinate N z) *
        rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
        rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) := by
  classical
  have hz : z∈jacobiOuterDomain := Or.inl hzIm
  have hW := jacobiRightSzegoRoot_ne_zero a b (jacobiOuterDomain_ne_zero hz) (jacobiOuterDomain_ne_one hz)
  have hw := jacobiLensWeight_ne_zero a b hz
  have hp := pow_ne_zero N (jacobiPhi_ne_zero z)
  have hDecay : jacobiLensDecay N a b z = ((jacobiPhi z^N)^2)⁻¹/jacobiLensWeight a b z := by
    rw [jacobiLensDecay,jacobiLensPhase_eq_jacobiPhi hz,show 2*N=N*2 by omega,pow_mul]
  by_cases hUpper : 2*Real.pi/3<(jacobiRightCoordinate N z).arg
  · have hPhys := (hU.mpr hUpper).1
    have hSq : jacobiRightSzegoRoot a b z^2 = rhPhase b * jacobiLensWeight a b z :=
      jacobiRightSzegoRoot_sq_upper a b hPhys
    simp only [jacobiRightOpeningFactor,ite_eq_left (hU.mpr hUpper),rhSectorFactor,ite_eq_left hUpper,hDecay]
    simpa only [neg_one_mul] using rightSector_diagonal_lower (-1) hw hW hp hSq
  · by_cases hLower : (jacobiRightCoordinate N z).arg< -2*Real.pi/3
    · have hPhys := (hL.mpr hLower).1
      have hSq : jacobiRightSzegoRoot a b z^2 = rhPhase (-b) * jacobiLensWeight a b z :=
        jacobiRightSzegoRoot_sq_lower a b hPhys
      simp only [jacobiRightOpeningFactor,ite_eq_right (mt hU.mp hUpper),ite_eq_left (hL.mpr hLower),
        rhSectorFactor,ite_eq_right hUpper,ite_eq_left hLower,hDecay]
      simpa only [one_mul] using rightSector_diagonal_lower 1 hw hW hp hSq
    · simp only [jacobiRightOpeningFactor,ite_eq_right (mt hU.mp hUpper),ite_eq_right (mt hL.mp hLower),
        rhSectorFactor,ite_eq_right hUpper,ite_eq_right hLower,mul_one]
      rw [rhDiagonal_mul_diagonal,mul_inv_cancel₀ hW,inv_mul_cancel₀ hW]
      simp [rhDiagonal]

/-- The exact concrete physical model sectors satisfy the opening/sector
identity near one for every positive rank. -/
theorem eventually_jacobiRightOpeningFactor_coherent (a b : ℝ) :
    ∀ᶠ z in 𝓝 (1:ℂ), ∀ N : ℕ, 0<N → z.im≠0 →
      rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) *
        jacobiRightOpeningFactor N a b (jacobiRightUpperModelSector N) (jacobiRightLowerModelSector N) z =
        rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
          rhSectorFactor b (jacobiRightCoordinate N z) *
          rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
          rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) := by
  filter_upwards [eventually_jacobiRightModelSector_physical] with z hz N hN hzIm
  exact jacobiRightOpeningFactor_coherent a b hN hzIm (hz N hN hzIm).1 (hz N hN hzIm).2

/-- Exact local membership agreement required of a global finite lens.
This is a physical support condition, with no matrix or asymptotic premise. -/
def JacobiRightModelSectorSupport (N : ℕ) (upper lower : Set ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (1:ℂ), z.im≠0 →
    (z∈upper ↔ z∈jacobiRightUpperModelSector N) ∧
    (z∈lower ↔ z∈jacobiRightLowerModelSector N)

/-- The literal disk model sectors satisfy the physical support interface. -/
theorem jacobiRightDiskSector_support {r : ℝ} (hr : 0<r) (N : ℕ) :
    JacobiRightModelSectorSupport N (jacobiRightUpperDiskSector r N) (jacobiRightLowerDiskSector r N) := by
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) hr] with z hz _hzIm
  simp only [jacobiRightUpperDiskSector,jacobiRightLowerDiskSector,mem_inter_iff,hz,true_and,and_self]

/-- An actual global lens with the exact local disk support inherits the
model-sector coherence; no opening-factor identity is assumed. -/
theorem eventually_jacobiRightOpeningFactor_coherent_of_support (a b : ℝ) {N : ℕ} (hN : 0<N)
    {upper lower : Set ℂ} (hSupport : JacobiRightModelSectorSupport N upper lower) :
    ∀ᶠ z in 𝓝 (1:ℂ), z.im≠0 →
      rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) * jacobiRightOpeningFactor N a b upper lower z =
        rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
          rhSectorFactor b (jacobiRightCoordinate N z) *
          rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
          rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) := by
  filter_upwards [hSupport,eventually_jacobiRightOpeningFactor_coherent a b] with z hz hCoherent hzIm
  have hOpening : jacobiRightOpeningFactor N a b upper lower z =
      jacobiRightOpeningFactor N a b (jacobiRightUpperModelSector N) (jacobiRightLowerModelSector N) z := by
    classical
    by_cases hu : z∈upper
    · simp only [jacobiRightOpeningFactor,ite_eq_left hu,ite_eq_left ((hz hzIm).1.mp hu)]
    · have hu' : z∉jacobiRightUpperModelSector N := mt (hz hzIm).1.mpr hu
      by_cases hl : z∈lower
      · simp only [jacobiRightOpeningFactor,ite_eq_right hu,ite_eq_right hu',ite_eq_left hl,ite_eq_left ((hz hzIm).2.mp hl)]
      · have hl' : z∉jacobiRightLowerModelSector N := mt (hz hzIm).2.mpr hl
        simp only [jacobiRightOpeningFactor,ite_eq_right hu,ite_eq_right hu',ite_eq_right hl,ite_eq_right hl']
  rw [hOpening]
  exact hCoherent N hN hzIm

/-- In particular the concrete physical right-disk sectors have exact
opening/model-sector coherence. -/
theorem eventually_jacobiRightDiskOpeningFactor_coherent (a b : ℝ) {r : ℝ} (hr : 0<r)
    {N : ℕ} (hN : 0<N) :
    ∀ᶠ z in 𝓝 (1:ℂ), z.im≠0 →
      rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) *
        jacobiRightOpeningFactor N a b (jacobiRightUpperDiskSector r N) (jacobiRightLowerDiskSector r N) z =
        rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
          rhSectorFactor b (jacobiRightCoordinate N z) *
          rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
          rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) :=
  eventually_jacobiRightOpeningFactor_coherent_of_support a b hN (jacobiRightDiskSector_support hr N)

/-- Actual finite right endpoint removability for the full range b>-1,
using only holomorphic gluing and the exact physical lens support. -/
theorem jacobiRightError_removable_of_modelSectorSupport {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0<t) (n : ℕ) (upper lower : Set ℂ)
    (hSupport : JacobiRightModelSectorSupport (n+1) upper lower)
    {R : ℂ → RHMatrix} {δ₀ : ℝ} (hδ₀ : 0<δ₀)
    (hAnalytic : DifferentiableOn ℂ R (Metric.ball (1:ℂ) δ₀ \ {1}))
    (hGlue : ∀ z ∈ Metric.ball (1:ℂ) δ₀ \ {1}, z.im≠0 →
      R z = jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹) :
    ∃ δ>(0:ℝ), δ≤δ₀ ∧ DifferentiableOn ℂ
      (Function.update R 1 (limUnder (𝓝[≠] (1:ℂ)) R)) (Metric.ball (1:ℂ) δ) := by
  have hCoherent := eventually_jacobiRightOpeningFactor_coherent_of_support a b (Nat.succ_pos n) hSupport
  rcases lt_trichotomy b 0 with hNeg | hZero | hPos
  · exact jacobiRightError_removable_of_coherent_negative ha hb hNeg ht n upper lower hδ₀ hAnalytic hGlue hCoherent
  · exact jacobiRightError_removable_of_coherent_zero ha hb hZero ht n upper lower hδ₀ hAnalytic hGlue hCoherent
  · exact jacobiRightError_removable_of_coherent_positive ha hb hPos ht n upper lower hδ₀ hAnalytic hGlue hCoherent

/-- The actual error for the literal right-disk sectors is removable for
all integrable right shapes; there is no remaining sector-coherence premise. -/
theorem jacobiRightError_removable_disk {a b t r : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0<t) (hr : 0<r) (n : ℕ)
    {R : ℂ → RHMatrix} {δ₀ : ℝ} (hδ₀ : 0<δ₀)
    (hAnalytic : DifferentiableOn ℂ R (Metric.ball (1:ℂ) δ₀ \ {1}))
    (hGlue : ∀ z ∈ Metric.ball (1:ℂ) δ₀ \ {1}, z.im≠0 →
      R z = jacobiLensS ha hb ht.le n (jacobiRightUpperDiskSector r (n+1)) (jacobiRightLowerDiskSector r (n+1)) z *
        (jacobiRightLocalParametrix a b (n+1) z)⁻¹) :
    ∃ δ>(0:ℝ), δ≤δ₀ ∧ DifferentiableOn ℂ
      (Function.update R 1 (limUnder (𝓝[≠] (1:ℂ)) R)) (Metric.ball (1:ℂ) δ) :=
  jacobiRightError_removable_of_modelSectorSupport ha hb ht n _ _
    (jacobiRightDiskSector_support hr (n+1)) hδ₀ hAnalytic hGlue

private theorem rightSector_eventually_lt_iff {f : ℂ → ℝ} {z : ℂ} {c : ℝ}
    (hf : ContinuousAt f z) (hc : f z≠c) :
    ∀ᶠ w in 𝓝 z, (c<f w ↔ c<f z) := by
  by_cases h : c<f z
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with w hw
    exact iff_of_true hw h
  · have hzc : f z<c := lt_of_le_of_ne (le_of_not_gt h) hc
    filter_upwards [hf.eventually (gt_mem_nhds hzc)] with w hw
    exact iff_of_false (not_lt_of_ge hw.le) h

private theorem rightSector_arg_ne {ξ : ℂ} (hξ : ξ∈rhDomain) (j : Fin 3) : ξ.arg≠rhRayAngle j := by
  intro he
  apply hξ.2 j
  refine ⟨‖ξ‖,norm_pos_iff.mpr hξ.1,?_⟩
  rw [rhRayDir,←he,Complex.norm_mul_exp_arg_mul_I]

/-- At an off-ray, nonreal point the actual model-sector memberships are
locally constant. In particular these are the same sectors on both sides
of a matching circle away from its attachment angles. -/
theorem eventually_jacobiRightModelSector_mem_iff {N : ℕ} {z : ℂ}
    (hzIm : z.im≠0) (hC : ContinuousAt (jacobiRightCoordinate N) z)
    (hξ : jacobiRightCoordinate N z∈rhDomain) :
    ∀ᶠ w in 𝓝 z,
      (w∈jacobiRightUpperModelSector N ↔ z∈jacobiRightUpperModelSector N) ∧
      (w∈jacobiRightLowerModelSector N ↔ z∈jacobiRightLowerModelSector N) := by
  have hArg : ContinuousAt (fun w => (jacobiRightCoordinate N w).arg) z :=
    (Complex.continuousAt_arg (slit_of_mem_rhDomain hξ)).comp hC
  have hUpper : (jacobiRightCoordinate N z).arg≠2*Real.pi/3 := by
    simpa only [rhRayAngle,Matrix.cons_val_zero] using rightSector_arg_ne hξ 0
  have hLower : (jacobiRightCoordinate N z).arg≠ -2*Real.pi/3 := by
    simpa [rhRayAngle] using rightSector_arg_ne hξ 2
  have hImU := rightSector_eventually_lt_iff Complex.continuous_im.continuousAt hzIm
  have hImL := rightSector_eventually_lt_iff (f := fun w : ℂ => -w.im) (z := z) (c := 0)
    Complex.continuous_im.continuousAt.neg (by simpa using neg_ne_zero.mpr hzIm)
  have hArgU := rightSector_eventually_lt_iff hArg hUpper
  have hArgL := rightSector_eventually_lt_iff (f := fun w => -(jacobiRightCoordinate N w).arg)
    (z := z) (c := 2*Real.pi/3) hArg.neg (by intro h; apply hLower; linarith)
  filter_upwards [hImU,hImL,hArgU,hArgL] with w hwU hwL haU haL
  constructor
  · exact and_congr hwU haU
  · simpa only [jacobiRightLowerModelSector,mem_ofPred_eq,neg_pos,lt_neg,neg_div,neg_mul] using and_congr hwL haL

/-- Full upper/lower approach to a negative model point enters precisely
the physical upper/lower right interiors. -/
theorem jacobiRightModelSectors_interval_support_of_coordinate {N : ℕ} {x r : ℝ}
    (hr : 0<r) (hCont : ContinuousAt (jacobiRightCoordinate N) (x:ℂ))
    (hValue : jacobiRightCoordinate N (x:ℂ)= -(r:ℂ))
    (hSides : ∀ᶠ z in 𝓝 (x:ℂ),
      (0<z.im → 0<(jacobiRightCoordinate N z).im) ∧
      (z.im<0 → (jacobiRightCoordinate N z).im<0)) :
    (∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), z∈jacobiRightUpperModelSector N) ∧
    (∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ),
      z∉jacobiRightUpperModelSector N ∧ z∈jacobiRightLowerModelSector N) := by
  have hUp : Tendsto (jacobiRightCoordinate N) (𝓝[{z : ℂ | 0<z.im}] (x:ℂ))
      (𝓝[{z : ℂ | 0<z.im}] (-(r:ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [hValue] using hCont.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [hSides.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hIm
    exact hz.1 hIm
  have hLo : Tendsto (jacobiRightCoordinate N) (𝓝[{z : ℂ | z.im<0}] (x:ℂ))
      (𝓝[{z : ℂ | z.im<0}] (-(r:ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [hValue] using hCont.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [hSides.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hIm
    exact hz.2 hIm
  have hArgU : Tendsto Complex.arg (𝓝[{z : ℂ | 0<z.im}] (-(r:ℂ))) (𝓝 Real.pi) :=
    (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using hr) (by simp)).mono_left
      (nhdsWithin_mono _ (show {z : ℂ | 0<z.im} ⊆ {z : ℂ | 0≤z.im} from fun z hz => (show 0<z.im from hz).le))
  have hArgL : Tendsto Complex.arg (𝓝[{z : ℂ | z.im<0}] (-(r:ℂ))) (𝓝 (-Real.pi)) :=
    Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (by simpa using hr) (by simp)
  constructor
  · filter_upwards [(hArgU.comp hUp).eventually (lt_mem_nhds (by linarith [Real.pi_pos] : 2*Real.pi/3<Real.pi)),
      self_mem_nhdsWithin] with z hz hIm
    exact ⟨hIm,hz⟩
  · filter_upwards [(hArgL.comp hLo).eventually (gt_mem_nhds (by linarith [Real.pi_pos] : -Real.pi< -2*Real.pi/3)),
      self_mem_nhdsWithin] with z hz hIm
    exact ⟨fun h => (not_lt_of_ge h.1.le) hIm, hIm,hz⟩

/-- A single left neighbourhood of the physical endpoint has the full
upper/lower interior support, for every positive finite degree. -/
theorem eventually_jacobiRightModelSectors_interval_support :
    ∀ᶠ x : ℝ in 𝓝[<] 1, ∀ N : ℕ, 0<N →
      (∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), z∈jacobiRightUpperModelSector N) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ),
        z∉jacobiRightUpperModelSector N ∧ z∈jacobiRightLowerModelSector N) := by
  have hAt : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 1) (𝓝 (1:ℂ)) := by
    exact_mod_cast (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have hReflect : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    have hC : Continuous (fun x : ℝ => 1-x) := by fun_prop
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [sub_self] using (hC.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0<1-x
    exact sub_pos.mpr (show x<1 from hx)
  filter_upwards [hAt.eventually analyticAt_jacobiConformalPhaseRight.eventually_analyticAt,
    hAt.eventually eventually_jacobiRightCoordinate_sides.eventually_nhds,
    hReflect.eventually jacobiConformalPhase_upperCut,self_mem_nhdsWithin]
    with x hAnalytic hSides hCut hx N hN
  change x<1 at hx
  let r : ℝ := -(N:ℝ)^2*jacobiHardEdgeCoordinate (1-x)
  have hr : 0<r := by
    dsimp [r]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (pow_pos (Nat.cast_pos.mpr hN) 2))
      (jacobiHardEdgeCoordinate_neg (sub_pos.mpr hx))
  apply jacobiRightModelSectors_interval_support_of_coordinate hr (analyticAt_const.mul hAnalytic).continuousAt
  · dsimp [jacobiRightCoordinate,jacobiConformalPhaseRight]
    rw [show (1:ℂ)-(x:ℂ)=((1-x:ℝ):ℂ) by push_cast; rfl,hCut]
    dsimp [r]
    push_cast
    ring
  · filter_upwards [hSides] with z hz
    exact hz N hN

/-- The exact local membership interface gives actual full interval
support for any global finite lens. -/
theorem eventually_jacobiRightSectorSupport_interval {N : ℕ} (hN : 0<N)
    {upper lower : Set ℂ} (hSupport : JacobiRightModelSectorSupport N upper lower) :
    ∀ᶠ x : ℝ in 𝓝[<] 1,
      (∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), z∈upper) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ), z∉upper ∧ z∈lower) := by
  have hAt : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 1) (𝓝 (1:ℂ)) := by
    exact_mod_cast (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_jacobiRightModelSectors_interval_support,hAt.eventually hSupport.eventually_nhds]
    with x hModel hSupportNear
  obtain ⟨hU,hL⟩ := hModel N hN
  constructor
  · filter_upwards [hU,hSupportNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hs hIm
    exact (hs hIm.ne').1.mpr hz
  · filter_upwards [hL,hSupportNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hs hIm
    exact ⟨mt (hs hIm.ne).1.mp hz.1,(hs hIm.ne).2.mpr hz.2⟩

/-- The literal right disk sectors in particular reach both sides of the
physical interval with the correct finite opening signs. -/
theorem eventually_jacobiRightDiskSectors_interval {N : ℕ} (hN : 0<N) {r : ℝ} (hr : 0<r) :
    ∀ᶠ x : ℝ in 𝓝[<] 1,
      (∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), z∈jacobiRightUpperDiskSector r N) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ),
        z∉jacobiRightUpperDiskSector r N ∧ z∈jacobiRightLowerDiskSector r N) :=
  eventually_jacobiRightSectorSupport_interval hN (jacobiRightDiskSector_support hr N)

/-- Exact right-circle sector order relative to the actual inverse-ray
attachments. This is the reflected checked left-circle angle-order theorem. -/
theorem exists_jacobiRightCircle_sector_iff :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ {N : ℕ}, 0<N →
      (∀ {u z : ℂ}, u∈Metric.sphere (1:ℂ) r → z∈Metric.sphere (1:ℂ) r →
        0<u.im → 0<z.im → jacobiRightCoordinate N u∈rhRay 0 →
        (2*Real.pi/3<(jacobiRightCoordinate N z).arg ↔ z.re<u.re)) ∧
      (∀ {l z : ℂ}, l∈Metric.sphere (1:ℂ) r → z∈Metric.sphere (1:ℂ) r →
        l.im<0 → z.im<0 → jacobiRightCoordinate N l∈rhRay 2 →
        ((jacobiRightCoordinate N z).arg< -2*Real.pi/3 ↔ z.re<l.re)) := by
  obtain ⟨δ,hδ,hLeft⟩ := exists_jacobiLeftCircle_sector_iff
  refine ⟨δ,hδ,fun r hr N hN => ⟨?_,?_⟩⟩
  · intro u z hu hz huIm hzIm huRay
    have huSphere : 1-u∈Metric.sphere (0:ℂ) r := by
      simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero,norm_sub_rev] using hu
    have hzSphere : 1-z∈Metric.sphere (0:ℂ) r := by
      simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero,norm_sub_rev] using hz
    have huRay' : jacobiLocalCoordinate N (1-u)∈rhRay 0 := huRay
    have h := (hLeft r hr hN).2 huSphere hzSphere
      (by simpa using neg_neg_of_pos huIm) (by simpa using neg_neg_of_pos hzIm) huRay'
    change (2*Real.pi/3<(jacobiRightCoordinate N z).arg ↔ (1-u).re<(1-z).re) at h
    simp only [Complex.sub_re,Complex.one_re] at h
    exact h.trans (by constructor <;> intro hh <;> linarith)
  · intro l z hl hz hlIm hzIm hlRay
    have hlSphere : 1-l∈Metric.sphere (0:ℂ) r := by
      simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero,norm_sub_rev] using hl
    have hzSphere : 1-z∈Metric.sphere (0:ℂ) r := by
      simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero,norm_sub_rev] using hz
    have hlRay' : jacobiLocalCoordinate N (1-l)∈rhRay 2 := hlRay
    have h := (hLeft r hr hN).1 hlSphere hzSphere
      (by simpa using neg_pos.mpr hlIm) (by simpa using neg_pos.mpr hzIm) hlRay'
    change ((jacobiRightCoordinate N z).arg< -2*Real.pi/3 ↔ (1-l).re<(1-z).re) at h
    simp only [Complex.sub_re,Complex.one_re] at h
    exact h.trans (by constructor <;> intro hh <;> linarith)

private theorem rightInterval_det_limit {l : Filter ℂ} [NeBot l]
    {P : ℂ → RHMatrix} {A : RHMatrix} (hP : Tendsto P l (𝓝 A))
    (hDet : ∀ᶠ z in l, (P z).det=1) : A.det=1 := by
  have hDT : Tendsto (fun z => (P z).det) l (𝓝 A.det) :=
    (continuous_id.matrix_det.tendsto A).comp hP
  have hOne : Tendsto (fun z => (P z).det) l (𝓝 (1:ℂ)) :=
    tendsto_const_nhds.congr' (by filter_upwards [hDet] with z hz; exact hz.symm)
  exact tendsto_nhds_unique hDT hOne

/-- The actual finite error has a common full upper/lower interval trace
near the right endpoint whenever the global lens has the physical model
sector support. No parametrix trace or determinant premise is supplied. -/
theorem eventually_jacobiFiniteError_right_interval_common_trace {a b t r : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (hr : 0<r) (hrHalf : r<1/2)
    (n : ℕ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ)
    (hSupport : JacobiRightModelSectorSupport (n+1) upper lower) :
    ∀ᶠ x : ℝ in 𝓝[<] 1, ∃ Q : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
        (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 Q) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
        (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 Q) := by
  have hN : 0<n+1 := Nat.succ_pos n
  have hAt : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 1) (𝓝 (1:ℂ)) := by
    exact_mod_cast (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have hNormNear : ∀ᶠ z : ℂ in 𝓝 1, r<‖z‖ :=
    continuous_norm.continuousAt.eventually (lt_mem_nhds (by norm_num; linarith))
  have hSelect : ∀ᶠ z in 𝓝 (1:ℂ), jacobiFiniteErrorParametrix a b r (n+1) Ψ z =
      jacobiRightLocalParametrix a b (n+1) z := by
    filter_upwards [hNormNear,Metric.ball_mem_nhds (1:ℂ) hr] with z hzNorm hzRight
    have hzNot : z∉Metric.ball (0:ℂ) r := by
      intro hz
      have hzr : ‖z‖<r := by simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hz
      linarith
    simp only [jacobiFiniteErrorParametrix,ite_eq_right hzNot,ite_eq_left hzRight]
  have hDet : ∀ᶠ z in 𝓝 (1:ℂ), z.im≠0 → (jacobiRightLocalParametrix a b (n+1) z).det=1 := by
    filter_upwards [eventually_det_jacobiRightLocal a hb,eventually_jacobiRightCoordinate_sides]
      with z hzDet hzSides hzIm
    have hξIm : (jacobiRightCoordinate (n+1) z).im≠0 := by
      rcases lt_or_gt_of_ne hzIm with hNeg | hPos
      · exact ((hzSides (n+1) hN).2 hNeg).ne
      · exact ((hzSides (n+1) hN).1 hPos).ne'
    exact hzDet (n+1) hN (Or.inl hzIm) (fun h0 => hξIm (by simp [h0]))
  have hPositive : ∀ᶠ x : ℝ in 𝓝[<] 1, 0<x :=
    (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_jacobiRightSectorSupport_interval hN hSupport,
    eventually_jacobiRightLocal_interval_jump a hb,hAt.eventually hSelect.eventually_nhds,
    hAt.eventually hDet.eventually_nhds,hPositive,self_mem_nhdsWithin]
    with x hSector hJump hSelectX hDetX hxPos hxLt
  obtain ⟨Pplus,Pminus,hPplus,hPminus,hPJump⟩ := hJump (n+1) hN
  have hDetUpper : ∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), (jacobiRightLocalParametrix a b (n+1) z).det=1 := by
    filter_upwards [hDetX.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hIm
    exact hz hIm.ne'
  have hDetLower : ∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ), (jacobiRightLocalParametrix a b (n+1) z).det=1 := by
    filter_upwards [hDetX.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hIm
    exact hz hIm.ne
  have : NeBot (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [Complex.closure_setOfPred_lt_im]; simp)
  have : NeBot (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [Complex.closure_setOfPred_im_lt]; simp)
  have hDp := rightInterval_det_limit hPplus hDetUpper
  have hDm := rightInterval_det_limit hPminus hDetLower
  exact jacobiFiniteError_interval_common_trace ha hb ht n ⟨hxPos,hxLt⟩ r Ψ upper lower
    hSector.1 hSector.2 (hSelectX.filter_mono nhdsWithin_le_nhds) (hSelectX.filter_mono nhdsWithin_le_nhds)
    hPplus hPminus hDetUpper hDetLower hDp hDm hPJump

/-- The actual error for the concrete right-disk sectors has matching full
interval traces, with no local-support or model-trace premise. -/
theorem eventually_jacobiFiniteError_rightDisk_interval_common_trace {a b t r : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (hr : 0<r) (hrHalf : r<1/2)
    (n : ℕ) (Ψ : ℂ → RHMatrix) :
    ∀ᶠ x : ℝ in 𝓝[<] 1, ∃ Q : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ (jacobiRightUpperDiskSector r (n+1)) (jacobiRightLowerDiskSector r (n+1)))
        (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 Q) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ (jacobiRightUpperDiskSector r (n+1)) (jacobiRightLowerDiskSector r (n+1)))
        (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 Q) :=
  eventually_jacobiFiniteError_right_interval_common_trace ha hb ht hr hrHalf n Ψ _ _
    (jacobiRightDiskSector_support hr (n+1))

end
end PainleveOrthogonalSymplectic
