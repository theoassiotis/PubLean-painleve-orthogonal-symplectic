module

public import PainleveOrthogonalSymplectic.Statements
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Uniqueness of the model RH function and its first asymptotic coefficient.
Full one-sided traces give a continuous quotient extension. Morera gluing
across each supporting line makes it entire, and the uniform infinity
normalization and Liouville's theorem identify it with the identity matrix.
Existence of the RH solution remains a separate construction. -/

open Filter Set
open scoped Topology Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

section StraightLineGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def rectangleBoundary (f : ℂ → E) (z w : ℂ) : E :=
  (∫ t : ℝ in z.re..w.re, f (t + z.im * Complex.I)) -
    (∫ t : ℝ in z.re..w.re, f (t + w.im * Complex.I)) +
    Complex.I • (∫ t : ℝ in z.im..w.im, f (w.re + t * Complex.I)) -
    Complex.I • (∫ t : ℝ in z.im..w.im, f (z.re + t * Complex.I))

private theorem rectangleBoundary_eq_zero_one_side (f : ℂ → E) (z w : ℂ) (c : ℝ)
    (hc : ContinuousOn f (Complex.Rectangle z w))
    (hd : ∀ p ∈ Complex.Rectangle z w, p.im ≠ c → DifferentiableAt ℂ f p)
    (hside : c ≤ min z.im w.im ∨ max z.im w.im ≤ c) :
    rectangleBoundary f z w = 0 := by
  apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w hc
  intro p hp
  have hp' : p ∈ Complex.Rectangle z w :=
    ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  apply (hd p hp' ?_).differentiableWithinAt
  rcases hside with h | h
  · exact ((h.trans_lt hp.2.1).ne')
  · exact ((hp.2.2.trans_le h).ne)

/-- Cauchy-Goursat across a horizontal line, obtained by splitting a rectangle
at that line. Continuity on the rectangle is the only boundary regularity used. -/
theorem rectangleBoundary_eq_zero_of_off_horizontal (f : ℂ → E) (z w : ℂ) (c : ℝ)
    (hc : ContinuousOn f (Complex.Rectangle z w))
    (hd : ∀ p ∈ Complex.Rectangle z w, p.im ≠ c → DifferentiableAt ℂ f p) :
    (∫ t : ℝ in z.re..w.re, f (t + z.im * Complex.I)) -
      (∫ t : ℝ in z.re..w.re, f (t + w.im * Complex.I)) +
      Complex.I • (∫ t : ℝ in z.im..w.im, f (w.re + t * Complex.I)) -
      Complex.I • (∫ t : ℝ in z.im..w.im, f (z.re + t * Complex.I)) = 0 := by
  change rectangleBoundary f z w = 0
  by_cases hs : c ≤ min z.im w.im ∨ max z.im w.im ≤ c
  · exact rectangleBoundary_eq_zero_one_side f z w c hc hd hs
  have hcross : c ∈ uIcc z.im w.im := by
    constructor <;> push Not at hs <;> exact le_of_lt (by tauto)
  let u : ℂ := z.re + c * Complex.I
  let v : ℂ := w.re + c * Complex.I
  have hsub₁ : Complex.Rectangle z v ⊆ Complex.Rectangle z w := by
    intro p hp
    exact ⟨by simpa [v] using hp.1,
      uIcc_subset_uIcc_left hcross (by simpa [v] using hp.2)⟩
  have hsub₂ : Complex.Rectangle u w ⊆ Complex.Rectangle z w := by
    intro p hp
    exact ⟨by simpa [u] using hp.1,
      uIcc_subset_uIcc_right hcross (by simpa [u] using hp.2)⟩
  have h₁ := rectangleBoundary_eq_zero_one_side f z v c (hc.mono hsub₁)
    (fun p hp => hd p (hsub₁ hp)) (by
      simp only [v, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      rcases le_total c z.im with h | h
      · exact Or.inl (le_min h le_rfl)
      · exact Or.inr (max_le h le_rfl))
  have h₂ := rectangleBoundary_eq_zero_one_side f u w c (hc.mono hsub₂)
    (fun p hp => hd p (hsub₂ hp)) (by
      simp only [u, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      rcases le_total c w.im with h | h
      · exact Or.inl (le_min le_rfl h)
      · exact Or.inr (max_le le_rfl h))
  have hv (s : ℝ) (hs : s ∈ uIcc z.re w.re) :
      (∫ t : ℝ in z.im..c, f (s + t * Complex.I)) +
        (∫ t : ℝ in c..w.im, f (s + t * Complex.I)) =
          ∫ t : ℝ in z.im..w.im, f (s + t * Complex.I) := by
    have hcv : ContinuousOn (fun t : ℝ => f (s + t * Complex.I)) (uIcc z.im w.im) :=
      hc.comp (by fun_prop) (by
        intro t ht
        exact ⟨by simpa using hs, by simpa using ht⟩)
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hcv.mono (uIcc_subset_uIcc_left hcross)).intervalIntegrable)
      ((hcv.mono (uIcc_subset_uIcc_right hcross)).intervalIntegrable)
  have hz := hv z.re left_mem_uIcc
  have hw := hv w.re right_mem_uIcc
  simp only [rectangleBoundary, u, v, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at h₁ h₂ ⊢
  rw [← hz, ← hw, smul_add, smul_add]
  have hsum := congrArg₂ (fun a b : E => a + b) h₁ h₂
  simp only [add_zero] at hsum
  convert hsum using 1
  abel

/-- Morera gluing across a horizontal line on an arbitrary open set. -/
theorem differentiableOn_of_continuousOn_off_horizontal [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn f U) (c : ℝ)
    (hd : ∀ p ∈ U, p.im ≠ c → DifferentiableAt ℂ f p) :
    DifferentiableOn ℂ f U := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_, hc⟩
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  exact rectangleBoundary_eq_zero_of_off_horizontal f z w c (hc.mono hzw)
    (fun p hp => hd p (hzw hp))

/-- The same Morera gluing statement for any nondegenerate affine straight line.
The coordinate `((p - ξ) / d).im = 0` describes the line through `ξ` with
direction `d`; no assumptions on the angle of that direction are needed. -/
theorem differentiableOn_of_continuousOn_off_affine_line [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn f U)
    (ξ d : ℂ) (hd₀ : d ≠ 0)
    (hd : ∀ p ∈ U, ((p - ξ) / d).im ≠ 0 → DifferentiableAt ℂ f p) :
    DifferentiableOn ℂ f U := by
  let T : ℂ → ℂ := fun w => ξ + d * w
  let S : ℂ → ℂ := fun p => (p - ξ) / d
  let g : ℂ → E := f ∘ T
  have hT : Differentiable ℂ T := by dsimp [T]; fun_prop
  have hS : Differentiable ℂ S := (differentiable_id.sub_const ξ).div_const d
  have hST (w : ℂ) : S (T w) = w := by
    dsimp [S, T]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd₀]
  have hTS (p : ℂ) : T (S p) = p := by
    dsimp [T, S]
    rw [mul_div_cancel₀ _ hd₀]
    abel
  have hV : IsOpen (T ⁻¹' U) := hU.preimage hT.continuous
  have hg : DifferentiableOn ℂ g (T ⁻¹' U) :=
    differentiableOn_of_continuousOn_off_horizontal hV
      (hc.comp hT.continuous.continuousOn (fun _ hp => hp)) 0 (by
        intro w hw hwi
        have hfd := hd (T w) hw (by
          change (S (T w)).im ≠ 0
          rw [hST]
          exact hwi)
        exact hfd.comp w (hT w))
  intro p hp
  have hpV : S p ∈ T ⁻¹' U := by simpa only [mem_preimage, hTS] using hp
  have hcomp := (hg.differentiableAt (hV.mem_nhds hpV)).comp p (hS p)
  have heq : g ∘ S = f := by
    funext q
    exact congrArg f (hTS q)
  rw [heq] at hcomp
  exact hcomp.differentiableWithinAt

end StraightLineGluing

theorem det_rhUpper (c : ℂ) : (rhUpper c).det = 1 := by
  simp [rhUpper, Matrix.det_fin_two]

theorem det_rhLower (c : ℂ) : (rhLower c).det = 1 := by
  simp [rhLower, Matrix.det_fin_two]

theorem det_rhDiagonal (c d : ℂ) : (rhDiagonal c d).det = c * d := by
  simp [rhDiagonal, Matrix.det_fin_two]

theorem det_rhJump (a : ℝ) (j : Fin 3) : (rhJump a j).det = 1 := by
  fin_cases j <;> simp [rhJump, rhLower, Matrix.det_fin_two]

theorem det_rhSectorFactor (a : ℝ) (ξ : ℂ) : (rhSectorFactor a ξ).det = 1 := by
  unfold rhSectorFactor
  split_ifs <;> simp [det_rhLower]

theorem det_rhOriginFactor (a x : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (rhOriginFactor a x ξ).det = 1 := by
  have hp : ξ ^ ((a : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  simp only [rhOriginFactor, Matrix.det_mul, det_rhUpper, det_rhDiagonal,
    det_rhSectorFactor, one_mul, mul_one]
  rw [show -(a : ℂ) / 2 = -((a : ℂ) / 2) by ring, Complex.cpow_neg,
    mul_inv_cancel₀ hp, mul_one]
  rw [show -(x : ℂ) / ξ = -((x : ℂ) / ξ) by ring, Complex.exp_neg,
    mul_inv_cancel₀ (Complex.exp_ne_zero _)]

def rhEntryCLM (i j : Fin 2) : RHMatrix →L[ℂ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

theorem analyticAt_rhDet {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {f : V → RHMatrix} {z : V} (hf : AnalyticAt 𝕜 f z) :
    AnalyticAt 𝕜 (fun w => (f w).det) z := by
  have he (i j : Fin 2) : AnalyticAt 𝕜 (fun w => f w i j) z :=
    ((rhEntryCLM i j).restrictScalars 𝕜).analyticAt _ |>.comp hf
  simpa only [Matrix.det_fin_two] using
    ((he 0 0).fun_mul (he 1 1)).fun_sub ((he 0 1).fun_mul (he 1 0))

theorem rhDomain_mul_pos {ξ : ℂ} (hξ : ξ ∈ rhDomain) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * ξ ∈ rhDomain := by
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨mul_ne_zero ht₀ hξ.1, fun j hj => hξ.2 j ?_⟩
  obtain ⟨r, hr, he⟩ := hj
  refine ⟨r / t, div_pos hr ht, ?_⟩
  apply mul_left_cancel₀ ht₀
  rw [he, Complex.ofReal_div]
  field_simp

theorem rhRay_im_eq_zero {j : Fin 3} {ξ : ℂ} (hξ : ξ ∈ rhRay j) :
    ((star (rhRayDir j)) * ξ).im = 0 := by
  obtain ⟨r, hr, rfl⟩ := hξ
  change ((starRingEnd ℂ) (rhRayDir j) * ((r : ℂ) * rhRayDir j)).im = 0
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem norm_rhRayDir (j : Fin 3) : ‖rhRayDir j‖ = 1 := by
  simp [rhRayDir, Complex.norm_exp]

theorem rhRayDir_mul_star (j : Fin 3) : rhRayDir j * star (rhRayDir j) = 1 := by
  change rhRayDir j * (starRingEnd ℂ) (rhRayDir j) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rhRayDir]
  norm_num

theorem rhRay_iff_coordinate (j : Fin 3) (z : ℂ) :
    z ∈ rhRay j ↔ ((star (rhRayDir j)) * z).im = 0 ∧
      0 < ((star (rhRayDir j)) * z).re := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h : star (rhRayDir j) * ((r : ℂ) * rhRayDir j) = (r : ℂ) := by
      calc
        _ = (r : ℂ) * (rhRayDir j * star (rhRayDir j)) := by ring
        _ = (r : ℂ) := by rw [rhRayDir_mul_star, mul_one]
    rw [h]
    exact ⟨rfl, hr⟩
  · rintro ⟨hi, hr⟩
    refine ⟨_, hr, ?_⟩
    have he : (((star (rhRayDir j) * z).re : ℝ) : ℂ) = star (rhRayDir j) * z := by
      apply Complex.ext
      · rfl
      · exact hi.symm
    rw [he]
    calc
      z = (rhRayDir j * star (rhRayDir j)) * z := by rw [rhRayDir_mul_star, one_mul]
      _ = star (rhRayDir j) * z * rhRayDir j := by ring

private def rhClosedRay (j : Fin 3) : Set ℂ :=
  {z | (star (rhRayDir j) * z).im = 0 ∧ 0 ≤ (star (rhRayDir j) * z).re}

private theorem isClosed_rhClosedRay (j : Fin 3) : IsClosed (rhClosedRay j) := by
  exact (isClosed_eq (by fun_prop : Continuous (fun z : ℂ => (star (rhRayDir j) * z).im))
      continuous_const).inter
    (isClosed_le continuous_const
      (by fun_prop : Continuous (fun z : ℂ => (star (rhRayDir j) * z).re)))

private theorem rhClosedRay_eq (j : Fin 3) : rhClosedRay j = rhRay j ∪ {0} := by
  ext z
  constructor
  · intro hz
    rcases eq_or_lt_of_le hz.2 with hr | hr
    · right
      have hzero : star (rhRayDir j) * z = 0 := by
        apply Complex.ext
        · exact hr.symm
        · exact hz.1
      have hdir : star (rhRayDir j) ≠ 0 := by simp [rhRayDir, Complex.exp_ne_zero]
      exact (mul_eq_zero.mp hzero).resolve_left hdir
    · exact Or.inl ((rhRay_iff_coordinate j z).mpr ⟨hz.1, hr⟩)
  · rintro (hz | rfl)
    · exact ⟨((rhRay_iff_coordinate j z).mp hz).1, ((rhRay_iff_coordinate j z).mp hz).2.le⟩
    · simp [rhClosedRay]

theorem arg_rhRayDir (j : Fin 3) : (rhRayDir j).arg = rhRayAngle j := by
  rw [rhRayDir, Complex.arg_exp_mul_I, toIocMod_eq_self]
  fin_cases j <;> simp [rhRayAngle] <;> constructor <;> linarith [Real.pi_pos]

theorem rhRay_arg {j : Fin 3} {z : ℂ} (hz : z ∈ rhRay j) : z.arg = rhRayAngle j := by
  obtain ⟨r, hr, rfl⟩ := hz
  rw [Complex.arg_real_mul _ hr, arg_rhRayDir]

theorem rhRay_disjoint {i j : Fin 3} (hij : i ≠ j) : Disjoint (rhRay i) (rhRay j) := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  have he := (rhRay_arg hzi).symm.trans (rhRay_arg hzj)
  fin_cases i <;> fin_cases j <;> norm_num [rhRayAngle] at he hij <;> linarith [Real.pi_pos]

theorem isOpen_rhDomain : IsOpen rhDomain := by
  have he : rhDomain = (⋂ j : Fin 3, (rhClosedRay j)ᶜ) := by
    ext z
    simp only [mem_iInter, mem_compl_iff, rhClosedRay_eq, mem_union, mem_singleton_iff, not_or]
    constructor
    · intro hz j
      exact ⟨hz.2 j, hz.1⟩
    · intro hz
      exact ⟨(hz 0).2, fun j => (hz j).1⟩
  rw [he]
  exact isOpen_iInter_of_finite fun j => (isClosed_rhClosedRay j).isOpen_compl

/-- The contour complement is dense; we use the smaller complement of the
three complete supporting lines to avoid any endpoint geometry. -/
theorem dense_rhDomain : Dense rhDomain := by
  let S (j : Fin 3) : Set ℂ := {z | ((star (rhRayDir j)) * z).im ≠ 0}
  have hdir (j : Fin 3) : star (rhRayDir j) ≠ 0 := by
    simp [rhRayDir, Complex.exp_ne_zero]
  have ho (j : Fin 3) : IsOpen (S j) := by
    exact isOpen_ne.preimage (by fun_prop)
  have hd (j : Fin 3) : Dense (S j) := by
    exact (dense_compl_singleton (0 : ℝ)).preimage
      (Complex.isOpenMap_im.comp (Homeomorph.mulLeft₀ _ (hdir j)).isOpenMap)
  have hS : Dense ((S 0 ∩ S 1) ∩ S 2) :=
    ((hd 0).inter_of_isOpen_right (hd 1) (ho 1)).inter_of_isOpen_right (hd 2) (ho 2)
  apply hS.mono
  intro z hz
  have hall (j : Fin 3) : z ∈ S j := by
    fin_cases j
    · exact hz.1.1
    · exact hz.1.2
    · exact hz.2
  refine ⟨?_, fun j h => hall j (rhRay_im_eq_zero h)⟩
  intro h
  have := hall 0
  simp [S, h] at this

/-- Uniform convergence on a dense set at infinity extends to the whole plane
for a continuous function. This supplies the boundary-ray part of Liouville. -/
theorem tendsto_cocompact_of_dense_restriction
    {E : Type*} [PseudoMetricSpace E] {f : ℂ → E} {c : E} {S : Set ℂ}
    (hS : Dense S) (hc : Continuous f)
    (hlim : Tendsto f (cocompact ℂ ⊓ 𝓟 S) (𝓝 c)) :
    Tendsto f (cocompact ℂ) (𝓝 c) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  have he := eventually_inf_principal.mp (hlim (ε / 2) (half_pos hε))
  rw [← Metric.cobounded_eq_cocompact] at he
  obtain ⟨R, _, hR⟩ := (Filter.hasBasis_cobounded_norm.mem_iff.mp he)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)] with z hz
  have hzcl : z ∈ closure ({w : ℂ | R < ‖w‖} ∩ S) :=
    hS.open_subset_closure_inter (isOpen_lt continuous_const continuous_norm) hz
  have hle : dist (f z) c ≤ ε / 2 :=
    le_on_closure (s := {w : ℂ | R < ‖w‖} ∩ S)
      (fun w hw => (hR (show R ≤ ‖w‖ from hw.1.le) hw.2).le)
      (hc.dist continuous_const).continuousOn continuousOn_const hzcl
  exact hle.trans_lt (half_lt_self hε)

/-- Determinant one follows from the exact origin normalization and analytic
continuation along each radial half-line. No contour gluing is needed here. -/
theorem ModelRH.det_eq_one {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hΨ : ModelRH a x Ψ C) {ξ : ℂ} (hξ : ξ ∈ rhDomain) : (Ψ ξ).det = 1 := by
  let f : ℝ → ℂ := fun t => (Ψ ((t : ℂ) * ξ)).det
  have hAn : AnalyticOnNhd ℝ f (Ioi 0) := by
    intro t ht
    have hlin : AnalyticAt ℝ (fun s : ℝ => (s : ℂ) * ξ) t :=
      (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
    exact AnalyticAt.comp (f := fun s : ℝ => (s : ℂ) * ξ)
      (analyticAt_rhDet (hΨ.analytic _ (rhDomain_mul_pos hξ ht))).restrictScalars hlin
  obtain ⟨δ, A, hδ, hA, hdetA, hfac⟩ := hΨ.origin
  let t₀ : ℝ := δ / (2 * ‖ξ‖)
  have hξnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ.1
  have ht₀ : 0 < t₀ := div_pos hδ (by positivity)
  have hsmall : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < t ∧ ‖(t : ℂ) * ξ‖ < δ := by
    apply (isOpen_lt continuous_const continuous_id).eventually_mem ht₀ |>.and
    have hcont : Continuous (fun t : ℝ => ‖(t : ℂ) * ξ‖) := by fun_prop
    apply (isOpen_lt hcont continuous_const).eventually_mem
    change ‖(t₀ : ℂ) * ξ‖ < δ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.le]
    dsimp [t₀]
    field_simp
    linarith
  have heq : f =ᶠ[𝓝 t₀] fun _ => (1 : ℂ) := by
    filter_upwards [hsmall] with t ht
    have hdom := rhDomain_mul_pos hξ ht.1
    have hball : (t : ℂ) * ξ ∈ Metric.ball 0 δ := by simpa using ht.2
    change (Ψ ((t : ℂ) * ξ)).det = 1
    rw [hfac _ ⟨hdom, hball⟩, Matrix.det_mul, hdetA _ hball,
      det_rhOriginFactor a x hdom.1, mul_one]
  have hEq := hAn.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_Ioi ht₀ heq (show (1 : ℝ) ∈ Ioi 0 by norm_num)
  simpa [f] using hEq

theorem det_rhInfinityNormalizer {ξ : ℂ} (hξ : ξ ≠ 0) :
    (rhInfinityNormalizer ξ).det = 1 := by
  have hp : ξ ^ (1 / 4 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  have hmiddle :
      (((↑((Real.sqrt 2)⁻¹) : ℂ) • !![1, -Complex.I; -Complex.I, 1]) : RHMatrix).det = 1 := by
    rw [Matrix.det_smul, Matrix.det_fin_two]
    norm_num only [Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const, neg_mul_neg, Complex.I_mul_I, one_mul,
      sub_neg_eq_add, one_add_one_eq_two]
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [rhInfinityNormalizer, Matrix.det_mul, det_rhDiagonal, hmiddle, mul_one]
  rw [show (-1 / 4 : ℂ) = -(1 / 4 : ℂ) by ring, Complex.cpow_neg,
    mul_inv_cancel₀ hp, mul_one, Complex.exp_neg,
    inv_mul_cancel₀ (Complex.exp_ne_zero _)]

/-- The complete, uniform infinity field gives convergence of the normalized
matrix on the whole RH domain at infinity, including paths approaching a ray. -/
theorem ModelRH.normalized_tendsto {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hΨ : ModelRH a x Ψ C) :
    Tendsto (fun ξ => Ψ ξ * rhInfinityNormalizer ξ)
      (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 1) := by
  let l := cocompact ℂ ⊓ 𝓟 rhDomain
  have hn : Tendsto (fun ξ : ℂ => ‖ξ‖) l atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  obtain ⟨R, B, hR, hB, hbound⟩ := hΨ.infinity
  have hrem : Tendsto (fun ξ => Ψ ξ * rhInfinityNormalizer ξ - 1 - ξ⁻¹ • C) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [hn.eventually (eventually_ge_atTop R),
        (show ∀ᶠ ξ in l, ξ ∈ rhDomain from eventually_principal.mpr (fun _ h => h) |>.filter_mono inf_le_right)]
        with ξ hξR hξ
      exact hbound ξ hξ hξR
    · simpa only [div_eq_mul_inv, inv_pow, Pi.inv_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        (hn.inv_tendsto_atTop.pow 2).const_mul B
  have hinv : Tendsto (fun ξ : ℂ => ξ⁻¹) l (𝓝 0) := by
    apply Tendsto.mono_left _ inf_le_left
    simpa only [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α := ℂ))
  have h := (hrem.add (hinv.smul_const C)).add (tendsto_const_nhds (x := (1 : RHMatrix)))
  simp only [zero_smul, zero_add] at h
  exact h.congr (fun ξ => by abel)

/-- The adjugate quotient avoids any totalized matrix inverse. -/
def rhQuotient (A B : RHMatrix) : RHMatrix := A * B.adjugate

private def rhAdjugateCLM : RHMatrix →L[ℂ] RHMatrix where
  toFun A := A.adjugate
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  cont := continuous_id.matrix_adjugate

theorem analyticAt_rhQuotient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : V → RHMatrix} {z : V} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => rhQuotient (f w) (g w)) z :=
  hf.fun_mul ((rhAdjugateCLM.analyticAt _).comp hg)

theorem rhQuotient_reconstruct (A B : RHMatrix) (hB : B.det = 1) :
    rhQuotient A B * B = A := by
  simp [rhQuotient, Matrix.mul_assoc, Matrix.adjugate_mul, hB]

theorem rhQuotient_eq_one_iff (A B : RHMatrix) (hB : B.det = 1) :
    rhQuotient A B = 1 ↔ A = B := by
  constructor
  · intro h
    simpa [h] using (rhQuotient_reconstruct A B hB).symm
  · rintro rfl
    simp [rhQuotient, Matrix.mul_adjugate, hB]

/-- A common determinant-one right jump cancels from the quotient. -/
theorem rhQuotient_mul_right (A B J : RHMatrix) (hJ : J.det = 1) :
    rhQuotient (A * J) (B * J) = rhQuotient A B := by
  simp only [rhQuotient, Matrix.adjugate_mul_distrib]
  calc
    A * J * (J.adjugate * B.adjugate) = A * (J * J.adjugate) * B.adjugate := by
      simp only [Matrix.mul_assoc]
    _ = A * B.adjugate := by rw [Matrix.mul_adjugate, hJ, one_smul, Matrix.mul_one]

theorem rhQuotient_jump (a : ℝ) (j : Fin 3) (A B : RHMatrix) :
    rhQuotient (A * rhJump a j) (B * rhJump a j) = rhQuotient A B :=
  rhQuotient_mul_right A B _ (det_rhJump a j)

/-- The analytic origin factors also cancel before any limiting argument. -/
theorem rhQuotient_origin (a x : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) (A B : RHMatrix) :
    rhQuotient (A * rhOriginFactor a x ξ) (B * rhOriginFactor a x ξ) = rhQuotient A B :=
  rhQuotient_mul_right A B _ (det_rhOriginFactor a x hξ)

theorem rhDomain_side_union_nhds {j : Fin 3} {ξ : ℂ} (hξ : ξ ∈ rhRay j) :
    𝓝[rhDomain] ξ = 𝓝[rhSide j ξ false ∪ rhSide j ξ true] ξ := by
  apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
  have hpos : 0 < (star (rhRayDir j) * ξ).re := ((rhRay_iff_coordinate j ξ).mp hξ).2
  have hnear : ∀ᶠ z in 𝓝 ξ, 0 < (star (rhRayDir j) * z).re :=
    (isOpen_lt continuous_const
      (by fun_prop : Continuous (fun z : ℂ => (star (rhRayDir j) * z).re))).eventually_mem hpos
  filter_upwards [hnear] with z hz
  apply propext
  constructor
  · intro hzd
    have hne : (star (rhRayDir j) * (z - ξ)).im ≠ 0 := by
      intro he
      have him : (star (rhRayDir j) * z).im = 0 := by
        rwa [mul_sub, Complex.sub_im, rhRay_im_eq_zero hξ, sub_zero] at he
      exact hzd.2 j ((rhRay_iff_coordinate j z).mpr ⟨him, hz⟩)
    rcases lt_or_gt_of_ne hne with h | h
    · right
      exact ⟨hzd, by simpa [rhSide] using neg_pos.mpr h⟩
    · left
      exact ⟨hzd, by simpa [rhSide] using h⟩
  · rintro (hzs | hzs)
    · exact hzs.1
    · exact hzs.1

/-- Full one-sided traces and a determinant-one common jump give a single
quotient limit through the contour complement at each nonzero contour point. -/
theorem ModelRH.quotient_limit_at_ray {a x : ℝ} {Ψ Φ : ℂ → RHMatrix} {C D : RHMatrix}
    (hΨ : ModelRH a x Ψ C) (hΦ : ModelRH a x Φ D) {j : Fin 3} {ξ : ℂ}
    (hξ : ξ ∈ rhRay j) :
    ∃ L : RHMatrix, Tendsto (fun z => rhQuotient (Ψ z) (Φ z)) (𝓝[rhDomain] ξ) (𝓝 L) := by
  obtain ⟨mΨ, pΨ, hmΨ, hpΨ, heΨ⟩ := hΨ.jumps j ξ hξ
  obtain ⟨mΦ, pΦ, hmΦ, hpΦ, heΦ⟩ := hΦ.jumps j ξ hξ
  have hmAdj := continuous_id.matrix_adjugate.continuousAt.tendsto.comp hmΦ
  have hpAdj := continuous_id.matrix_adjugate.continuousAt.tendsto.comp hpΦ
  have hm : Tendsto (fun z => rhQuotient (Ψ z) (Φ z))
      (𝓝[rhSide j ξ false] ξ) (𝓝 (rhQuotient mΨ mΦ)) := hmΨ.mul hmAdj
  have hp : Tendsto (fun z => rhQuotient (Ψ z) (Φ z))
      (𝓝[rhSide j ξ true] ξ) (𝓝 (rhQuotient mΨ mΦ)) := by
    have h := hpΨ.mul hpAdj
    change Tendsto (fun z => rhQuotient (Ψ z) (Φ z)) _ (𝓝 (rhQuotient pΨ pΦ)) at h
    rwa [heΨ, heΦ, rhQuotient_jump] at h
  refine ⟨rhQuotient mΨ mΦ, ?_⟩
  rw [rhDomain_side_union_nhds hξ, nhdsWithin_union]
  exact hm.sup hp

theorem ModelRH.quotient_limit_at_origin {a x : ℝ} {Ψ Φ : ℂ → RHMatrix} {C D : RHMatrix}
    (hΨ : ModelRH a x Ψ C) (hΦ : ModelRH a x Φ D) :
    ∃ L : RHMatrix, Tendsto (fun z => rhQuotient (Ψ z) (Φ z)) (𝓝[rhDomain] 0) (𝓝 L) := by
  obtain ⟨δΨ, A, hδΨ, hA, _, hfacΨ⟩ := hΨ.origin
  obtain ⟨δΦ, B, hδΦ, hB, _, hfacΦ⟩ := hΦ.origin
  have hA0 := (hA 0 (Metric.mem_ball_self hδΨ)).continuousAt
  have hB0 := (hB 0 (Metric.mem_ball_self hδΦ)).continuousAt
  have hAdj := continuous_id.matrix_adjugate.continuousAt.tendsto.comp hB0
  have h : Tendsto (fun z => rhQuotient (A z) (B z)) (𝓝[rhDomain] 0)
      (𝓝 (rhQuotient (A 0) (B 0))) := (hA0.mul hAdj).mono_left nhdsWithin_le_nhds
  refine ⟨rhQuotient (A 0) (B 0), h.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδΨ)),
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδΦ))] with z hzd hzΨ hzΦ
  rw [hfacΨ z ⟨hzd, hzΨ⟩, hfacΦ z ⟨hzd, hzΦ⟩, rhQuotient_origin a x hzd.1]

/-- The revised full traces produce a continuous quotient extension to the
whole plane. Holomorphicity across the rays is addressed by Morera gluing. -/
theorem ModelRH.exists_continuous_quotient_extension
    {a x : ℝ} {Ψ Φ : ℂ → RHMatrix} {C D : RHMatrix}
    (hΨ : ModelRH a x Ψ C) (hΦ : ModelRH a x Φ D) :
    ∃ Q : ℂ → RHMatrix, Continuous Q ∧
      ∀ ξ ∈ rhDomain, Q ξ = rhQuotient (Ψ ξ) (Φ ξ) := by
  let q : ℂ → RHMatrix := fun z => rhQuotient (Ψ z) (Φ z)
  have hqc : ContinuousOn q rhDomain :=
    hΨ.analytic.continuousOn.mul
      (continuous_id.matrix_adjugate.comp_continuousOn hΦ.analytic.continuousOn)
  have hlimits (z : ℂ) : ∃ L, Tendsto q (𝓝[rhDomain] z) (𝓝 L) := by
    by_cases hz : z ∈ rhDomain
    · exact ⟨q z, hqc z hz⟩
    · by_cases hz₀ : z = 0
      · subst z
        exact hΨ.quotient_limit_at_origin hΦ
      · obtain ⟨j, hj⟩ : ∃ j, z ∈ rhRay j := by
          by_contra! hn
          exact hz ⟨hz₀, hn⟩
        exact hΨ.quotient_limit_at_ray hΦ hj
  let f : rhDomain → RHMatrix := fun z => q z
  have hf (z : ℂ) : ∃ L, Tendsto f (comap Subtype.val (𝓝 z)) (𝓝 L) := by
    obtain ⟨L, hL⟩ := hlimits z
    refine ⟨L, hL.comp ?_⟩
    change map Subtype.val (comap Subtype.val (𝓝 z)) ≤ 𝓝[rhDomain] z
    rw [Filter.subtype_coe_map_comap]
    exact le_rfl
  refine ⟨dense_rhDomain.extend f, dense_rhDomain.continuous_extend hf, ?_⟩
  intro z hz
  exact dense_rhDomain.extend_eq (continuousOn_iff_continuous_domRestrict.mp hqc) ⟨z, hz⟩

/-- At a nonzero point of one ray, a neighborhood misses all the other rays
and the origin. The only possible failure of holomorphicity lies on one line. -/
theorem rhRay_local_line {j : Fin 3} {ξ : ℂ} (hξ : ξ ∈ rhRay j) :
    ∃ U : Set ℂ, IsOpen U ∧ ξ ∈ U ∧
      ∀ z ∈ U, ((z - ξ) / rhRayDir j).im ≠ 0 → z ∈ rhDomain := by
  let U : Set ℂ := {z | z ≠ 0} ∩ ⋂ k : Fin 3, if k = j then univ else (rhClosedRay k)ᶜ
  have hU : IsOpen U := isOpen_ne.inter
    (isOpen_iInter_of_finite fun k => by
      split_ifs
      · exact isOpen_univ
      · exact (isClosed_rhClosedRay k).isOpen_compl)
  have hξ₀ : ξ ≠ 0 := by
    obtain ⟨r, hr, rfl⟩ := hξ
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hξU : ξ ∈ U := by
    refine ⟨hξ₀, mem_iInter.mpr fun k => ?_⟩
    split_ifs with hk
    · trivial
    · rw [mem_compl_iff, rhClosedRay_eq, mem_union, mem_singleton_iff, not_or]
      exact ⟨fun h => (rhRay_disjoint hk).le_bot ⟨h, hξ⟩, hξ₀⟩
  refine ⟨U, hU, hξU, fun z hz hzi => ⟨hz.1, fun k hk => ?_⟩⟩
  by_cases hkj : k = j
  · subst k
    apply hzi
    have hdir : rhRayDir j ≠ 0 := Complex.exp_ne_zero _
    have hinv : (rhRayDir j)⁻¹ = star (rhRayDir j) :=
      inv_eq_of_mul_eq_one_right (rhRayDir_mul_star j)
    rw [div_eq_mul_inv, hinv, mul_comm, mul_sub, Complex.sub_im,
      rhRay_im_eq_zero hk, rhRay_im_eq_zero hξ, sub_self]
  · have hnot := mem_iInter.mp hz.2 k
    simp only [ite_eq_right hkj, mem_compl_iff] at hnot
    exact hnot (by rw [rhClosedRay_eq]; exact Or.inl hk)

/-- Full traces, origin analyticity and Morera gluing construct the entire
quotient required by the Liouville uniqueness argument. -/
theorem ModelRH.exists_holomorphic_quotient_extension
    {a x : ℝ} {Ψ Φ : ℂ → RHMatrix} {C D : RHMatrix}
    (hΨ : ModelRH a x Ψ C) (hΦ : ModelRH a x Φ D) :
    ∃ Q : ℂ → RHMatrix, Differentiable ℂ Q ∧
      ∀ ξ ∈ rhDomain, Q ξ = rhQuotient (Ψ ξ) (Φ ξ) := by
  obtain ⟨Q, hQc, hQeq⟩ := hΨ.exists_continuous_quotient_extension hΦ
  have hdQ (z : ℂ) (hz : z ∈ rhDomain) : DifferentiableAt ℂ Q z := by
    have h := (analyticAt_rhQuotient (hΨ.analytic z hz) (hΦ.analytic z hz)).differentiableAt
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_rhDomain.mem_nhds hz] with w hw
    exact hQeq w hw
  have hpunct (z : ℂ) (hz₀ : z ≠ 0) : DifferentiableAt ℂ Q z := by
    by_cases hz : z ∈ rhDomain
    · exact hdQ z hz
    · obtain ⟨j, hj⟩ : ∃ j, z ∈ rhRay j := by
        by_contra! hn
        exact hz ⟨hz₀, hn⟩
      obtain ⟨U, hU, hzU, hline⟩ := rhRay_local_line hj
      have hglue := differentiableOn_of_continuousOn_off_affine_line hU hQc.continuousOn
        z (rhRayDir j) (Complex.exp_ne_zero _) (fun w hw hwi => hdQ w (hline w hw hwi))
      exact hglue.differentiableAt (hU.mem_nhds hzU)
  refine ⟨Q, ?_, hQeq⟩
  intro z
  by_cases hz : z = 0
  · subst z
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ hQc.continuousAt).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hpunct w hw
  · exact hpunct z hz

theorem ModelRH.quotient_tendsto {a x : ℝ} {Ψ Φ : ℂ → RHMatrix} {C D : RHMatrix}
    (hΨ : ModelRH a x Ψ C) (hΦ : ModelRH a x Φ D) :
    Tendsto (fun ξ => rhQuotient (Ψ ξ) (Φ ξ))
      (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 1) := by
  have hadj := continuous_id.matrix_adjugate.continuousAt.tendsto.comp hΦ.normalized_tendsto
  have h := hΨ.normalized_tendsto.mul hadj
  simp only [id_eq, Matrix.adjugate_one, Matrix.one_mul] at h
  refine h.congr' ?_
  filter_upwards [(show ∀ᶠ ξ in cocompact ℂ ⊓ 𝓟 rhDomain, ξ ∈ rhDomain from
    (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right)] with ξ hξ
  exact rhQuotient_mul_right (Ψ ξ) (Φ ξ) _ (det_rhInfinityNormalizer hξ.1)

/-- Reusable Liouville step: a holomorphic quotient extension suffices, since
its limit at infinity follows from the uniform normalization. -/
theorem ModelRH.function_eq_of_holomorphic_quotient_extension
    {a x : ℝ} {Ψ Φ : ℂ → RHMatrix} {C D : RHMatrix}
    (hΨ : ModelRH a x Ψ C) (hΦ : ModelRH a x Φ D)
    (Q : ℂ → RHMatrix) (hQ : Differentiable ℂ Q)
    (hQeq : ∀ ξ ∈ rhDomain, Q ξ = rhQuotient (Ψ ξ) (Φ ξ)) : Ψ = Φ := by
  have hlim : Tendsto Q (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 1) :=
    hΨ.quotient_tendsto hΦ |>.congr' (by
      filter_upwards [(show ∀ᶠ ξ in cocompact ℂ ⊓ 𝓟 rhDomain, ξ ∈ rhDomain from
        (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right)] with ξ hξ
      exact (hQeq ξ hξ).symm)
  have hconst := hQ.eq_const_of_tendsto_cocompact
    (tendsto_cocompact_of_dense_restriction dense_rhDomain hQ.continuous hlim)
  funext ξ
  by_cases hξ : ξ ∈ rhDomain
  · apply (rhQuotient_eq_one_iff _ _ (hΦ.det_eq_one hξ)).mp
    rw [← hQeq ξ hξ, hconst]
    rfl
  · rw [hΨ.extension ξ hξ, hΦ.extension ξ hξ]


 
theorem ModelRH.function_unique
    {a x : ℝ} {Ψ Φ : ℂ → RHMatrix} {C D : RHMatrix}
    (hΨ : ModelRH a x Ψ C) (hΦ : ModelRH a x Φ D) : Ψ = Φ := by
  obtain ⟨Q, hQ, heq⟩ := hΨ.exists_holomorphic_quotient_extension hΦ
  exact hΨ.function_eq_of_holomorphic_quotient_extension hΦ Q hQ heq

/-- Multiplying the normalized expansion by the spectral parameter extracts
the unique first coefficient. -/
theorem ModelRH.coefficient_tendsto
    {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hΨ : ModelRH a x Ψ C) :
    Tendsto (fun ξ => ξ • (Ψ ξ * rhInfinityNormalizer ξ - 1))
      (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 C) := by
  let l := cocompact ℂ ⊓ 𝓟 rhDomain
  have hn : Tendsto (fun ξ : ℂ => ‖ξ‖) l atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  obtain ⟨R, B, hR, hB, hbound⟩ := hΨ.infinity
  have heq (ξ : ℂ) (hξ : ξ ∈ rhDomain) :
      ξ • (Ψ ξ * rhInfinityNormalizer ξ - 1) - C =
        ξ • (Ψ ξ * rhInfinityNormalizer ξ - 1 - ξ⁻¹ • C) := by
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ hξ.1, one_smul]
  have hres : Tendsto (fun ξ => ξ • (Ψ ξ * rhInfinityNormalizer ξ - 1) - C) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g := fun ξ : ℂ => B / ‖ξ‖)
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [hn.eventually (eventually_ge_atTop R),
        (show ∀ᶠ ξ in l, ξ ∈ rhDomain from
          (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right)] with ξ hξR hξ
      rw [heq ξ hξ, norm_smul]
      calc
        _ ≤ ‖ξ‖ * (B / ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound ξ hξ hξR) (norm_nonneg _)
        _ = B / ‖ξ‖ := by field_simp [norm_ne_zero_iff.mpr hξ.1]
    · simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hn.inv_tendsto_atTop.const_mul B
  have h := hres.add (tendsto_const_nhds (x := C))
  simp only [zero_add] at h
  exact h.congr (fun _ => sub_add_cancel _ _)

theorem rhDomain_pos_real {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ rhDomain := by
  refine ⟨Complex.ofReal_ne_zero.mpr ht.ne', fun j hj => ?_⟩
  have he := rhRay_arg hj
  rw [Complex.arg_ofReal_of_nonneg ht.le] at he
  fin_cases j <;> norm_num [rhRayAngle] at he <;> linarith [Real.pi_pos]

private theorem rhPositiveNat_tendsto :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) atTop
      (cocompact ℂ ⊓ 𝓟 rhDomain) := by
  apply Filter.tendsto_inf.mpr
  constructor
  · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  · apply Filter.tendsto_principal.mpr
    exact Eventually.of_forall fun n => rhDomain_pos_real (by positivity)

theorem ModelRH.coefficient_unique
    {a x : ℝ} {Ψ Φ : ℂ → RHMatrix} {C D : RHMatrix}
    (hΨ : ModelRH a x Ψ C) (hΦ : ModelRH a x Φ D) : C = D := by
  have hC := hΨ.coefficient_tendsto.comp rhPositiveNat_tendsto
  have hD := hΦ.coefficient_tendsto.comp rhPositiveNat_tendsto
  rw [hΨ.function_unique hΦ] at hC
  exact tendsto_nhds_unique hC hD

/-- Uniqueness of precisely the function/coefficient pair quantified in
`ModelRHWellPosed`; existence remains a separate analytic construction. -/
theorem ModelRH.unique
    {a x : ℝ} {Ψ Φ : ℂ → RHMatrix} {C D : RHMatrix}
    (hΨ : ModelRH a x Ψ C) (hΦ : ModelRH a x Φ D) : (Ψ, C) = (Φ, D) :=
  Prod.ext (hΨ.function_unique hΦ) (hΨ.coefficient_unique hΦ)

theorem modelRH_atMostOne (a x : ℝ)
    {p q : (ℂ → RHMatrix) × RHMatrix}
    (hp : ModelRH a x p.1 p.2) (hq : ModelRH a x q.1 q.2) : p = q :=
  hp.unique hq

/-- The uniqueness half of well-posedness is discharged throughout the full
parameter range; the remaining obligation is existence. -/
theorem modelRHWellPosed_iff_exists :
    ModelRHWellPosed ↔ ∀ a > (-1 : ℝ), ∀ x > (0 : ℝ),
      ∃ sol : (ℂ → RHMatrix) × RHMatrix, ModelRH a x sol.1 sol.2 := by
  constructor
  · intro h a ha x hx
    exact (h a ha x hx).exists
  · intro h a ha x hx
    obtain ⟨sol, hsol⟩ := h a ha x hx
    exact ⟨sol, hsol, fun y hy => modelRH_atMostOne a x hy hsol⟩

end

end PainleveOrthogonalSymplectic
