module

public import PainleveOrthogonalSymplectic.JacobiFiniteLensGeometry
import all PainleveOrthogonalSymplectic.JacobiConformalPhase
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Exact circle attachment selection on the Jacobi inverse model-ray germs. -/
open Complex Filter Set Metric
open scoped Real Topology
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- Every continuous nontrivial arc with a prescribed eventual local property
meets every sufficiently small circle, while retaining that property. -/
theorem exists_small_circle_attachment {f : ℝ → ℂ} (hf : Continuous f) (h0 : f 0=0)
    {P : ℝ → Prop} (hP : ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ), P s ∧ f s ≠ 0) :
    ∃ ρ > (0:ℝ), ∀ r : ℝ, 0 < r → r < ρ → ∃ s > (0:ℝ), ‖f s‖=r ∧ P s := by
  obtain ⟨δ,hδ,hδP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hP)
  let ε := δ/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hGood (s : ℝ) (hs : 0 < s) (hsε : s ≤ ε) : P s ∧ f s ≠ 0 := by
    apply hδP
    · rw [Real.dist_eq,sub_zero,abs_of_pos hs]
      dsimp [ε] at hsε
      linarith
    · exact hs
  have hEnd := hGood ε hε le_rfl
  refine ⟨‖f ε‖,norm_pos_iff.mpr hEnd.2,?_⟩
  intro r hr hr'
  obtain ⟨s,hs,hEq⟩ := intermediate_value_Icc hε.le hf.norm.continuousOn
    (show r ∈ Icc ‖f 0‖ ‖f ε‖ by rw [h0,norm_zero]; exact ⟨hr.le,hr'.le⟩)
  have hs0 : 0 < s := by
    apply lt_of_le_of_ne hs.1
    intro he
    subst s
    simp [h0] at hEq
    linarith
  exact ⟨s,hs0,hEq,(hGood s hs0 hs.2).1⟩

/-- Exact conformal inverse identity on a full neighborhood of the origin. -/
theorem eventually_jacobiConformalPhase_phaseInverse :
    ∀ᶠ ξ in 𝓝 (0:ℂ), jacobiConformalPhase (jacobiPhaseInverse ξ)=ξ := by
  simpa only [jacobiConformalPhase,jacobiPhaseInverse_zero] using
    (analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.eventually_left_inverse jacobiPhaseInverse_deriv_ne

private theorem continuous_inverse_ray (c : ℂ) : Continuous (fun s : ℝ => jacobiPhaseInverse ((s:ℂ)*c)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (analyticAt_jacobiPhaseInverse _).continuousAt.comp (by fun_prop)

private theorem continuous_right_inverse_ray_offset (c : ℂ) :
    Continuous (fun s : ℝ => jacobiRightPhaseInverse ((s:ℂ)*c)-1) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact ((analyticAt_jacobiRightPhaseInverse _).continuousAt.comp (by fun_prop)).sub continuousAt_const

private theorem inverse_ray_identities (j : Fin 3) :
    ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ),
      jacobiConformalPhase (jacobiPhaseInverse ((s:ℂ)*rhRayDir j))=(s:ℂ)*rhRayDir j ∧
      jacobiConformalPhaseRight (jacobiRightPhaseInverse ((s:ℂ)*rhRayDir j))=(s:ℂ)*rhRayDir j := by
  have hT : Tendsto (fun s : ℝ => (s:ℂ)*rhRayDir j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Continuous (fun s : ℝ => (s:ℂ)*rhRayDir j) := by fun_prop
    simpa only [Complex.ofReal_zero,zero_mul] using (hh.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  exact hT.eventually (eventually_jacobiConformalPhase_phaseInverse.and jacobiRightPhaseInverse_conformal)

/-- Every sufficiently small common radius has four actual inverse-ray
attachment points on the matching circles, with exact model coordinates and
the upper/lower quadrant conditions required by the polygon construction. -/
theorem exists_jacobi_inverse_ray_circle_attachments :
    ∃ ρ > (0:ℝ), ∀ r : ℝ, 0 < r → r < ρ →
      ∃ (sLU sLL sRU sRL : ℝ),
        0<sLU ∧ 0<sLL ∧ 0<sRU ∧ 0<sRL ∧
        let u₀ := jacobiPhaseInverse ((sLU:ℂ)*rhRayDir 2)
        let l₀ := jacobiPhaseInverse ((sLL:ℂ)*rhRayDir 0)
        let u₁ := jacobiRightPhaseInverse ((sRU:ℂ)*rhRayDir 0)
        let l₁ := jacobiRightPhaseInverse ((sRL:ℂ)*rhRayDir 2)
        JacobiLensAttachmentPair r 1 u₀ u₁ ∧ JacobiLensAttachmentPair r (-1) l₀ l₁ ∧
        jacobiConformalPhase u₀=(sLU:ℂ)*rhRayDir 2 ∧
        jacobiConformalPhase l₀=(sLL:ℂ)*rhRayDir 0 ∧
        jacobiConformalPhaseRight u₁=(sRU:ℂ)*rhRayDir 0 ∧
        jacobiConformalPhaseRight l₁=(sRL:ℂ)*rhRayDir 2 := by
  have hQ := eventually_jacobi_inverse_lens_quadrants
  have hI0 := inverse_ray_identities 0
  have hI2 := inverse_ray_identities 2
  have hLU : ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ),
      ((0<(jacobiPhaseInverse ((s:ℂ)*rhRayDir 2)).re ∧ 0<(jacobiPhaseInverse ((s:ℂ)*rhRayDir 2)).im) ∧
        jacobiConformalPhase (jacobiPhaseInverse ((s:ℂ)*rhRayDir 2))=(s:ℂ)*rhRayDir 2) ∧
      jacobiPhaseInverse ((s:ℂ)*rhRayDir 2) ≠ 0 := by
    filter_upwards [hQ,hI2] with s hs hi
    refine ⟨⟨hs.1,hi.1⟩,?_⟩
    intro he
    simpa only [he,zero_re,lt_self_iff_false] using hs.1.1
  have hLL : ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ),
      ((0<(jacobiPhaseInverse ((s:ℂ)*rhRayDir 0)).re ∧ (jacobiPhaseInverse ((s:ℂ)*rhRayDir 0)).im<0) ∧
        jacobiConformalPhase (jacobiPhaseInverse ((s:ℂ)*rhRayDir 0))=(s:ℂ)*rhRayDir 0) ∧
      jacobiPhaseInverse ((s:ℂ)*rhRayDir 0) ≠ 0 := by
    filter_upwards [hQ,hI0] with s hs hi
    refine ⟨⟨hs.2.1,hi.1⟩,?_⟩
    intro he
    simpa only [he,zero_re,lt_self_iff_false] using hs.2.1.1
  have hRU : ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ),
      (((jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 0)).re<1 ∧ 0<(jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 0)).im) ∧
        jacobiConformalPhaseRight (jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 0))=(s:ℂ)*rhRayDir 0) ∧
      jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 0)-1 ≠ 0 := by
    filter_upwards [hQ,hI0] with s hs hi
    refine ⟨⟨hs.2.2.1,hi.2⟩,?_⟩
    intro he
    have hh := congrArg Complex.re he
    simp only [sub_re,one_re,zero_re] at hh
    linarith [hs.2.2.1.1]
  have hRL : ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ),
      (((jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 2)).re<1 ∧ (jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 2)).im<0) ∧
        jacobiConformalPhaseRight (jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 2))=(s:ℂ)*rhRayDir 2) ∧
      jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 2)-1 ≠ 0 := by
    filter_upwards [hQ,hI2] with s hs hi
    refine ⟨⟨hs.2.2.2,hi.2⟩,?_⟩
    intro he
    have hh := congrArg Complex.re he
    simp only [sub_re,one_re,zero_re] at hh
    linarith [hs.2.2.2.1]
  obtain ⟨a,ha,hA⟩ := exists_small_circle_attachment (continuous_inverse_ray (rhRayDir 2)) (by simp) hLU
  obtain ⟨b,hb,hB⟩ := exists_small_circle_attachment (continuous_inverse_ray (rhRayDir 0)) (by simp) hLL
  obtain ⟨c,hc,hC⟩ := exists_small_circle_attachment (continuous_right_inverse_ray_offset (rhRayDir 0)) (by simp) hRU
  obtain ⟨d,hd,hD⟩ := exists_small_circle_attachment (continuous_right_inverse_ray_offset (rhRayDir 2)) (by simp) hRL
  let ρ := min (1/2) (min a (min b (min c d)))
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  refine ⟨ρ,hρ,?_⟩
  intro r hr hrρ
  have hHalf : r<1/2 := hrρ.trans_le (min_le_left _ _)
  have hra : r<a := hrρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrb : r<b := hrρ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrc : r<c := hrρ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hrd : r<d := hrρ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨sLU,hLUpos,hLUnorm,hLUgood⟩ := hA r hr hra
  obtain ⟨sLL,hLLpos,hLLnorm,hLLgood⟩ := hB r hr hrb
  obtain ⟨sRU,hRUpos,hRUnorm,hRUgood⟩ := hC r hr hrc
  obtain ⟨sRL,hRLpos,hRLnorm,hRLgood⟩ := hD r hr hrd
  refine ⟨sLU,sLL,sRU,sRL,hLUpos,hLLpos,hRUpos,hRLpos,?_,?_,hLUgood.2,hLLgood.2,hRUgood.2,hRLgood.2⟩
  · exact JacobiLensAttachmentPair.of_norm_quadrants hr hHalf (by norm_num) hLUnorm hRUnorm
      hLUgood.1.1 hRUgood.1.1 (by simpa using hLUgood.1.2) (by simpa using hRUgood.1.2)
  · exact JacobiLensAttachmentPair.of_norm_quadrants hr hHalf (by norm_num) hLLnorm hRLnorm
      hLLgood.1.1 hRLgood.1.1 (by nlinarith [hLLgood.1.2]) (by nlinarith [hRLgood.1.2])

end PainleveOrthogonalSymplectic
