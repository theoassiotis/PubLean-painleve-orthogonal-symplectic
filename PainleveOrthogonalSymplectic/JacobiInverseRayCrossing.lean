module

public import PainleveOrthogonalSymplectic.JacobiLensCrossing
public import PainleveOrthogonalSymplectic.JacobiFiniteLensGeometry
public import PainleveOrthogonalSymplectic.JacobiLocalScaling
public import PainleveOrthogonalSymplectic.RHMatchingAngular
import all PainleveOrthogonalSymplectic.RHMatchingAngular
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Radial transversality of the actual inverse model rays used at both
finite Jacobi matching circles. -/

open Set MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace RealInnerProductSpace

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- A nonzero model ray crosses each sufficiently small physical circle at
most once in the local positive parameter interval. Its radial velocity is
strictly positive at these crossings. Reflection gives the right circle. -/
theorem exists_jacobiInverseRay_transverse_crossings {c : ℂ} (hc : c ≠ 0) :
    ∃ δ > (0 : ℝ),
      (∀ t ∈ Ioo 0 δ, 0 < deriv (fun s : ℝ => ‖jacobiPhaseInverse ((s : ℂ)*c)‖ ^ 2) t) ∧
      StrictMonoOn (fun s : ℝ => ‖jacobiPhaseInverse ((s : ℂ)*c)‖ ^ 2) (Icc 0 δ) ∧
      StrictMonoOn (fun s : ℝ => ‖jacobiRightPhaseInverse ((s : ℂ)*c) - 1‖ ^ 2) (Icc 0 δ) := by
  let f (t : ℝ) := jacobiPhaseInverse ((t : ℂ)*c)
  have hA (t : ℝ) : AnalyticAt ℝ f t := by
    exact ((analyticAt_jacobiPhaseInverse ((t : ℂ)*c)).restrictScalars).comp_of_eq
      ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const) rfl
  have hDer (t : ℝ) : HasDerivAt f (deriv f t) t := (hA t).differentiableAt.hasDerivAt
  have h0 : f 0 = 0 := by simp [f]
  have hV : ContinuousAt (deriv f) 0 :=
    ((hA 0).contDiffAt (n := ∞).derivWithin (m := 1) (by simp)).continuousAt
  have hc' : deriv f 0 ≠ 0 := by
    rw [(hasDerivAt_jacobiPhaseInverse_ray c).deriv]
    exact div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  obtain ⟨δ, hδ, hRad, hMono⟩ := exists_strictMonoOn_norm_sq_of_regular_arc hDer h0 hV hc'
  refine ⟨δ, hδ, ?_, hMono, ?_⟩
  · intro t ht
    change 0 < deriv (fun s => ‖f s‖ ^ 2) t
    rw [(hDer t).norm_sq.deriv]
    exact mul_pos (by norm_num) (hRad t ht)
  · convert hMono using 1
    funext t
    simp [jacobiRightPhaseInverse, f, sub_sub_cancel_left]

/-- On the fixed left circle, each model ray has at most one physical
preimage for sufficiently small radii. -/
theorem exists_jacobiLeftCircle_subsingleton_rayIntersection (j : Fin 3) :
    ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
      (Metric.sphere (0 : ℂ) r ∩ jacobiConformalPhase ⁻¹' rhRay j).Subsingleton := by
  have hc : rhRayDir j ≠ 0 := norm_pos_iff.mp (by rw [norm_rhRayDir]; norm_num)
  obtain ⟨d, hd, _, hArc, _⟩ := exists_jacobiInverseRay_transverse_crossings hc
  obtain ⟨dI, hdI, hInv⟩ := Metric.eventually_nhds_iff.mp jacobiPhaseInverse_conformalPhase
  obtain ⟨dS, hdS, hScale⟩ := exists_jacobiLocalCoordinate_matching_circle
  let δ := min dI (min dS (d/6))
  refine ⟨δ, lt_min hdI (lt_min hdS (by positivity)), fun r hr hrδ z hz w hw => ?_⟩
  have hrI : r < dI := hrδ.trans_le (min_le_left _ _)
  have hrS : r < dS := hrδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrD : r < d/6 := hrδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨u, hu, hzu⟩ := hz.2
  obtain ⟨v, hv, hwv⟩ := hw.2
  have hzN : dist z (0 : ℂ) = r := Metric.mem_sphere.mp hz.1
  have hwN : dist w (0 : ℂ) = r := Metric.mem_sphere.mp hw.1
  have hz' : jacobiPhaseInverse ((u : ℂ)*rhRayDir j) = z := by
    rw [← hzu]
    exact hInv (hzN ▸ hrI)
  have hw' : jacobiPhaseInverse ((v : ℂ)*rhRayDir j) = w := by
    rw [← hwv]
    exact hInv (hwN ▸ hrI)
  have hParam (y : ℂ) (hy : y ∈ Metric.sphere (0 : ℂ) r) (s : ℝ) (hs : 0 < s)
      (heq : jacobiConformalPhase y = (s : ℂ)*rhRayDir j) : s ∈ Icc 0 d := by
    have hh := (hScale r hr hrS 1 y hy).2
    have hn : ‖jacobiLocalCoordinate 1 y‖ = s := by
      simp [jacobiLocalCoordinate, heq, norm_rhRayDir, abs_of_pos hs]
    rw [hn] at hh
    norm_num at hh
    exact ⟨hs.le, by linarith⟩
  have hUV : u = v := by
    apply hArc.injOn (hParam z hz.1 u hu hzu) (hParam w hw.1 v hv hwv)
    dsimp only
    rw [hz', hw']
    simpa only [dist_eq_norm, sub_zero] using congrArg (fun x : ℝ => x ^ 2) (hzN.trans hwN.symm)
  exact hz'.symm.trans (hUV ▸ hw')

/-- Only finitely many points on any sufficiently small left matching
circle lie on the physical cut or on a pulled-back model ray. The same
circle works at every positive rank. -/
theorem exists_jacobiLeftCircle_finite_exceptional_points :
    ∃ δ > (0 : ℝ), δ ≤ 1/2 ∧ ∀ r, 0 < r → r < δ → ∀ N : ℕ, 0 < N →
      {z ∈ Metric.sphere (0 : ℂ) r | z ∉ jacobiOuterDomain ∨
        jacobiLocalCoordinate N z ∉ rhDomain}.Finite := by
  choose d hd hRay using exists_jacobiLeftCircle_subsingleton_rayIntersection
  obtain ⟨dS, hdS, hScale⟩ := exists_jacobiLocalCoordinate_matching_circle
  let dR := min (d 0) (min (d 1) (d 2))
  have hdR : 0 < dR := lt_min (hd 0) (lt_min (hd 1) (hd 2))
  have hdj (j : Fin 3) : dR ≤ d j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  let δ := min (1/2) (min dS dR)
  refine ⟨δ, lt_min (by norm_num) (lt_min hdS hdR), min_le_left _ _,
    fun r hr hrδ N hN => ?_⟩
  let E (j : Fin 3) := Metric.sphere (0 : ℂ) r ∩ jacobiConformalPhase ⁻¹' rhRay j
  have hE (j : Fin 3) : (E j).Finite := (hRay j r hr
    (hrδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (hdj j))))).finite
  apply ((Set.finite_singleton (r : ℂ)).union (Set.finite_iUnion hE)).subset
  intro z hz
  rcases hz.2 with hCut | hR
  · left
    have h := show z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 by
      simpa only [jacobiOuterDomain, mem_setOf_eq, not_or, not_ne_iff, not_lt] using hCut
    have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h.1)
    have hn : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hz.1
    rw [he, Complex.norm_real, Real.norm_of_nonneg h.2.1] at hn
    exact Set.mem_singleton_iff.mpr (he.trans (congrArg Complex.ofReal hn))
  · right
    have hzN : jacobiLocalCoordinate N z ≠ 0 := by
      have h := (hScale r hr (hrδ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        N z hz.1).1
      have hp : 0 < (2*r) * (N : ℝ)^2 := by positivity
      exact norm_pos_iff.mp (hp.trans_le h)
    have hExists : ∃ j, jacobiLocalCoordinate N z ∈ rhRay j := by
      by_contra! hnot
      exact hR ⟨hzN, hnot⟩
    obtain ⟨j, s, hs, hCoord⟩ := hExists
    refine Set.mem_iUnion.mpr ⟨j, hz.1, s / (N : ℝ)^2, by positivity, ?_⟩
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    change (N : ℂ)^2 * jacobiConformalPhase z = _ at hCoord
    push_cast
    apply (mul_left_cancel₀ (pow_ne_zero 2 hN'))
    rw [hCoord]
    field_simp

open private circleRadialPoint_injective from PainleveOrthogonalSymplectic.RHMatchingAngular

/-- The physical left symbol and its zero-filled representative agree
almost everywhere on a fixed sufficiently small circle at all ranks. -/
theorem exists_jacobiLeftCircle_ae_offCut_and_rays {T : ℝ} [Fact (0 < T)] :
    ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ → ∀ N : ℕ, 0 < N →
      ∀ᵐ t : AddCircle T ∂AddCircle.haarAddCircle,
        circleRadialPoint r t ∈ jacobiOuterDomain ∧
          jacobiLocalCoordinate N (circleRadialPoint r t) ∈ rhDomain := by
  obtain ⟨δ, hδ, _, hFin⟩ := exists_jacobiLeftCircle_finite_exceptional_points
  refine ⟨δ, hδ, fun r hr hrδ N hN => ?_⟩
  let μ := @AddCircle.haarAddCircle T _
  haveI : NullSingletonClass μ := by
    constructor
    intro t
    have hv : (volume : Measure (AddCircle T)) {t} = 0 := by
      rw [← Metric.closedBall_zero]
      simp only [AddCircle.volume_closedBall, mul_zero, min_eq_right (Fact.out : 0 < T).le, ENNReal.ofReal_zero]
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (ENNReal.ofReal_pos.mpr (Fact.out : 0 < T)).ne'
  let z := circleRadialPoint (T := T) r
  have h' := (hFin r hr hrδ N hN).preimage
    (circleRadialPoint_injective (Fact.out : 0 < T).ne' hr.ne').injOn
  rw [ae_iff]
  apply (h'.subset ?_).measure_zero μ
  intro t ht
  refine ⟨?_, not_and_or.mp ht⟩
  simpa only [z, Metric.mem_sphere, dist_eq_norm, sub_zero, norm_circleRadialPoint, abs_of_pos hr]

end PainleveOrthogonalSymplectic
