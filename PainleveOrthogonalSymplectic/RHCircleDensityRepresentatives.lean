module

public import PainleveOrthogonalSymplectic.CircleCauchy
public import PainleveOrthogonalSymplectic.RHUniqueness
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

/-! Normalized Haar representatives of physical densities with analytic
germs on the regular arcs and separate one-sided germs at the vertices. -/

open Complex Filter MeasureTheory Metric Set
open scoped Topology Matrix Matrix.Norms.Operator Real

public section

namespace PainleveOrthogonalSymplectic

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Chart" => AddCircle (2 * Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2 * Real.pi) _)

/-- At period `2π`, the Haar chart and the usual radian coordinate
parametrize the same physical radius. -/
theorem circleRadialPoint_radian_coe (R t : ℝ) :
    circleRadialPoint R (t : Chart) = circleMap 0 R t := by
  rw [circleRadialPoint, fourier_coe_apply, circleMap_zero]
  congr 2
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ]

private theorem injective_translated_circleRadialPoint {R : ℝ} (hR : 0 < R) (c : ℂ) :
    Function.Injective (fun t : Chart => c + circleRadialPoint R t) := by
  intro x y h
  have he : circleRadialPoint R x = circleRadialPoint R y := add_left_cancel h
  apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
  apply Subtype.ext
  rw [circleRadialPoint, circleRadialPoint, fourier_one, fourier_one] at he
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr hR.ne') he

/-- A finite set of physical points has a finite inverse image in the
normalized angular chart, with no duplicate angles modulo `2π`. -/
theorem finite_exceptional_circleAngles {R : ℝ} (hR : 0 < R) (c : ℂ)
    {V : Set ℂ} (hV : V.Finite) :
    {t : Chart | c + circleRadialPoint R t ∈ V}.Finite :=
  hV.preimage (injective_translated_circleRadialPoint hR c).injOn

/-- Finitely many physical exceptions have zero normalized angular Haar
measure. -/
theorem ae_avoids_finite_circleExceptions {R : ℝ} (hR : 0 < R) (c : ℂ)
    {V : Set ℂ} (hV : V.Finite) :
    ∀ᵐ t : Chart ∂μC, c + circleRadialPoint R t ∉ V := by
  let _ : NullSingletonClass μC := ⟨by
    intro t
    have hv : (volume : Measure Chart) {t} = 0 := by
      rw [← Metric.closedBall_zero]
      simp only [AddCircle.volume_closedBall, mul_zero, min_eq_right Real.two_pi_pos.le,
        ENNReal.ofReal_zero]
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'⟩
  apply ae_iff.mpr
  simpa only [not_not] using (finite_exceptional_circleAngles hR c hV).measure_zero μC

/-- Values assigned at the finitely many exceptional circle points do not
affect any angular (L^2) class. -/
theorem ae_eq_circleDensity_of_eqOn_compl_finite {R : ℝ} (hR : 0 < R) (c : ℂ)
    {E : Type*} {G H : ℂ → E} {V : Set ℂ} (hV : V.Finite)
    (hEq : EqOn G H (sphere c R \ V)) :
    (fun t : Chart => G (c + circleRadialPoint R t)) =ᵐ[μC]
      fun t : Chart => H (c + circleRadialPoint R t) := by
  filter_upwards [ae_avoids_finite_circleExceptions hR c hV] with t ht
  apply hEq
  exact ⟨by simp [norm_circleRadialPoint, abs_of_pos hR], ht⟩

/-- A finite physical set is avoided in a short punctured angular
neighborhood of any chosen real lift. This allows independent point
values at all exceptional angles without changing either angular germ. -/
theorem eventually_avoids_finite_circleExceptions_punctured_radian
    {R : ℝ} (hR : 0 < R) (c : ℂ) {V : Set ℂ} (hV : V.Finite) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, c + circleMap 0 R s ∉ V := by
  let U := Ioo (t - π) (t + π)
  let A := {s : ℝ | s ∈ U ∧ c + circleMap 0 R s ∈ V}
  have hA : A.Finite := by
    apply Set.Finite.of_injOn (f := fun s : ℝ => c + circleMap 0 R s) (fun _ hs => hs.2) _ hV
    intro x hx y hy he
    apply eq_of_circleMap_eq hR.ne' _ (add_left_cancel he)
    rw [abs_lt]
    have hx' : t - π < x ∧ x < t + π := hx.1
    have hy' : t - π < y ∧ y < t + π := hy.1
    constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
  have hU : U ∈ 𝓝 t :=
    Ioo_mem_nhds (sub_lt_self _ Real.pi_pos) (lt_add_of_pos_right _ Real.pi_pos)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU,
    hA.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite t)] with s hs hns
  exact fun h => hns ⟨hs, h⟩

/-- Changes only at the finite exceptional set preserve every punctured
angular germ, with an arbitrary real lift of the angle. -/
theorem eventuallyEq_circleDensity_of_eqOn_compl_finite_radian
    {R : ℝ} (hR : 0 < R) (c : ℂ) {E : Type*} {G H : ℂ → E}
    {V : Set ℂ} (hV : V.Finite) (hEq : EqOn G H (sphere c R \ V)) (t : ℝ) :
    (fun s : ℝ => G (c + circleMap 0 R s)) =ᶠ[𝓝[≠] t]
      (fun s : ℝ => H (c + circleMap 0 R s)) := by
  filter_upwards [eventually_avoids_finite_circleExceptions_punctured_radian hR c hV t] with s hs
  exact hEq ⟨by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hR], hs⟩

/-- Changes only at the finite exceptional set preserve the entire relative
germ at each good point of the physical circle. -/
theorem eventuallyEq_circleDensity_of_eqOn_compl_finite_at_regular {R : ℝ}
    {c p : ℂ} {E : Type*} {G H : ℂ → E} {V : Set ℂ} (hV : V.Finite)
    (hEq : EqOn G H (sphere c R \ V)) (hp : p ∉ V) :
    G =ᶠ[𝓝[sphere c R] p] H := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.isClosed.isOpen_compl.mem_nhds hp),
    self_mem_nhdsWithin] with z hz hSphere
  exact hEq ⟨hSphere, hz⟩

private theorem exists_uniform_bound_of_local {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℂ} (hf : ∀ x : X, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C) :
    ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C := by
  choose C hC using hf
  let U (x : X) : Set X := {y | ‖f y‖ ≤ C x}
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover U hC
  obtain ⟨B, hB⟩ := (F.finite_toSet.image C).bddAbove
  refine ⟨B, fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (show y ∈ ⋃ x ∈ F, U x from hF ▸ mem_univ y)
  exact (show ‖f y‖ ≤ C x from hy).trans (hB ⟨x, hx, rfl⟩)

private theorem exists_local_bound_of_radial_germs (c : ℂ) (R t e : ℝ)
    (he : 0 < e) {G Hl Hr : ℂ → ℂ}
    (hl : ContinuousAt Hl (circleMap 0 R t)) (hr : ContinuousAt Hr (circleMap 0 R t))
    (hLeft : ∀ s ∈ Ioo (t - e) t, G (c + circleMap 0 R s) = Hl (circleMap 0 R s))
    (hRight : ∀ s ∈ Ioo t (t + e), G (c + circleMap 0 R s) = Hr (circleMap 0 R s)) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝 (t : Chart), ‖G (c + circleRadialPoint R x)‖ ≤ B := by
  let f (s : ℝ) := G (c + circleMap 0 R s)
  let γ := circleMap 0 R
  let Bl := ‖Hl (γ t)‖ + 1
  let Br := ‖Hr (γ t)‖ + 1
  let B := max ‖f t‖ (max Bl Br)
  have hγ : Continuous γ := continuous_circleMap 0 R
  have hlC : ContinuousAt (fun s => ‖Hl (γ s)‖) t := (hl.comp hγ.continuousAt).norm
  have hrC : ContinuousAt (fun s => ‖Hr (γ s)‖) t := (hr.comp hγ.continuousAt).norm
  have hlBound : ∀ᶠ s in 𝓝 t, ‖Hl (γ s)‖ < Bl :=
    hlC.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have hrBound : ∀ᶠ s in 𝓝 t, ‖Hr (γ s)‖ < Br :=
    hrC.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have he' : Ioo (t - e) (t + e) ∈ 𝓝 t := Ioo_mem_nhds (sub_lt_self _ he) (lt_add_of_pos_right _ he)
  have hB : ∀ᶠ s in 𝓝 t, ‖f s‖ ≤ B := by
    filter_upwards [hlBound, hrBound, he'] with s hsL hsR hs
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hEq : f s = Hl (γ s) := hLeft s ⟨hs.1, hst⟩
      rw [hEq]
      exact hsL.le.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact le_max_left _ _
    · have hEq : f s = Hr (γ s) := hRight s ⟨hts, hs.2⟩
      rw [hEq]
      exact hsR.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨B, ?_⟩
  have hMap : Filter.map (fun s : ℝ => (s : Chart)) (𝓝 t) = 𝓝 (t : Chart) :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (2 * Real.pi))).map_nhds_eq t
  rw [← hMap, eventually_map]
  simpa only [circleRadialPoint_radian_coe, f] using hB

/-- Analytic germs on the good arcs and two analytic angular germs at each
of finitely many vertices give a bounded, measurable (L^2) density on the
normalized Haar chart. The function off the physical circle is irrelevant. -/
theorem memLp_circleDensity_of_analytic_germs {R : ℝ} (hR : 0 < R) (c : ℂ)
    {V : Set ℂ} (hV : V.Finite) {G : ℂ → ℂ}
    (hRegular : ∀ p ∈ sphere c R, p ∉ V → ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H p ∧ G =ᶠ[𝓝[sphere c R] p] H)
    (hVertex : ∀ p ∈ V, p ∈ sphere c R → ∃ t e : ℝ, ∃ Hl Hr : ℂ → ℂ,
      p - c = circleMap 0 R t ∧ 0 < e ∧
      AnalyticAt ℂ Hl (p - c) ∧ AnalyticAt ℂ Hr (p - c) ∧
      (∀ s ∈ Ioo (t - e) t, G (c + circleMap 0 R s) = Hl (circleMap 0 R s)) ∧
      (∀ s ∈ Ioo t (t + e), G (c + circleMap 0 R s) = Hr (circleMap 0 R s))) :
    MemLp (fun x : Chart => G (c + circleRadialPoint R x)) 2 μC := by
  let φ (x : Chart) := c + circleRadialPoint R x
  let F (x : Chart) := G (φ x)
  have hφ : Continuous φ := continuous_const.add (continuous_circleRadialPoint R)
  have hφS (x : Chart) : φ x ∈ sphere c R := by
    simp [φ, norm_circleRadialPoint, abs_of_pos hR]
  have hGood (x : Chart) (hx : φ x ∉ V) : ContinuousAt F x := by
    obtain ⟨H, hH, hEq⟩ := hRegular (φ x) (hφS x) hx
    have ht : Tendsto φ (𝓝 x) (𝓝[sphere c R] (φ x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hφ.continuousAt.tendsto, Eventually.of_forall hφS⟩
    have hLim : Tendsto G (𝓝[sphere c R] (φ x)) (𝓝 (H (φ x))) :=
      (hH.continuousAt.continuousWithinAt.tendsto).congr' hEq.symm
    have he : G (φ x) = H (φ x) := (show ∀ᶠ z in 𝓝[sphere c R] (φ x), G z = H z from hEq).self_of_nhdsWithin (hφS x)
    change Tendsto F (𝓝 x) (𝓝 (G (φ x)))
    rw [he]
    exact hLim.comp ht
  have hBad (x : Chart) (hx : φ x ∈ V) : ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ‖F y‖ ≤ B := by
    obtain ⟨t, e, Hl, Hr, ht, he, hl, hr, hL, hR'⟩ := hVertex (φ x) hx (hφS x)
    have hxt : (t : Chart) = x := by
      apply injective_translated_circleRadialPoint hR c
      change φ (t : Chart) = φ x
      rw [show φ (t : Chart) = c + circleMap 0 R t by
        dsimp only [φ]; rw [circleRadialPoint_radian_coe], ← ht, add_comm, sub_add_cancel]
    obtain ⟨B, hB⟩ := exists_local_bound_of_radial_germs c R t e he
      (ht ▸ hl.continuousAt) (ht ▸ hr.continuousAt) hL hR'
    exact ⟨B, hxt ▸ hB⟩
  have hFmeas : Measurable F := by
    have hc : ContinuousOn F (φ ⁻¹' V)ᶜ := fun x hx => (hGood x hx).continuousWithinAt
    exact hc.measurable_of_countable_compl (by
      rw [compl_compl]
      exact (finite_exceptional_circleAngles hR c hV).countable)
  obtain ⟨B, hB⟩ := exists_uniform_bound_of_local (f := F) (fun x => by
    by_cases hx : φ x ∈ V
    · exact hBad x hx
    · have hc := (hGood x hx).norm.tendsto
      exact ⟨‖F x‖ + 1, (hc.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ ht => ht.le⟩)
  exact MemLp.of_bound hFmeas.aestronglyMeasurable B (Eventually.of_forall hB)

/-- The entrywise angular (L^2) class of an actual matrix density exists
under the regular and vertex germ hypotheses used in physical Cauchy
reconstruction. Values at the exceptional points may be chosen freely. -/
theorem exists_matrixCircleL2_representative_of_analytic_germs {R : ℝ} (hR : 0 < R) (c : ℂ)
    {V : Set ℂ} (hV : V.Finite) {G : ℂ → RHMatrix}
    (hRegular : ∀ p ∈ sphere c R, p ∉ V → ∃ H : ℂ → RHMatrix,
      AnalyticAt ℂ H p ∧ G =ᶠ[𝓝[sphere c R] p] H)
    (hVertex : ∀ p ∈ V, ∀ i j : Fin 2, p ∈ sphere c R →
      ∃ t e : ℝ, ∃ Hl Hr : ℂ → ℂ,
        p - c = circleMap 0 R t ∧ 0 < e ∧
        AnalyticAt ℂ Hl (p - c) ∧ AnalyticAt ℂ Hr (p - c) ∧
        (∀ s ∈ Ioo (t - e) t, G (c + circleMap 0 R s) i j = Hl (circleMap 0 R s)) ∧
        (∀ s ∈ Ioo t (t + e), G (c + circleMap 0 R s) i j = Hr (circleMap 0 R s))) :
    ∃ f : MatrixCircleL2 (Fin 2) (2 * Real.pi),
      ∀ i j : Fin 2, (f i j : Chart → ℂ) =ᵐ[μC]
        fun x => G (c + circleRadialPoint R x) i j := by
  have hMem (i j : Fin 2) :
      MemLp (fun x : Chart => G (c + circleRadialPoint R x) i j) 2 μC := by
    apply memLp_circleDensity_of_analytic_germs hR c hV
      (G := fun z => G z i j) ?_ (fun p hpV hpS => hVertex p hpV i j hpS)
    intro p hp hpV
    obtain ⟨H, hH, hEq⟩ := hRegular p hp hpV
    refine ⟨fun z => H z i j, ((rhEntryCLM i j).analyticAt _).comp hH, ?_⟩
    exact hEq.mono (fun z hz => congrArg (fun M : RHMatrix => M i j) hz)
  refine ⟨fun i j => (hMem i j).toLp _, ?_⟩
  exact fun i j => (hMem i j).coeFn_toLp

end PainleveOrthogonalSymplectic
