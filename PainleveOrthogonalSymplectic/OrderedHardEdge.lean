module

public import PainleveOrthogonalSymplectic.JacobiWindowLimit
import all SymplecticOrthogonal.JacobiOrderedLimit
import Batteries.Tactic.OpenPrivate

/-! The ordered Jacobi hard-edge limit in (151). Compact window counts give
the lower rectangles after excluding particles below a cutoff. -/

open Filter MeasureTheory Set SymplecticOrthogonal InverseWishart
open scoped ENNReal Topology

open private scaledRow measurable_scaledRow lowerRectangle
  measurableSet_lowerRectangle mem_lowerRectangle jacobiTruncatedEvent besselTruncatedEvent
  measurableSet_jacobiTruncatedEvent measurableSet_besselTruncatedEvent
  abs_measureReal_sub_le_of_agree_off jacobi_count_agrees_off_near_zero
  bessel_count_agrees_off_near_zero measureReal_eq_zero_of_ae_notMem
  from SymplecticOrthogonal.JacobiOrderedLimit

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The near-zero estimates used to remove the lower cutoff in Section 5. -/
@[expose] public def JacobiBesselNearZero (a b : ℝ) (ν : ProbabilityMeasure Omega) : Prop :=
  ∃ δ₀ > (0 : ℝ), ∃ Cj Cb : ℝ, 0 ≤ Cj ∧ 0 ≤ Cb ∧
    (∀ δ ∈ Ioc 0 δ₀, ∀ᶠ N : ℕ in atTop,
      (jacobiLaw N a b).real {x | ∃ j, (N : ℝ) ^ 2 * x j ≤ δ} ≤ Cj * δ ^ (a + 1)) ∧
    ∀ δ ∈ Ioc 0 δ₀,
      ν.toMeasure.real {ω | ∃ j, besselPoint ω j ≤ δ} ≤ Cb * δ ^ (a + 1)

private theorem tendsto_truncatedCounts {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν)
    {l : ℕ} {δ : ℝ} (t : Fin l → ℝ) (k : Fin l → ℕ) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (jacobiLaw N a b).real
        {x | ∀ j, k j ≤ jacobiWindowCount (Ioc δ (t j)) (fun i => (N : ℝ) ^ 2 * x i)})
      atTop (𝓝 (ν.toMeasure.real
        {ω | ∀ j, k j ≤ ({i : ℕ | besselPoint ω i ∈ Ioc δ (t j)} : Set ℕ).ncard})) := by
  classical
  obtain ⟨R, m, s, I, hδR, hsm, hd, hss, hcover⟩ := exists_ioc_membership_partition δ t
  let S : Set (Fin m → ℕ) := {c | ∀ j, k j ≤ ∑ i ∈ I j, c i}
  have hdisjoint := jacobiDisjointWindowCountConvergence_all a b ν ha hb hν m s hsm hd δ R hδ hδR hss S
  have hfinite (N : ℕ) :
      {x : Fin N → ℝ | (fun i => jacobiWindowCount (s i) (fun j => (N : ℝ) ^ 2 * x j)) ∈ S} =
      {x : Fin N → ℝ | ∀ j, k j ≤ jacobiWindowCount (Ioc δ (t j)) (fun i => (N : ℝ) ^ 2 * x i)} := by
    ext x
    change (∀ j, k j ≤ ∑ i ∈ I j, jacobiWindowCount (s i) (fun q => (N : ℝ) ^ 2 * x q)) ↔ _
    refine forall_congr' fun j => ?_
    simp only [jacobiWindowCount_eq_ncard]
    change k j ≤ ∑ i ∈ I j, ((fun q => (N : ℝ) ^ 2 * x q) ⁻¹' s i).ncard ↔
      k j ≤ ((fun q => (N : ℝ) ^ 2 * x q) ⁻¹' Ioc δ (t j)).ncard
    rw [← hcover j, ncard_preimage_biUnion (I j) s hd _ (fun _ => Set.toFinite _)]
  have hlimit :
      {ω | (fun i => ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard) ∈ S} =ᵐ[ν.toMeasure]
      {ω | ∀ j, k j ≤ ({i : ℕ | besselPoint ω i ∈ Ioc δ (t j)} : Set ℕ).ncard} := by
    filter_upwards [ae_tendsto_besselPoint_atTop ha hν] with ω hω
    have hfin (i : Fin m) : (besselPoint ω ⁻¹' s i).Finite :=
      (finite_sublevel_of_tendsto_atTop hω R).subset fun _ hx => (hss i hx).2
    apply propext
    change (∀ j, k j ≤ ∑ i ∈ I j, (besselPoint ω ⁻¹' s i).ncard) ↔ _
    refine forall_congr' fun j => ?_
    change k j ≤ _ ↔ k j ≤ (besselPoint ω ⁻¹' Ioc δ (t j)).ncard
    rw [← hcover j, ncard_preimage_biUnion (I j) s hd _ hfin]
  have hE := congrArg ENNReal.toReal (measure_congr hlimit)
  change ν.toMeasure.real _ = ν.toMeasure.real _ at hE
  simpa only [hfinite, hE] using hdisjoint

private theorem abs_jacobi_prefix_measure_sub_truncated_le {N l : ℕ} (hl : l ≤ N)
    {a b δ : ℝ} (ha : -1 < a) (hb : -1 < b) (t : Fin l → ℝ) :
    |(jacobiLaw N a b).real ((finitePrefix l ∘ scaledRow) ⁻¹' lowerRectangle t) -
      (jacobiLaw N a b).real (jacobiTruncatedEvent δ t)| ≤ (jacobiLaw N a b).real {x | ∃ j, scaledRow x j ≤ δ} := by
  have : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  have hA := (measurableSet_lowerRectangle t).preimage
    ((measurable_finitePrefix N l).comp (measurable_scaledRow N))
  have hB := measurableSet_jacobiTruncatedEvent (N := N) δ t
  apply abs_measureReal_sub_le_of_agree_off (μ := jacobiLaw N a b)
    (E := {x | ∃ j, scaledRow x j ≤ δ}) hA hB ?_
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx hxδ
  exact jacobi_count_agrees_off_near_zero hl hx.1.monotone
    (fun j => lt_of_not_ge fun hj => hxδ ⟨j, hj⟩) t

private theorem abs_bessel_prefix_measure_sub_truncated_le {l : ℕ} {a δ : ℝ}
    (ha : -1 < a) {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) (t : Fin l → ℝ) :
    |ν.toMeasure.real ((infinitePrefix l ∘ besselPoint) ⁻¹' lowerRectangle t) -
      ν.toMeasure.real (besselTruncatedEvent δ t)| ≤ ν.toMeasure.real {ω | ∃ j, besselPoint ω j ≤ δ} := by
  have hA := (measurableSet_lowerRectangle t).preimage
    ((measurable_infinitePrefix l).comp measurable_besselPoint)
  have hB := measurableSet_besselTruncatedEvent δ t
  apply abs_measureReal_sub_le_of_agree_off (μ := ν.toMeasure)
    (E := {ω | ∃ j, besselPoint ω j ≤ δ}) hA hB ?_
  filter_upwards [ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw ha hν),
    ae_tendsto_besselPoint_atTop ha hν] with ω hmono ht hω
  exact bessel_count_agrees_off_near_zero hmono.1.monotone ht
    (fun j => lt_of_not_ge fun hj => hω ⟨j, hj⟩) t

private theorem tendsto_ordered_prefix_rectangle {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) (hzero : JacobiBesselNearZero a b ν) {l : ℕ} (t : Fin l → ℝ) :
    Tendsto (fun N : ℕ =>
      (jacobiLaw N a b).real ((finitePrefix l ∘ scaledRow) ⁻¹' lowerRectangle t)) atTop
      (𝓝 (ν.toMeasure.real ((infinitePrefix l ∘ besselPoint) ⁻¹' lowerRectangle t))) := by
  let p (N : ℕ) := (jacobiLaw N a b).real ((finitePrefix l ∘ scaledRow) ⁻¹' lowerRectangle t)
  let q := ν.toMeasure.real ((infinitePrefix l ∘ besselPoint) ⁻¹' lowerRectangle t)
  have hνpos := ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw ha hν)
  by_cases ht : ∀ i, 0 < t i
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ₀, hδ₀, Cj, Cb, _, _, hJ, hB⟩ := hzero
    have hpower : Tendsto (fun δ : ℝ => (Cj + Cb) * δ ^ (a + 1)) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have he : 0 < a + 1 := by linarith
      simpa only [Real.zero_rpow he.ne', mul_zero] using
        (ht.rpow_const (Or.inr he.le)).const_mul (Cj + Cb)
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        δ ∈ Ioc 0 δ₀ ∧ (Cj + Cb) * δ ^ (a + 1) < ε / 2 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ₀),
        (tendsto_order.mp hpower).2 _ (half_pos hε)] with δ hpos hδ hbd
      exact ⟨⟨hpos, hδ.le⟩, hbd⟩
    obtain ⟨δ, hδ, hsmall⟩ := hev.exists
    let pδ (N : ℕ) := (jacobiLaw N a b).real (jacobiTruncatedEvent δ t)
    let qδ := ν.toMeasure.real (besselTruncatedEvent δ t)
    have hpδ : Tendsto pδ atTop (𝓝 qδ) :=
      tendsto_truncatedCounts ha hb hν t (fun i => i.val + 1) hδ.1
    have hqbd : dist qδ q ≤ Cb * δ ^ (a + 1) := by
      rw [dist_comm, Real.dist_eq]
      exact (abs_bessel_prefix_measure_sub_truncated_le ha hν t).trans (hB δ hδ)
    filter_upwards [Metric.tendsto_nhds.mp hpδ (ε / 2) (by positivity),
      eventually_ge_atTop l, hJ δ hδ] with N hN hl hbd
    have hpbd : dist (p N) (pδ N) ≤ Cj * δ ^ (a + 1) := by
      rw [Real.dist_eq]
      exact (abs_jacobi_prefix_measure_sub_truncated_le hl ha hb t).trans hbd
    change dist (p N) q < ε
    refine (dist_triangle4 (p N) (pδ N) qδ q).trans_lt ?_
    linarith only [hpbd, hqbd, hN, hsmall, add_mul Cj Cb (δ ^ (a + 1))]
  · push Not at ht
    obtain ⟨i, hi⟩ := ht
    have hq : q = 0 := by
      apply measureReal_eq_zero_of_ae_notMem
      filter_upwards [hνpos] with ω hω hmem
      exact (not_le_of_gt (hi.trans_lt (hω.2 i.val)))
        ((mem_lowerRectangle.mp hmem) i)
    have hp : p =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_ge_atTop l, eventually_gt_atTop (0 : ℕ)] with N hNl hN
      have : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
      apply measureReal_eq_zero_of_ae_notMem
      filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx hmem
      have hn : (0 : ℝ) < N := by exact_mod_cast hN
      have hj : i.val < N := i.isLt.trans_le hNl
      have hxi : 0 < finitePrefix l (scaledRow x) i := by
        unfold finitePrefix
        rw [dite_eq_left hj]
        exact mul_pos (sq_pos_of_pos hn) (hx.2 _)
      exact (not_le_of_gt (hi.trans_lt hxi)) ((mem_lowerRectangle.mp hmem) i)
    change Tendsto p atTop (𝓝 q)
    rw [hq]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hp.symm

/-- Convergence of the finite ordered prefixes to the quarter-scale Bessel
prefix. Both edge shapes range over the full Jacobi integrability domain. -/
public theorem tendsto_jacobiOrderedPrefix {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν)
    (hzero : JacobiBesselNearZero a b ν) (l : ℕ) :
    Tendsto (fun N => ProbabilityMeasure.map
      (⟨jacobiLaw N a b, jacobi_isProbability N a b ha hb⟩ :
        ProbabilityMeasure (Fin N → ℝ))
          (fun x => finitePrefix l (fun j => (N : ℝ) ^ 2 * x j)))
      atTop (𝓝 (ν.map (fun ω => infinitePrefix l (besselPoint ω)))) := by
  let μ (N : ℕ) : ProbabilityMeasure (Fin N → ℝ) :=
    ⟨jacobiLaw N a b, jacobi_isProbability N a b ha hb⟩
  let fN (N : ℕ) : (Fin N → ℝ) → Fin l → ℝ := finitePrefix l ∘ scaledRow
  let fν : InverseWishart.Omega → Fin l → ℝ := infinitePrefix l ∘ besselPoint
  have hfN (N : ℕ) : Measurable (fN N) :=
    (measurable_finitePrefix N l).comp (measurable_scaledRow N)
  have hfν : Measurable fν := (measurable_infinitePrefix l).comp measurable_besselPoint
  have hweak : Tendsto (fun N => (μ N).map (fN N)) atTop (𝓝 (ν.map fν)) := by
    apply tendsto_probabilityMeasure_of_lowerRectangles
    intro t
    change Tendsto (fun N => ((μ N).map (fN N)).toMeasure.real (lowerRectangle t)) atTop
      (𝓝 ((ν.map fν).toMeasure.real (lowerRectangle t)))
    simp_rw [Measure.real, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (hfN _) (measurableSet_lowerRectangle _),
      Measure.map_apply hfν (measurableSet_lowerRectangle _)]
    exact tendsto_ordered_prefix_rectangle ha hb hν hzero t
  exact hweak

end

end PainleveOrthogonalSymplectic
