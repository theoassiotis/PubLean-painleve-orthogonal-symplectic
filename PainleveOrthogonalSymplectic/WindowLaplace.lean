module

public import PainleveOrthogonalSymplectic.InverseSumCutoffs
public import PainleveOrthogonalSymplectic.LaplaceContinuity

/-! Convergence of the Laplace integrals for the middle window in (156).
A fixed ordered prefix gives (152). Its error is supported on the event
that the next ordered particle is below the upper cutoff. -/

open Filter MeasureTheory Set SymplecticOrthogonal InverseWishart
open scoped BigOperators ENNReal Topology

namespace PainleveOrthogonalSymplectic

noncomputable section

private def prefixWindowSum {l : ℕ} (ε c : ℝ) (y : Fin l → ℝ) : ℝ :=
  ∑ j, inverseWindowWeight ε c (y j)

private theorem measurable_prefixWindowSum (l : ℕ) (ε c : ℝ) :
    Measurable (@prefixWindowSum l ε c) :=
  Finset.measurable_sum _ fun j _ =>
    (measurable_inverseWindowWeight ε c).comp (measurable_pi_apply j)

private theorem prefixWindowSum_nonneg {l : ℕ} {ε c : ℝ} (hε : 0 ≤ ε) (y : Fin l → ℝ) :
    0 ≤ prefixWindowSum ε c y :=
  Finset.sum_nonneg fun j _ => inverseWindowWeight_nonneg hε (y j)

private def laplaceTest (z : ℝ) (hz : 0 ≤ z) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => Real.exp (-z * max y 0),
      Real.continuous_exp.comp ((continuous_id.max continuous_const).const_mul (-z))⟩
    1 (fun x y => by
      have h (v : ℝ) : Real.exp (-z * max v 0) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (le_max_right _ _))
      change dist (Real.exp (-z * max x 0)) (Real.exp (-z * max y 0)) ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [Real.exp_nonneg (-z * max x 0),
        Real.exp_nonneg (-z * max y 0), h x, h y])

private theorem tendsto_prefixWindowLaplace {a b ε c z : ℝ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (hzero : JacobiBesselNearZero a b ν)
    (hε : 0 < ε) (hz : 0 ≤ z)
    (hatom : ∀ᵐ ω ∂ν.toMeasure, ∀ j, besselPoint ω j ≠ ε ∧ besselPoint ω j ≠ c) (l : ℕ) :
    Tendsto (fun N : ℕ => laplace (jacobiLaw N a b)
      (fun x => prefixWindowSum ε c (finitePrefix l (fun j => (N : ℝ)^2 * x j))) z) atTop
      (𝓝 (laplace ν.toMeasure (fun ω => prefixWindowSum ε c (infinitePrefix l (besselPoint ω))) z)) := by
  let μ (N : ℕ) : ProbabilityMeasure (Fin N → ℝ) := ⟨jacobiLaw N a b, jacobi_isProbability N a b ha hb⟩
  let p (N : ℕ) (x : Fin N → ℝ) := finitePrefix l (fun j => (N : ℝ)^2 * x j)
  let q (ω : Omega) := infinitePrefix l (besselPoint ω)
  let F := @prefixWindowSum l ε c
  have hp (N : ℕ) : Measurable (p N) := (measurable_finitePrefix N l).comp
    (Measurable.of_eval fun j => (measurable_pi_apply j).const_mul _)
  have hq : Measurable q := (measurable_infinitePrefix l).comp measurable_besselPoint
  have hF : Measurable F := measurable_prefixWindowSum l ε c
  let U : Set (Fin l → ℝ) := {y | ∀ i, y i ≠ ε ∧ y i ≠ c}
  have hU : MeasurableSet U := by
    have he : U = ⋂ i : Fin l, (fun y : Fin l → ℝ => y i) ⁻¹' ({ε, c} : Set ℝ)ᶜ := by
      ext y
      simp [U]
    rw [he]
    exact MeasurableSet.iInter fun _ => (MeasurableSet.compl (Set.toFinite _).measurableSet).preimage
      (measurable_pi_apply _)
  have hcont : ∀ᵐ y ∂(ν.map q).toMeasure, ContinuousAt F y := by
    have hgood : ∀ᵐ y ∂(ν.map q).toMeasure, y ∈ U := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact (ae_map_iff hq.aemeasurable (p := fun y => y ∈ U) hU).2
        (hatom.mono fun ω hω i => hω i.val)
    filter_upwards [hgood] with y hy
    unfold F prefixWindowSum ContinuousAt
    apply tendsto_finsetSum
    intro j _
    have hAt : ContinuousAt (fun p : Fin l → ℝ => p j) y :=
      (continuous_apply j).continuousAt
    exact ContinuousAt.comp' (f := fun p : Fin l → ℝ => p j) (x := y)
      (continuousAt_inverseWindowWeight hε (hy j).1 (hy j).2) hAt
  have hweak := tendsto_probabilityMeasure_map_of_ae_continuousAt hF hcont
    (tendsto_jacobiOrderedPrefix ha hb hν hzero l)
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak (laplaceTest z hz)
  have hMap (N : ℕ) : ((μ N).map (p N)).map F = (μ N).map (F ∘ p N) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hF (hp N)
  have hMapν : (ν.map q).map F = ν.map (F ∘ q) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hF hq
  change Tendsto (fun N => ∫ y, (laplaceTest z hz) y ∂(((μ N).map (p N)).map F).toMeasure)
    atTop (𝓝 (∫ y, (laplaceTest z hz) y ∂((ν.map q).map F).toMeasure)) at htest
  simp_rw [hMap, hMapν, ProbabilityMeasure.toMeasure_map,
    integral_map (hF.comp (hp _)).aemeasurable (laplaceTest z hz).continuous.measurable.aestronglyMeasurable,
    integral_map (hF.comp hq).aemeasurable (laplaceTest z hz).continuous.measurable.aestronglyMeasurable] at htest
  have hmax (y : Fin l → ℝ) : max (prefixWindowSum ε c y) 0 = prefixWindowSum ε c y :=
    max_eq_left (prefixWindowSum_nonneg hε.le y)
  simpa only [laplace, laplaceTest, BoundedContinuousFunction.mkOfBound_coe,
    ContinuousMap.coe_mk, Function.comp_apply, F, p, q, μ, ProbabilityMeasure.coe_mk, hmax] using htest

private theorem finite_window_eq_prefix {N l : ℕ} {ε c : ℝ} {x : Fin N → ℝ}
    (hl : l ≤ N) (hx : ∀ j : Fin N, l ≤ j.val → c ≤ (N : ℝ)^2 * x j) :
    jacobiInverseWindow ε c x =
      prefixWindowSum ε c (finitePrefix l (fun j => (N : ℝ)^2 * x j)) := by
  classical
  let e : Fin l ↪ Fin N := Fin.castLEEmb hl
  let s : Finset (Fin N) := Finset.univ.map e
  unfold jacobiInverseWindow prefixWindowSum
  rw [← Finset.sum_subset (Finset.subset_univ s) (by
    intro j _ hj
    have hj' : l ≤ j.val := by
      by_contra hn
      obtain hjl := Nat.lt_of_not_ge hn
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, hjl⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    exact indicator_of_notMem (fun hjm : (N : ℝ)^2 * x j ∈ Ico ε c => (hx j hj').not_gt hjm.2) _)]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finitePrefix, dite_eq_left (j.isLt.trans_le hl)]
  rfl

private theorem infinite_window_eq_prefix {l : ℕ} {ε c : ℝ} {ω : Omega}
    (hω : ∀ j : ℕ, l ≤ j → c ≤ besselPoint ω j) :
    besselInverseWindow ε c ω = prefixWindowSum ε c (infinitePrefix l (besselPoint ω)) := by
  unfold besselInverseWindow prefixWindowSum
  rw [tsum_eq_sum (s := Finset.range l) (by
    intro j hj
    have hj' : l ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    exact indicator_of_notMem (fun hjm : besselPoint ω j ∈ Ico ε c => (hω j hj').not_gt hjm.2) _),
    ← Fin.sum_univ_eq_sum_range (fun j => inverseWindowWeight ε c (besselPoint ω j))]
  rfl

private def prefixErrorEvent {ι Ω : Type*} (v : ι → Ω → ℝ) (idx : ι → ℕ)
    (l : ℕ) (c : ℝ) : Set Ω :=
  {ω | ∃ j, l ≤ idx j ∧ v j ω < c}

private theorem measurableSet_prefixErrorEvent {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {v : ι → Ω → ℝ} (hv : ∀ j, Measurable (v j)) (idx : ι → ℕ) (l : ℕ) (c : ℝ) :
    MeasurableSet (prefixErrorEvent v idx l c) := by
  rw [show prefixErrorEvent v idx l c = ⋃ j, {ω | l ≤ idx j ∧ v j ω < c} by
    ext ω; simp [prefixErrorEvent]]
  exact MeasurableSet.iUnion fun j =>
    (MeasurableSet.const _).inter (measurableSet_lt (hv j) measurable_const)

private theorem laplace_dist_le_measure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hX₀ : 0 ≤ᵐ[μ] X) (hY₀ : 0 ≤ᵐ[μ] Y)
    {E : Set Ω} (hE : MeasurableSet E) (hcut : ∀ᵐ ω ∂μ, ω ∉ E → X ω = Y ω)
    {z : ℝ} (hz : 0 ≤ z) : dist (laplace μ X z) (laplace μ Y z) ≤ μ.real E := by
  simpa using laplace_dist_le_measure_add_tail
    (T := fun _ => 0) hX hY measurable_const hX₀ hY₀ (ae_of_all _ fun _ => le_rfl) hE
    (hcut.mono fun _ h hE => by simpa using h hE) (C := 0) le_rfl hz (by simp)

private def prefixErrorTest (c : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => min 1 (max 0 (c + 1 - y)),
      continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))⟩
    1 (fun x y => by
      change dist (min 1 (max 0 (c + 1 - x))) (min 1 (max 0 (c + 1 - y))) ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [min_le_left (1 : ℝ) (max 0 (c + 1 - x)),
        min_le_left (1 : ℝ) (max 0 (c + 1 - y)),
        le_min (show (0 : ℝ) ≤ 1 from zero_le_one) (le_max_left (0 : ℝ) (c + 1 - x)),
        le_min (show (0 : ℝ) ≤ 1 from zero_le_one) (le_max_left (0 : ℝ) (c + 1 - y))])

private theorem prefixErrorTest_mem (c y : ℝ) : prefixErrorTest c y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem prefixErrorTest_eq_one {c y : ℝ} (hy : y ≤ c) : prefixErrorTest c y = 1 := by
  change min (1 : ℝ) (max 0 (c + 1 - y)) = 1
  apply min_eq_left
  exact le_max_of_le_right (by linarith)

private theorem prefixErrorTest_eq_zero {c y : ℝ} (hy : c + 1 ≤ y) :
    prefixErrorTest c y = 0 := by
  change min (1 : ℝ) (max 0 (c + 1 - y)) = 0
  rw [max_eq_left (sub_nonpos.mpr hy), min_eq_right zero_le_one]

private theorem prefixError_measure_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    {Y : Ω → ℝ} (hY : Measurable Y) {c : ℝ} (hEY : ∀ᵐ x ∂μ, x ∈ E → Y x ≤ c) :
    μ.real E ≤ ∫ ω, prefixErrorTest c (Y ω) ∂μ := by
  have hI : Integrable (fun x => prefixErrorTest c (Y x)) μ := by
    apply Integrable.of_bound ((prefixErrorTest c).continuous.measurable.comp hY).aestronglyMeasurable 1
    exact ae_of_all _ fun x => by
      change ‖prefixErrorTest c (Y x)‖ ≤ 1
      rw [Real.norm_of_nonneg (prefixErrorTest_mem c _).1]
      exact (prefixErrorTest_mem c _).2
  rw [← mul_one (μ.real E), ← smul_eq_mul, ← integral_indicator_const _ hE]
  apply integral_mono_ae ((integrable_const _).indicator hE) hI
  filter_upwards [hEY] with x hx
  by_cases h : x ∈ E
  · rw [indicator_of_mem h, prefixErrorTest_eq_one (hx h)]
  · rw [indicator_of_notMem h]
    exact (prefixErrorTest_mem c _).1

private theorem tendsto_bessel_prefixErrorTest {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (c : ℝ) :
    Tendsto (fun l : ℕ => ∫ ω, prefixErrorTest c (besselPoint ω l) ∂ν.toMeasure) atTop (𝓝 0) := by
  rw [← show (∫ _ : Omega, (0 : ℝ) ∂ν.toMeasure) = 0 by simp]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 1)
  · exact Eventually.of_forall fun l =>
      ((prefixErrorTest c).continuous.measurable.comp
        ((measurable_pi_apply l).comp measurable_besselPoint)).aestronglyMeasurable
  · exact Eventually.of_forall fun l => ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (prefixErrorTest_mem c _).1]
      exact (prefixErrorTest_mem c _).2
  · exact integrable_const _
  · filter_upwards [ae_tendsto_besselPoint_atTop ha hν] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (eventually_ge_atTop (c + 1))] with _ h
    exact (prefixErrorTest_eq_zero h).symm

private theorem tendsto_jacobi_prefixErrorTest {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (hzero : JacobiBesselNearZero a b ν)
    (l : ℕ) (c : ℝ) :
    Tendsto (fun N : ℕ => ∫ x, prefixErrorTest c
        (finitePrefix (l + 1) (fun j => (N : ℝ)^2 * x j) (Fin.last l)) ∂jacobiLaw N a b)
      atTop (𝓝 (∫ ω, prefixErrorTest c (besselPoint ω l) ∂ν.toMeasure)) := by
  let μ (N : ℕ) : ProbabilityMeasure (Fin N → ℝ) := ⟨jacobiLaw N a b, jacobi_isProbability N a b ha hb⟩
  let p (N : ℕ) (x : Fin N → ℝ) := finitePrefix (l + 1) (fun j => (N : ℝ)^2 * x j)
  let q (ω : Omega) := infinitePrefix (l + 1) (besselPoint ω)
  let F := (prefixErrorTest c).compContinuous ⟨fun y : Fin (l + 1) → ℝ => y (Fin.last l), continuous_apply _⟩
  have hp (N : ℕ) : Measurable (p N) := (measurable_finitePrefix N _).comp
    (Measurable.of_eval fun j => (measurable_pi_apply j).const_mul _)
  have hq : Measurable q := (measurable_infinitePrefix _).comp measurable_besselPoint
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_jacobiOrderedPrefix ha hb hν hzero (l + 1)) F
  change Tendsto (fun N => ∫ y, F y ∂((μ N).map (p N)).toMeasure) atTop
    (𝓝 (∫ y, F y ∂(ν.map q).toMeasure)) at ht
  simp_rw [ProbabilityMeasure.toMeasure_map,
    integral_map (hp _).aemeasurable F.continuous.measurable.aestronglyMeasurable,
    integral_map hq.aemeasurable F.continuous.measurable.aestronglyMeasurable] at ht
  exact ht

/-- The fixed-window inverse sums have converging Laplace integrals, as in (156). -/
public theorem tendsto_jacobiInverseWindowLaplace {a b ε c z : ℝ}
    (ha : -1 < a) (hb : -1 < b) {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν)
    (hzero : JacobiBesselNearZero a b ν) (hε : 0 < ε) (hz : 0 ≤ z)
    (hatom : ∀ᵐ ω ∂ν.toMeasure, ∀ j, besselPoint ω j ≠ ε ∧ besselPoint ω j ≠ c) :
    Tendsto (fun N : ℕ => laplace (jacobiLaw N a b) (jacobiInverseWindow ε c) z)
      atTop (𝓝 (laplace ν.toMeasure (besselInverseWindow ε c) z)) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let V (N : ℕ) (j : Fin N) (x : Fin N → ℝ) := (N : ℝ)^2 * x j
  let W (j : ℕ) (ω : Omega) := besselPoint ω j
  have hV (N : ℕ) (j : Fin N) : Measurable (V N j) := (measurable_pi_apply j).const_mul _
  have hW (j : ℕ) : Measurable (W j) := (measurable_pi_apply j).comp measurable_besselPoint
  obtain ⟨l, hl⟩ := ((tendsto_order.mp (tendsto_bessel_prefixErrorTest ha hν c)).2
    (η / 4) (by positivity)).exists
  let J (N : ℕ) : Set (Fin N → ℝ) := prefixErrorEvent (V N) Fin.val l c
  let B : Set Omega := prefixErrorEvent W id l c
  have hJ (N : ℕ) : MeasurableSet (J N) := measurableSet_prefixErrorEvent (hV N) _ _ _
  have hB : MeasurableSet B := measurableSet_prefixErrorEvent hW _ _ _
  let p (N : ℕ) (x : Fin N → ℝ) := finitePrefix l (fun j => V N j x)
  let q (ω : Omega) := infinitePrefix l (besselPoint ω)
  have hp (N : ℕ) : Measurable (p N) := (measurable_finitePrefix N _).comp (Measurable.of_eval (hV N))
  have hq : Measurable q := (measurable_infinitePrefix _).comp measurable_besselPoint
  have hνmono := ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw ha hν)
  have hBbound : ν.toMeasure.real B < η / 4 := by
    refine (prefixError_measure_le hB (hW l) ?_).trans_lt hl
    filter_upwards [hνmono] with ω hω
    rintro ⟨j, hj, hjc⟩
    exact (hω.1.monotone hj).trans hjc.le
  have hBlap : dist (laplace ν.toMeasure (prefixWindowSum ε c ∘ q) z)
      (laplace ν.toMeasure (besselInverseWindow ε c) z) ≤ ν.toMeasure.real B := by
    rw [dist_comm]
    apply laplace_dist_le_measure (measurable_besselInverseWindow ε c)
      ((measurable_prefixWindowSum l ε c).comp hq)
      (ae_of_all _ fun ω => tsum_nonneg fun j => inverseWindowWeight_nonneg hε.le _)
      (ae_of_all _ fun ω => prefixWindowSum_nonneg hε.le _) hB _ hz
    exact ae_of_all _ fun ω h => infinite_window_eq_prefix fun j hj =>
      le_of_not_gt fun hjc => h ⟨j, hj, hjc⟩
  have hJL := tendsto_jacobi_prefixErrorTest ha hb hν hzero l c
  have hPL := tendsto_prefixWindowLaplace ha hb hν hzero hε hz hatom l
  filter_upwards [(tendsto_order.mp hJL).2 (η / 3) (by linarith),
    Metric.tendsto_nhds.mp hPL (η / 3) (by positivity),
    eventually_ge_atTop (l+1)] with N hjl hpl hlN
  have hNl : l < N := hlN
  have : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  let f (x : Fin N → ℝ) := finitePrefix (l + 1) (fun j => V N j x) (Fin.last l)
  have hf : Measurable f := (measurable_pi_apply (Fin.last l)).comp
    ((measurable_finitePrefix N _).comp (Measurable.of_eval (hV N)))
  have hf_eq (x : Fin N → ℝ) : f x = V N ⟨l, hNl⟩ x := by
    simp only [f, finitePrefix, Fin.val_last, dite_eq_left hNl]
  have hJbound : (jacobiLaw N a b).real (J N) < η / 3 := by
    refine (prefixError_measure_le (hJ N) hf ?_).trans_lt hjl
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx h
    obtain ⟨j, hj, hjc⟩ := h
    rw [hf_eq]
    exact (mul_le_mul_of_nonneg_left (hx.1.monotone hj) (sq_nonneg _)).trans hjc.le
  have hJlap : dist (laplace (jacobiLaw N a b) (jacobiInverseWindow ε c) z)
      (laplace (jacobiLaw N a b) (prefixWindowSum ε c ∘ p N) z) ≤ (jacobiLaw N a b).real (J N) := by
    apply laplace_dist_le_measure (measurable_jacobiInverseWindow N ε c)
      ((measurable_prefixWindowSum l ε c).comp (hp N))
      (ae_of_all _ fun x => Finset.sum_nonneg fun j _ => inverseWindowWeight_nonneg hε.le _)
      (ae_of_all _ fun x => prefixWindowSum_nonneg hε.le _) (hJ N) _ hz
    exact ae_of_all _ fun x h => finite_window_eq_prefix hNl.le fun j hj =>
      le_of_not_gt fun hjc => h ⟨j, hj, hjc⟩
  change dist (laplace (jacobiLaw N a b) (prefixWindowSum ε c ∘ p N) z)
    (laplace ν.toMeasure (prefixWindowSum ε c ∘ q) z) < η / 3 at hpl
  exact (dist_triangle4 _ (laplace (jacobiLaw N a b) (prefixWindowSum ε c ∘ p N) z)
    (laplace ν.toMeasure (prefixWindowSum ε c ∘ q) z) _).trans_lt
    (by linarith only [hη, hJlap, hJbound, hpl, hBlap, hBbound])

end

end PainleveOrthogonalSymplectic
