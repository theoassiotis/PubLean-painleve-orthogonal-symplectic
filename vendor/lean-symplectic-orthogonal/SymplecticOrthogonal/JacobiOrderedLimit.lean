module

public import SymplecticOrthogonal.JacobiEdgeTightness
public import SymplecticOrthogonal.JacobiProjectionLaw
public import SymplecticOrthogonal.OrderedPointCounts

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! From compact-window count convergence to the ordered Jacobi hard edge. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- Joint lower-bound events for the counts in finitely many intervals `(δ,tᵢ]`.
The natural cardinalities on the Bessel side are finite almost surely. -/
def JacobiTruncatedCountConvergence : Prop :=
  ∀ (a b : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
    0 < a → -1 < b → IsBesselLaw a ν →
    ∀ (l : ℕ) (δ : ℝ) (t : Fin l → ℝ) (k : Fin l → ℕ),
      0 < δ → (∀ i, δ < t i) →
      Tendsto (fun N : ℕ => (jacobiLaw N a b).real
          {x | ∀ i, k i ≤ jacobiWindowCount (Ioc δ (t i)) (fun j => (N : ℝ)^2 * x j)})
        atTop (𝓝 (ν.toMeasure.real
          {ω | ∀ i, k i ≤ Set.ncard {j : ℕ | besselPoint ω j ∈ Ioc δ (t i)}}))

private def lowerRectangle {l : ℕ} (t : Fin l → ℝ) : Set (Fin l → ℝ) :=
  univ.pi fun i => Iic (t i)

private def halfOpenRectangle {l : ℕ} (s t : Fin l → ℝ) : Set (Fin l → ℝ) :=
  univ.pi fun i => Ioc (s i) (t i)

private theorem measurableSet_lowerRectangle {l : ℕ} (t : Fin l → ℝ) :
    MeasurableSet (lowerRectangle t) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Iic

private theorem measurableSet_halfOpenRectangle {l : ℕ} (s t : Fin l → ℝ) :
    MeasurableSet (halfOpenRectangle s t) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private theorem mem_lowerRectangle {l : ℕ} {x t : Fin l → ℝ} :
    x ∈ lowerRectangle t ↔ ∀ i, x i ≤ t i := by
  simp only [lowerRectangle, mem_univ_pi, mem_Iic]

private theorem isPiSystem_lowerRectangle (l : ℕ) :
    IsPiSystem (Set.range (@lowerRectangle l)) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  refine ⟨fun i => min (s i) (t i), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_lowerRectangle, le_min_iff, forall_and]

private theorem isPiSystem_halfOpenRectangle (l : ℕ) :
    IsPiSystem {R : Set (Fin l → ℝ) | ∃ s t, halfOpenRectangle s t = R} := by
  rintro _ ⟨s, t, rfl⟩ _ ⟨u, v, rfl⟩ _
  refine ⟨fun i => max (s i) (u i), fun i => min (t i) (v i), ?_⟩
  rw [halfOpenRectangle, halfOpenRectangle, halfOpenRectangle, ← pi_inter_distrib]
  congr 1
  funext i
  exact Ioc_inter_Ioc.symm

private theorem tendsto_halfOpenRectangle_of_tendsto_lowerRectangle
    {l : ℕ} {μ : ℕ → ProbabilityMeasure (Fin l → ℝ)} {ν : ProbabilityMeasure (Fin l → ℝ)}
    (h : ∀ t, Tendsto (fun N => (μ N).toMeasure.real (lowerRectangle t)) atTop
      (𝓝 (ν.toMeasure.real (lowerRectangle t)))) (s t : Fin l → ℝ) :
    Tendsto (fun N => (μ N).toMeasure.real (halfOpenRectangle s t)) atTop
      (𝓝 (ν.toMeasure.real (halfOpenRectangle s t))) := by
  classical
  let b (i : Fin l) := lowerRectangle (Function.update t i (min (s i) (t i)))
  let B := Finset.univ.image b
  have hB : ∀ R ∈ B, R ∈ Set.range (@lowerRectangle l) := by
    intro R hR
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
    exact ⟨_, rfl⟩
  have hb (x : Fin l → ℝ) (i : Fin l) :
      x ∈ b i ↔ x ∈ lowerRectangle t ∧ x i ≤ s i := by
    dsimp [b]
    simp only [mem_lowerRectangle]
    constructor
    · intro hx
      have hi := hx i
      rw [Function.update_self, le_min_iff] at hi
      refine ⟨fun j => ?_, hi.1⟩
      by_cases hj : j = i
      · simpa only [hj] using hi.2
      · simpa only [Function.update_of_ne hj] using hx j
    · rintro ⟨hx, hi⟩ j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using le_min hi (hx i)
      · simpa only [Function.update_of_ne hj] using hx j
  have hmemU (x : Fin l → ℝ) : x ∈ (⋃ R ∈ B, R) ↔ ∃ i, x ∈ b i := by
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨b i, ⟨i, rfl⟩, hi⟩
  have hBU : (⋃ R ∈ B, R) ⊆ lowerRectangle t := fun x hx => by
    obtain ⟨i, hi⟩ := (hmemU x).mp hx
    exact (hb x i).mp hi |>.1
  have hRm : MeasurableSet (⋃ R ∈ B, R) :=
    Finset.measurableSet_biUnion B fun R hR => by
      obtain ⟨u, rfl⟩ := hB R hR
      exact measurableSet_lowerRectangle u
  have hEq : halfOpenRectangle s t = lowerRectangle t \ ⋃ R ∈ B, R := by
    ext x
    simp only [halfOpenRectangle, mem_univ_pi, mem_Ioc, forall_and, Set.mem_sdiff, hmemU]
    constructor
    · rintro ⟨hs, ht⟩
      refine ⟨mem_lowerRectangle.mpr ht, ?_⟩
      rintro ⟨i, hi⟩
      exact (not_le_of_gt (hs i)) (hb x i |>.mp hi |>.2)
    · rintro ⟨ht, hn⟩
      exact ⟨fun i => lt_of_not_ge fun hi => hn ⟨i, (hb x i).mpr ⟨ht, hi⟩⟩,
        mem_lowerRectangle.mp ht⟩
  have hU := (isPiSystem_lowerRectangle l).tendsto_measureReal_biUnion
    (μ := fun N => (μ N).toMeasure) (ν := ν.toMeasure) hB
      (fun R hR => by obtain ⟨u, rfl⟩ := hR; exact measurableSet_lowerRectangle u)
      (fun R hR => by obtain ⟨u, rfl⟩ := hR; exact h u)
  have hMeasure (m : Measure (Fin l → ℝ)) [IsFiniteMeasure m] :
      m.real (halfOpenRectangle s t) = m.real (lowerRectangle t) - m.real (⋃ R ∈ B, R) := by
    rw [hEq, measureReal_sdiff hBU hRm]
  simp_rw [hMeasure]
  exact (h t).sub hU

/-- Convergence of closed lower-rectangle probabilities implies weak convergence
in finite-dimensional real space. -/
theorem tendsto_probabilityMeasure_of_lowerRectangles
    {l : ℕ} {μ : ℕ → ProbabilityMeasure (Fin l → ℝ)} {ν : ProbabilityMeasure (Fin l → ℝ)}
    (h : ∀ t : Fin l → ℝ,
      Tendsto (fun N => (μ N).toMeasure.real (univ.pi (fun i => Iic (t i)))) atTop
        (𝓝 (ν.toMeasure.real (univ.pi fun i => Iic (t i))))) :
    Tendsto μ atTop (𝓝 ν) := by
  refine (isPiSystem_halfOpenRectangle l).tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨s, t, rfl⟩
    exact measurableSet_halfOpenRectangle s t
  · intro U hU x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hε' : 0 < ε / 2 := by positivity
    let s (i : Fin l) := x i - ε / 2
    let t (i : Fin l) := x i + ε / 2
    refine ⟨halfOpenRectangle s t, ⟨s, t, rfl⟩, ?_, ?_⟩
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds x hε') ?_
      rw [ball_pi _ hε']
      intro y hy
      simp only [halfOpenRectangle, mem_univ_pi, mem_Ioc]
      intro i
      have hi := hy i (mem_univ i)
      change y i ∈ Metric.ball (x i) (ε / 2) at hi
      rw [Real.ball_eq_Ioo] at hi
      exact ⟨hi.1, hi.2.le⟩
    · apply Subset.trans _ hball
      rw [ball_pi _ hε]
      intro y hy
      simp only [halfOpenRectangle, mem_univ_pi, mem_Ioc] at hy
      intro i _
      change y i ∈ Metric.ball (x i) ε
      rw [Real.ball_eq_Ioo]
      have hi := hy i
      dsimp [s, t] at hi
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · rintro _ ⟨s, t, rfl⟩
    have hc := tendsto_halfOpenRectangle_of_tendsto_lowerRectangle h s t
    simpa using hc

private def scaledRow {N : ℕ} (x : Fin N → ℝ) (j : Fin N) : ℝ := (N : ℝ) ^ 2 * x j

private theorem measurable_scaledRow (N : ℕ) : Measurable (@scaledRow N) :=
  Measurable.of_eval fun j => (measurable_pi_apply j).const_mul _

private def jacobiTruncatedEvent {N l : ℕ} (δ : ℝ) (t : Fin l → ℝ) : Set (Fin N → ℝ) :=
  {x | ∀ i, i.val + 1 ≤ jacobiWindowCount (Ioc δ (t i)) (scaledRow x)}

private def besselTruncatedEvent {l : ℕ} (δ : ℝ) (t : Fin l → ℝ) : Set InverseWishart.Omega :=
  {ω | ∀ i, i.val + 1 ≤ Set.ncard {j | besselPoint ω j ∈ Ioc δ (t i)}}

private theorem measurableSet_jacobiTruncatedEvent {N l : ℕ} (δ : ℝ) (t : Fin l → ℝ) :
    MeasurableSet (@jacobiTruncatedEvent N l δ t) := by
  have he : @jacobiTruncatedEvent N l δ t =
      ⋂ i : Fin l, {x | i.val + 1 ≤ jacobiWindowCount (Ioc δ (t i)) (scaledRow x)} := by
    ext x
    simp [jacobiTruncatedEvent]
  rw [he]
  refine MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_
  simp_rw [jacobiWindowCount_eq_ncard]
  exact measurable_ncard_preimages (fun j => (measurable_pi_apply j).comp (measurable_scaledRow N))
    measurableSet_Ioc

private theorem measurableSet_besselTruncatedEvent {l : ℕ} (δ : ℝ) (t : Fin l → ℝ) :
    MeasurableSet (besselTruncatedEvent δ t) := by
  have he : besselTruncatedEvent δ t =
      ⋂ i : Fin l, {ω | i.val + 1 ≤ Set.ncard {j | besselPoint ω j ∈ Ioc δ (t i)}} := by
    ext ω
    simp [besselTruncatedEvent]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (measurable_ncard_preimages (fun j => (measurable_pi_apply j).comp measurable_besselPoint)
      measurableSet_Ioc)

private theorem abs_measureReal_sub_le_of_agree_off {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A B E : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : ∀ᵐ x ∂μ, x ∉ E → (x ∈ A ↔ x ∈ B)) :
    |μ.real A - μ.real B| ≤ μ.real E := by
  have hsub : A ∆ B ≤ᵐ[μ] E := by
    filter_upwards [h] with x hx hAB
    by_contra hn
    simp [Set.mem_symmDiff, hx hn] at hAB
  exact (abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hB.nullMeasurableSet).trans
    (ENNReal.toReal_mono (measure_ne_top μ E) (measure_mono_ae hsub))

private theorem jacobi_count_agrees_off_near_zero {N l : ℕ} (hl : l ≤ N) {x : Fin N → ℝ}
    (hx : Monotone x) {δ : ℝ} (ht : ∀ j, δ < scaledRow x j) (t : Fin l → ℝ) :
    finitePrefix l (scaledRow x) ∈ lowerRectangle t ↔ x ∈ jacobiTruncatedEvent δ t := by
  unfold jacobiTruncatedEvent
  rw [mem_lowerRectangle]
  simp only [mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  have hmono : Monotone (scaledRow x) := fun _ _ hj =>
    mul_le_mul_of_nonneg_left (hx hj) (sq_nonneg _)
  let j : Fin N := ⟨i.val, i.isLt.trans_le hl⟩
  have hcount : jacobiWindowCount (Ioc δ (t i)) (scaledRow x) =
      (Finset.univ.filter fun j => scaledRow x j ≤ t i).card := by
    unfold jacobiWindowCount
    exact congrArg Finset.card (by ext j; simp [ht j])
  change finitePrefix l (scaledRow x) i ≤ t i ↔ i.val + 1 ≤ _
  rw [show finitePrefix l (scaledRow x) i = scaledRow x j by
      simp [finitePrefix, i.isLt.trans_le hl, j], hcount]
  exact (monotone_fin_le_iff_sublevel_count hmono j (t i)).trans Nat.succ_le_iff.symm

private theorem bessel_count_agrees_off_near_zero {l : ℕ} {ω : InverseWishart.Omega}
    (hmono : Monotone (besselPoint ω)) (hlimit : Tendsto (besselPoint ω) atTop atTop)
    {δ : ℝ} (ht : ∀ j, δ < besselPoint ω j) (t : Fin l → ℝ) :
    infinitePrefix l (besselPoint ω) ∈ lowerRectangle t ↔ ω ∈ besselTruncatedEvent δ t := by
  unfold besselTruncatedEvent
  rw [mem_lowerRectangle]
  simp only [mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  have hset : {j | besselPoint ω j ∈ Ioc δ (t i)} = {j | besselPoint ω j ≤ t i} := by
    ext j
    simp [ht j]
  have hfin := finite_sublevel_of_tendsto_atTop hlimit (t i)
  rw [hset, Set.ncard_eq_toFinset_card _ hfin]
  exact (monotone_nat_le_iff_sublevel_count hmono i.val (t i) hfin).trans Nat.succ_le_iff.symm

private theorem abs_jacobi_prefix_measure_sub_truncated_le {N l : ℕ} (hN : 0 < N) (hl : l ≤ N)
    {a b δ : ℝ} (ha : 0 < a) (hb : -1 < b) (hδ : 0 < δ) (t : Fin l → ℝ) :
    |(jacobiLaw N a b).real ((finitePrefix l ∘ scaledRow) ⁻¹' lowerRectangle t) -
      (jacobiLaw N a b).real (jacobiTruncatedEvent δ t)| ≤ ((1 + |a + b|) / a) * δ := by
  have : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b (by linarith) hb
  have hA := (measurableSet_lowerRectangle t).preimage
    ((measurable_finitePrefix N l).comp (measurable_scaledRow N))
  have hB := measurableSet_jacobiTruncatedEvent (N := N) δ t
  have h := abs_measureReal_sub_le_of_agree_off (μ := jacobiLaw N a b)
    (E := {x | ∃ j, scaledRow x j ≤ δ}) hA hB ?_
  · apply h.trans
    have hme := jacobi_scaledParticle_near_zero_le hN ha hb hδ
    have hbnd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (show
      jacobiLaw N a b {x | ∃ j, scaledRow x j ≤ δ} ≤
        ENNReal.ofReal ((1 + |a + b|) / a) * ENNReal.ofReal δ from hme)
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + |a + b|) / a)] using hbnd
  · filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx hxδ
    exact jacobi_count_agrees_off_near_zero hl hx.1.monotone
      (fun j => lt_of_not_ge fun hj => hxδ ⟨j, hj⟩) t

private theorem abs_bessel_prefix_measure_sub_truncated_le {l : ℕ} {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) (t : Fin l → ℝ) :
    |ν.toMeasure.real ((infinitePrefix l ∘ besselPoint) ⁻¹' lowerRectangle t) -
      ν.toMeasure.real (besselTruncatedEvent δ t)| ≤ (1 / a) * δ := by
  have hA := (measurableSet_lowerRectangle t).preimage
    ((measurable_infinitePrefix l).comp measurable_besselPoint)
  have hB := measurableSet_besselTruncatedEvent δ t
  have h := abs_measureReal_sub_le_of_agree_off (μ := ν.toMeasure)
    (E := {ω | ∃ j, besselPoint ω j ≤ δ}) hA hB ?_
  · apply h.trans
    have hbnd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (besselParticle_near_zero_le ha hδ hν)
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / a)] using hbnd
  · filter_upwards [ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw (by linarith) hν),
      ae_tendsto_besselPoint_atTop (by linarith) hν] with ω hmono ht hω
    exact bessel_count_agrees_off_near_zero hmono.1.monotone ht
      (fun j => lt_of_not_ge fun hj => hω ⟨j, hj⟩) t

private theorem measureReal_eq_zero_of_ae_notMem {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} (h : ∀ᵐ x ∂μ, x ∉ s) : μ.real s = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ s)).mpr
    (by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp h)

private theorem tendsto_ordered_prefix_rectangle (hcounts : JacobiTruncatedCountConvergence)
    {a b : ℝ} (ha : 0 < a) (hb : -1 < b) {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) {l : ℕ} (t : Fin l → ℝ) :
    Tendsto (fun N : ℕ =>
      (jacobiLaw N a b).real ((finitePrefix l ∘ scaledRow) ⁻¹' lowerRectangle t)) atTop
      (𝓝 (ν.toMeasure.real ((infinitePrefix l ∘ besselPoint) ⁻¹' lowerRectangle t))) := by
  let p (N : ℕ) := (jacobiLaw N a b).real ((finitePrefix l ∘ scaledRow) ⁻¹' lowerRectangle t)
  let q := ν.toMeasure.real ((infinitePrefix l ∘ besselPoint) ⁻¹' lowerRectangle t)
  have hνpos := ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw (by linarith) hν)
  by_cases ht : ∀ i, 0 < t i
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let CJ := (1 + |a + b|) / a
    let CB := 1 / a
    have hC : 0 ≤ CJ + CB := by dsimp [CJ, CB]; positivity
    let η := ε / (2 * (CJ + CB + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < η ∧ ∀ i, δ < t i := by
      have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
      refine hpos.and (Eventually.and ?_ ?_)
      · exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)
      · exact eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (ht i))
    obtain ⟨δ, hδ, hδη, hδt⟩ := hev.exists
    have hsmall : (CJ + CB) * δ < ε / 2 := by
      calc
        _ ≤ (CJ + CB + 1) * δ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
        _ < (CJ + CB + 1) * η := mul_lt_mul_of_pos_left hδη (by positivity)
        _ = ε / 2 := by
          unfold η
          field_simp
    let pδ (N : ℕ) := (jacobiLaw N a b).real (jacobiTruncatedEvent δ t)
    let qδ := ν.toMeasure.real (besselTruncatedEvent δ t)
    have hpδ : Tendsto pδ atTop (𝓝 qδ) :=
      hcounts a b ν ha hb hν l δ t (fun i => i.val + 1) hδ hδt
    have hqbd : dist qδ q ≤ CB * δ := by
      rw [dist_comm, Real.dist_eq]
      exact abs_bessel_prefix_measure_sub_truncated_le ha hδ hν t
    filter_upwards [Metric.tendsto_nhds.mp hpδ (ε / 2) (by positivity),
      eventually_ge_atTop l, eventually_gt_atTop (0 : ℕ)] with N hN hl hNpos
    have hpbd : dist (p N) (pδ N) ≤ CJ * δ := by
      rw [Real.dist_eq]
      exact abs_jacobi_prefix_measure_sub_truncated_le hNpos hl ha hb hδ t
    change dist (p N) q < ε
    refine (dist_triangle4 (p N) (pδ N) qδ q).trans_lt ?_
    linarith only [hpbd, hqbd, hN, hsmall, add_mul CJ CB δ]
  · push Not at ht
    obtain ⟨i, hi⟩ := ht
    have hq : q = 0 := by
      apply measureReal_eq_zero_of_ae_notMem
      filter_upwards [hνpos] with ω hω hmem
      exact (not_le_of_gt (hi.trans_lt (hω.2 i.val)))
        ((mem_lowerRectangle.mp hmem) i)
    have hp : p =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_ge_atTop l, eventually_gt_atTop (0 : ℕ)] with N hNl hN
      have : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b (by linarith) hb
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

/-- Compact-window count convergence gives the ordered hard-edge limit in Proposition 2.5. -/
theorem jacobiOrderedHardEdge_of_truncatedCountConvergence
    (hcounts : JacobiTruncatedCountConvergence) : JacobiOrderedHardEdge := by
  intro a b ν ha hb hν l f
  let μ (N : ℕ) : ProbabilityMeasure (Fin N → ℝ) :=
    ⟨jacobiLaw N a b, jacobi_isProbability N a b (by linarith) hb⟩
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
    exact tendsto_ordered_prefix_rectangle hcounts ha hb hν t
  have hs := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak f
  simp only [ProbabilityMeasure.toMeasure_map] at hs
  simp_rw [integral_map (hfN _).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hfν.aemeasurable f.continuous.measurable.aestronglyMeasurable] at hs
  exact hs

end SymplecticOrthogonal
