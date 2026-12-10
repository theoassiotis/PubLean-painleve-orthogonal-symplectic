module

public import SymplecticOrthogonal.BesselSummability
import all SymplecticOrthogonal.JacobiCountBounds
import SymplecticOrthogonal.JacobiCountPartition
import all SymplecticOrthogonal.JacobiOrderedLimit
import all SymplecticOrthogonal.BesselQuarterMeasure
import SymplecticOrthogonal.JacobiWindowMoments
import SymplecticOrthogonal.JointCountMoments
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Indicator
import Batteries.Tactic.OpenPrivate

/-! Determinantal correlations determine the ordered quarter-scale Bessel law.
Compact-window counts have exponential factorial bounds from the Laguerre hard
edge, so their joint moments determine every finite prefix. -/

open Filter MeasureTheory Set InverseWishart
open scoped ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open InverseWishart.Draft

open private correlation_bound_on_window from SymplecticOrthogonal.JacobiCountBounds
open private measurable_quarterBesselKernel from SymplecticOrthogonal.BesselQuarterMeasure

private def dilateQuarter (x : Positive) : Positive :=
  ⟨4 * x.val, mul_pos (by norm_num) x.property⟩

private def finiteQuarterKernel (a : ℝ) (N : ℕ) (x y : Positive) : ℝ :=
  4 * hardEdgeLaguerreKernel a N (dilateQuarter x) (dilateQuarter y)

private theorem finiteQuarterKernel_posSemidef (a : ℝ) (ha : -1 < a) {N : ℕ}
    (hN : 0 < N) {r : ℕ} (x : Fin r → Positive) :
    (Matrix.of fun i j : Fin r => finiteQuarterKernel a N (x i) (x j)).PosSemidef := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let z (i : Fin r) : Positive :=
    ⟨(dilateQuarter (x i)).val / (4 * (N : ℝ)),
      div_pos (dilateQuarter (x i)).property (mul_pos (by norm_num) hN')⟩
  let u : ℝ := Real.sqrt (4 * (1 / (4 * (N : ℝ))))
  let F : Matrix (Fin r) (Fin N) ℝ := Matrix.of fun i j => u * laguerreWavefunction a j (z i)
  suffices h : (Matrix.of fun i j : Fin r => finiteQuarterKernel a N (x i) (x j)) =
      F * F.conjTranspose by
    rw [h]
    exact Matrix.posSemidef_self_mul_conjTranspose F
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, F,
    finiteQuarterKernel, hardEdgeLaguerreKernel, dite_eq_left hN]
  change 4 * (1 / (4 * (N : ℝ)) * laguerreKernel a N (z i) (z j)) = _
  rw [laguerreKernel_eq_projection a ha, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hsq : u * u = 4 * (1 / (4 * (N : ℝ))) :=
    Real.mul_self_sqrt (by positivity)
  rw [← hsq]
  ring

private theorem continuous_finiteQuarterKernel (a : ℝ) (ha : -1 < a) {N : ℕ}
    (hN : 0 < N) :
    Continuous (fun p : Positive × Positive => finiteQuarterKernel a N p.1 p.2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let z (x : Positive) : Positive :=
    ⟨(dilateQuarter x).val / (4 * (N : ℝ)),
      div_pos (dilateQuarter x).property (mul_pos (by norm_num) hN')⟩
  have hz : Continuous z :=
    (continuous_subtype_val.const_mul 4 |>.div_const _).subtype_mk _
  have he : (fun p : Positive × Positive => finiteQuarterKernel a N p.1 p.2) =
      fun p => 4 * (1 / (4 * (N : ℝ)) * laguerreKernel a N (z p.1) (z p.2)) :=
    funext fun _ => by simp only [finiteQuarterKernel, hardEdgeLaguerreKernel, dite_eq_left hN, z]
  rw [he]
  exact (((continuous_laguerreKernel a ha N).comp
    ((hz.comp continuous_fst).prodMk (hz.comp continuous_snd))).const_mul _).const_mul _

private theorem tendsto_finiteQuarterKernel (a : ℝ) (ha : -1 < a) (x y : Positive) :
    Tendsto (fun N => finiteQuarterKernel a N x y) atTop (𝓝 (quarterBesselKernel a x y)) :=
  ((laguerreHardEdgeLimit a ha {(dilateQuarter x, dilateQuarter y)} isCompact_singleton).tendsto_at
    (mem_singleton _)).const_mul 4

private theorem quarterKernelDet_bound (a : ℝ) (ha : -1 < a)
    {W : Set Positive} (hW : IsCompact W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℕ) (x : Fin r → Positive), (∀ i, x i ∈ W) →
      kernelDet (quarterBesselKernel a) x ∈ Icc 0 (B ^ r) := by
  let T (p : Positive × Positive) := (dilateQuarter p.1, dilateQuarter p.2)
  have hT : Continuous T := by
    have h : Continuous dilateQuarter := (continuous_subtype_val.const_mul 4).subtype_mk _
    exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)
  have hU := Metric.tendstoUniformlyOn_iff.mp
    (laguerreHardEdgeLimit a ha (T '' (W ×ˢ W)) ((hW.prod hW).image hT)) 1 zero_lt_one
  obtain ⟨N₀, h₀, hN₀⟩ := (hU.and (eventually_gt_atTop (0 : ℕ))).exists
  obtain ⟨B₀, hB₀⟩ := ((hW.prod hW).image (continuous_finiteQuarterKernel a ha hN₀)).isBounded.exists_norm_le
  let B := max B₀ 0 + 8
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdiag : ∀ᶠ N in atTop, ∀ x ∈ W, finiteQuarterKernel a N x x ≤ B := by
    filter_upwards [hU] with N hN x hx
    have hp : T (x, x) ∈ T '' (W ×ˢ W) := mem_image_of_mem T ⟨hx, hx⟩
    have h1 := abs_lt.mp (show |besselKernel a (dilateQuarter x) (dilateQuarter x) -
          hardEdgeLaguerreKernel a N (dilateQuarter x) (dilateQuarter x)| < 1 from
      Real.dist_eq _ _ ▸ hN (T (x, x)) hp)
    have h2 := abs_lt.mp (show |besselKernel a (dilateQuarter x) (dilateQuarter x) -
          hardEdgeLaguerreKernel a N₀ (dilateQuarter x) (dilateQuarter x)| < 1 from
      Real.dist_eq _ _ ▸ h₀ (T (x, x)) hp)
    have h3 : finiteQuarterKernel a N₀ x x ≤ max B₀ 0 :=
      (le_abs_self (finiteQuarterKernel a N₀ x x)).trans
        ((hB₀ _ ⟨(x, x), ⟨hx, hx⟩, rfl⟩).trans (le_max_left _ _))
    dsimp [B, finiteQuarterKernel] at h3 ⊢
    linarith [h1.1, h2.2]
  refine ⟨B, hB, fun r x hx => ?_⟩
  have ht : Tendsto (fun N => kernelDet (finiteQuarterKernel a N) x) atTop
      (𝓝 (kernelDet (quarterBesselKernel a) x)) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_finiteQuarterKernel a ha _ _)
  have hbound : ∀ᶠ N in atTop, kernelDet (finiteQuarterKernel a N) x ∈ Icc 0 (B ^ r) := by
    filter_upwards [hdiag, eventually_gt_atTop (0 : ℕ)] with N hN hpos
    have hK := finiteQuarterKernel_posSemidef a ha hpos x
    exact ⟨hK.det_nonneg, det_le_pow_of_posSemidef hK fun i => hN _ (hx i)⟩
  exact isClosed_Icc.mem_of_tendsto ht hbound

/-! ## Joint counts -/

private theorem besselFactorialTest_borel_all {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {W : Set Positive} (hW : IsCompact W)
    (r : ℕ) (φ : (Fin r → Positive) → ℝ) (hφ : Measurable φ) (hA : ∀ x, ‖φ x‖ ≤ 1)
    (hs : Function.support φ ⊆ univ.pi (fun _ => W)) :
    Integrable (quarterBesselFactorialTest φ) ν.toMeasure ∧
    (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure) =
      ∫ x, correlationTest (quarterBesselKernel a) φ x
        ∂(Measure.pi fun _ : Fin r => positiveLebesgue) := by
  cases r with
  | zero =>
    let z : Fin 0 → Positive := Fin.elim0
    have hobs (ω : Omega) : quarterBesselFactorialTest φ ω = φ z := by
      simp only [quarterBesselFactorialTest, factorialTest, tsum_fintype, Finset.univ_unique,
        Finset.sum_singleton, Function.comp_apply, Fin.forall_fin_zero, dite_true]
      exact congrArg φ (Subsingleton.elim _ _)
    have htest (x : Fin 0 → Positive) : correlationTest (quarterBesselKernel a) φ x = φ z := by
      simp [correlationTest, Subsingleton.elim x z]
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => positiveLebesgue) := by
      constructor
      simp
    rw [funext hobs, funext htest]
    exact ⟨integrable_const _, by simp⟩
  | succ r =>
    obtain ⟨hi, _, he⟩ := quarterBesselFactorial_correlation_integral_borel ha hν r hφ
      (show (0 : ℝ) ≤ 1 from zero_le_one) hA (isCompact_univ_pi fun _ => hW) hs
    exact ⟨hi, he⟩

private theorem besselWindowCounts_eq (a : ℝ) (ha : -1 < a)
    {ν μ : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (hμ : IsBesselLaw a μ)
    {m : ℕ} (s : Fin m → Set ℝ) (hsm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) {δ R : ℝ} (hδ : 0 < δ)
    (hsR : ∀ i, s i ⊆ Ioc δ R) (A : Set (Fin m → ℕ)) :
    ν.toMeasure.real {ω | (fun i => ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard) ∈ A} =
      μ.toMeasure.real {ω | (fun i => ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard) ∈ A} := by
  let Y (ω : Omega) (i : Fin m) := ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard
  have hY : Measurable Y := Measurable.of_eval fun i =>
    measurable_ncard_preimages (fun j => (measurable_pi_apply j).comp measurable_besselPoint) (hsm i)
  let W : Set Positive := Subtype.val ⁻¹' Icc δ R
  have hW : IsCompact W :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc (by
      intro x hx
      exact ⟨⟨x, hδ.trans_le hx.1⟩, rfl⟩)
  have hWs (i : Fin m) : Subtype.val ⁻¹' s i ⊆ W := fun _ h => Ioc_subset_Icc_self (hsR i h)
  obtain ⟨B, hB, hbound⟩ := quarterKernelDet_bound a ha hW
  let C := B * (positiveLebesgue W).toReal
  have hC : 0 ≤ C := mul_nonneg hB ENNReal.toReal_nonneg
  let L (k : Fin m → ℕ) := ∫ x, correlationTest (quarterBesselKernel a) (windowFactorialTest s k) x
    ∂(Measure.pi fun _ => positiveLebesgue)
  have hM (η : ProbabilityMeasure Omega) (hη : IsBesselLaw a η) (k : Fin m → ℕ) :
      Integrable (mixedCountMoment k) (η.map Y).toMeasure ∧
      (∫ n, mixedCountMoment k n ∂(η.map Y).toMeasure) ≤ C ^ (∑ i, k i) ∧
      (∫ n, mixedCountMoment k n ∂(η.map Y).toMeasure) = L k := by
    have hYeq : quarterBesselFactorialTest (windowFactorialTest s k) =ᵐ[η.toMeasure]
        mixedCountMoment k ∘ Y := by
      filter_upwards [ae_alphaPlus_pos_of_isBesselLaw ha hη, ae_tendsto_besselPoint_atTop ha hη]
        with ω hp ht
      exact quarterBesselFactorialTest_windowFactorialTest hd k ω hp fun i =>
        (finite_sublevel_of_tendsto_atTop ht R).subset fun _ hj => (hsR i hj).2
    have hMY : AEStronglyMeasurable (mixedCountMoment k) (η.map Y).toMeasure :=
      (measurable_of_countable _).aestronglyMeasurable
    have hmap : (∫ n, mixedCountMoment k n ∂(η.map Y).toMeasure) =
        ∫ ω, (mixedCountMoment k ∘ Y) ω ∂η.toMeasure :=
      integral_map hY.aemeasurable hMY
    let φ := windowFactorialTest s k
    have hφ := measurable_windowFactorialTest hsm k
    have hφb := norm_windowFactorialTest_le_one s k
    have hφs := windowFactorialTest_support s k hWs
    have hL : |L k| ≤ C ^ (∑ i, k i) :=
      (correlation_bound_on_window hW (measurable_quarterBesselKernel a ha)
        hφ hφb hφs (hbound _)).2
    have hI : Integrable (quarterBesselFactorialTest φ) η.toMeasure ∧
        (∫ ω, quarterBesselFactorialTest φ ω ∂η.toMeasure) = L k :=
      besselFactorialTest_borel_all ha hη hW _ φ hφ hφb hφs
    have hEq : (∫ n, mixedCountMoment k n ∂(η.map Y).toMeasure) = L k := by
      rw [hmap, ← integral_congr_ae hYeq]
      exact hI.2
    exact ⟨(integrable_map_measure hMY hY.aemeasurable).2 (hI.1.congr hYeq),
      hEq ▸ (le_abs_self _).trans hL, hEq⟩
  have hmods (η : ProbabilityMeasure Omega) (hη : IsBesselLaw a η) (k : Fin m → ℕ) :
      Integrable (mixedCountMoment k) (η.map Y).toMeasure ∧
      (∫ n, mixedCountMoment k n ∂(η.map Y).toMeasure) ≤ C ^ (∑ i, k i) :=
    ⟨(hM η hη k).1, (hM η hη k).2.1⟩
  have ht := tendsto_jointCount_measure_of_moments (fun _ => ν.map Y) (μ.map Y) C hC
    (Eventually.of_forall fun _ k => hmods ν hν k) (hmods μ hμ)
    (fun k => by rw [(hM μ hμ k).2.2]; simpa only [(hM ν hν k).2.2] using tendsto_const_nhds) A
  have he := tendsto_nhds_unique tendsto_const_nhds ht
  have hA : MeasurableSet A := A.to_countable.measurableSet
  simp only [measureReal_def, ν.map_apply' hY.aemeasurable hA, μ.map_apply' hY.aemeasurable hA] at he
  exact he

open private besselTruncatedEvent measurableSet_besselTruncatedEvent
  lowerRectangle measurableSet_lowerRectangle bessel_count_agrees_off_near_zero
  from SymplecticOrthogonal.JacobiOrderedLimit

private theorem besselTruncatedEvent_eq (a : ℝ) (ha : -1 < a)
    {ν μ : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (hμ : IsBesselLaw a μ)
    {l : ℕ} {δ : ℝ} (hδ : 0 < δ) (t : Fin l → ℝ) :
    ν.toMeasure.real (besselTruncatedEvent δ t) =
      μ.toMeasure.real (besselTruncatedEvent δ t) := by
  classical
  obtain ⟨R, m, s, I, _, hsm, hd, hss, hcover⟩ := exists_ioc_membership_partition δ t
  let S : Set (Fin m → ℕ) := {c | ∀ j, j.val + 1 ≤ ∑ i ∈ I j, c i}
  have hEq (η : ProbabilityMeasure Omega) (hη : IsBesselLaw a η) :
      η.toMeasure.real (besselTruncatedEvent δ t) =
        η.toMeasure.real {ω | (fun i => ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard) ∈ S} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae_tendsto_besselPoint_atTop ha hη] with ω hω
    have hfin (i : Fin m) : (besselPoint ω ⁻¹' s i).Finite :=
      (finite_sublevel_of_tendsto_atTop hω R).subset fun _ hx => (hss i hx).2
    apply propext
    change (∀ j, j.val + 1 ≤ (besselPoint ω ⁻¹' Ioc δ (t j)).ncard) ↔
      ∀ j, j.val + 1 ≤ ∑ i ∈ I j, (besselPoint ω ⁻¹' s i).ncard
    refine forall_congr' fun j => ?_
    rw [← hcover j, ncard_preimage_biUnion (I j) s hd _ hfin]
  rw [hEq ν hν, hEq μ hμ]
  exact besselWindowCounts_eq a ha hν hμ s hsm hd hδ hss S

private theorem tendsto_besselTruncatedEvent (a : ℝ) (ha : -1 < a)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {l : ℕ} (t : Fin l → ℝ) :
    Tendsto (fun n : ℕ => ν.toMeasure.real (besselTruncatedEvent ((1 + (n : ℝ))⁻¹) t)) atTop
      (𝓝 (ν.toMeasure.real ((infinitePrefix l ∘ besselPoint) ⁻¹' lowerRectangle t))) := by
  let δ (n : ℕ) := (1 + (n : ℝ))⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hA := (measurableSet_lowerRectangle t).preimage
    ((measurable_infinitePrefix l).comp measurable_besselPoint)
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := ν.toMeasure)
    (As := fun n => besselTruncatedEvent (δ n) t) atTop hA
    (fun n => measurableSet_besselTruncatedEvent (δ n) t) ?_
  · exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h
  · filter_upwards [ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw ha hν),
      ae_tendsto_besselPoint_atTop ha hν] with ω hω ht
    filter_upwards [hδ.eventually_lt_const (hω.2 0)] with n hn
    exact (bessel_count_agrees_off_near_zero hω.1.monotone ht
      (fun j => hn.trans_le (hω.1.monotone (Nat.zero_le j))) t).symm

private theorem besselPrefixLaw_eq (a : ℝ) (ha : -1 < a)
    {ν μ : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (hμ : IsBesselLaw a μ) (l : ℕ) :
    ν.map (infinitePrefix l ∘ besselPoint) = μ.map (infinitePrefix l ∘ besselPoint) := by
  apply tendsto_nhds_unique (f := fun _ : ℕ => ν.map (infinitePrefix l ∘ besselPoint))
    (l := atTop) tendsto_const_nhds
  apply tendsto_probabilityMeasure_of_lowerRectangles
  intro t
  have hνlim := tendsto_besselTruncatedEvent a ha hν t
  have hμlim := tendsto_besselTruncatedEvent a ha hμ t
  have hμlim' := hμlim.congr fun n => (besselTruncatedEvent_eq a ha hν hμ (by positivity) t).symm
  have h := tendsto_nhds_unique hνlim hμlim'
  have hm := (measurable_infinitePrefix l).comp measurable_besselPoint
  change Tendsto (fun _ : ℕ => (ν.map (infinitePrefix l ∘ besselPoint)).toMeasure.real
    (lowerRectangle t)) atTop (𝓝 ((μ.map (infinitePrefix l ∘ besselPoint)).toMeasure.real
      (lowerRectangle t)))
  simpa only [measureReal_def, ν.map_apply' hm.aemeasurable (measurableSet_lowerRectangle t),
    μ.map_apply' hm.aemeasurable (measurableSet_lowerRectangle t)] using
      (h ▸ tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ν.toMeasure.real ((infinitePrefix l ∘ besselPoint) ⁻¹' lowerRectangle t))
          atTop (𝓝 (μ.toMeasure.real ((infinitePrefix l ∘ besselPoint) ⁻¹' lowerRectangle t))))

/-- The quarter-scale ordered sequence has the same law for all Bessel representatives. -/
theorem besselPoint_map_eq_of_isBesselLaw {a : ℝ} (ha : -1 < a)
    {ν μ : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (hμ : IsBesselLaw a μ) :
    ν.map besselPoint = μ.map besselPoint := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun S hs => ?_) (by simp)
  obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders S).mp hs
  let l := s.sup id + 1
  let π (x : Fin l → ℝ) (i : s) : ℝ :=
    x ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply _
  have hp := (measurable_infinitePrefix l).comp measurable_besselPoint
  have hE (η : ProbabilityMeasure Omega) :
      (η.map besselPoint).toMeasure (cylinder s T) =
        (η.map (infinitePrefix l ∘ besselPoint)).toMeasure (π ⁻¹' T) := by
    rw [η.map_apply' measurable_besselPoint.aemeasurable hT.cylinder,
      η.map_apply' hp.aemeasurable (hT.preimage hπ)]
    rfl
  rw [hE ν, hE μ, besselPrefixLaw_eq a ha hν hμ l]

/-- Almost-sure order, positivity, summability, and uniqueness of the observed
Bessel sequence, in the exact normalization of Definition 1.2. -/
theorem bessel_orderedLaw : BesselOrderedLaw := by
  intro a ν ha hν
  refine ⟨?_, fun ν' hν' => besselPoint_map_eq_of_isBesselLaw ha hν hν'⟩
  filter_upwards [ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw ha hν),
    ae_summable_alphaPlus_of_isBesselLaw ha hν] with ω hω hs
  refine ⟨hω.1, hω.2, ?_⟩
  rw [bessel_firstPowerSumENNReal_eq hs]
  exact ENNReal.ofReal_lt_top

end SymplecticOrthogonal
