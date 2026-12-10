module

public import PainleveOrthogonalSymplectic.JacobiKernelLimit
public import SymplecticOrthogonal.JacobiHardEdge
import all SymplecticOrthogonal.JacobiCountBounds
import SymplecticOrthogonal.JacobiWindowMoments
import SymplecticOrthogonal.JointCountMoments
import Batteries.Tactic.OpenPrivate

/-! Compact-window convergence from Section 5, at quarter Bessel scale.
The donor's DCT, determinant and count-moment arguments apply once the kernel
limit is established for the full admissible range of shapes. -/

open Filter MeasureTheory Set InverseWishart SymplecticOrthogonal
open scoped BigOperators ENNReal Topology

open private correlation_bound_on_window from SymplecticOrthogonal.JacobiCountBounds

namespace PainleveOrthogonalSymplectic

noncomputable section

set_option maxHeartbeats 600000 in
/-- Local uniform convergence of the kernels passes to every bounded Borel
factorial correlation test supported in a compact subset of the positive orthant. -/
private theorem jacobiCorrelationIntegral_tendsto_all (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Measurable φ)
    {A : ℝ} (hA : ∀ x, ‖φ x‖ ≤ A) {S : Set (Fin r → Positive)} (hS : IsCompact S)
    (hzero : ∀ x ∉ S, φ x = 0) :
    Tendsto (fun N => ∫ x, correlationTest (scaledJacobiKernel a b N) φ x
      ∂(Measure.pi fun _ : Fin r => positiveLebesgue)) atTop
      (𝓝 (∫ x, correlationTest (quarterBesselKernel a) φ x
        ∂(Measure.pi fun _ : Fin r => positiveLebesgue))) := by
  let C : Set (Positive × Positive) :=
    ⋃ i : Fin r, ⋃ j : Fin r, (fun x : Fin r → Positive => (x i, x j)) '' S
  have hC : IsCompact C :=
    isCompact_iUnion fun i => isCompact_iUnion fun j =>
      hS.image ((continuous_apply i).prodMk (continuous_apply j))
  obtain ⟨B₀, hB₀⟩ := (hC.image (continuous_quarterBesselKernel_all a ha)).isBounded.exists_norm_le
  let B := max B₀ 0 + 1
  have hKbd : ∀ᶠ N in atTop, ∀ p ∈ C, ‖scaledJacobiKernel a b N p.1 p.2‖ ≤ B := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (jacobiHardEdge_quarter_uniform a b ha hb hC) 1 zero_lt_one] with N hN p hp
    have hclose := hN p hp
    rw [dist_comm, dist_eq_norm] at hclose
    have hlim : ‖quarterBesselKernel a p.1 p.2‖ ≤ B₀ := hB₀ _ ⟨p, hp, rfl⟩
    calc
      _ ≤ ‖quarterBesselKernel a p.1 p.2‖ +
          ‖scaledJacobiKernel a b N p.1 p.2 - quarterBesselKernel a p.1 p.2‖ := norm_le_insert' _ _
      _ ≤ B := add_le_add (hlim.trans (le_max_left _ _)) hclose.le
  let μ : Measure (Fin r → Positive) := Measure.pi fun _ : Fin r => positiveLebesgue
  let D : (Fin r → Positive) → ℝ := S.indicator (fun _ => max A 0 * ((r.factorial : ℝ) * B ^ r))
  have hI : Integrable D μ := by
    apply IntegrableOn.integrable_indicator _ hS.isClosed.measurableSet
    exact integrableOn_const (positiveProductMeasure_compact_lt_top hS).ne
  have hbd : ∀ᶠ N in atTop, ∀ x, ‖correlationTest (scaledJacobiKernel a b N) φ x‖ ≤ D x := by
    filter_upwards [hKbd] with N hN x
    by_cases hx : x ∈ S
    · have hentry (i j : Fin r) : |scaledJacobiKernel a b N (x i) (x j)| ≤ B := by
        rw [← Real.norm_eq_abs]
        exact hN (x i, x j) (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_image_of_mem _ hx⟩⟩)
      change ‖φ x * kernelDet (scaledJacobiKernel a b N) x‖ ≤ S.indicator _ x
      rw [norm_mul, Real.norm_eq_abs (kernelDet _ _), indicator_of_mem hx]
      exact mul_le_mul ((hA x).trans (le_max_left _ _)) (abs_kernelDet_le _ x hentry)
        (abs_nonneg _) (le_max_right _ _)
    · simp [correlationTest, hzero x hx, D, indicator_of_notMem hx]
  apply tendsto_integral_filter_of_dominated_convergence D
    (.of_forall fun N => (measurable_correlationTest (measurable_scaledJacobiKernel a b N) hφ).aestronglyMeasurable)
    (hbd.mono fun _ hn => .of_forall hn) hI
  apply Eventually.of_forall
  intro x
  have hmat : Tendsto (fun N => Matrix.of
      (fun i j : Fin r => scaledJacobiKernel a b N (x i) (x j))) atTop
      (𝓝 (Matrix.of fun i j : Fin r => quarterBesselKernel a (x i) (x j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_scaledJacobiKernel_all a b ha hb (x i) (x j)
  exact (continuous_id.matrix_det.continuousAt.tendsto.comp hmat).const_mul (φ x)

private theorem compactWindow_diagonal_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {W : Set Positive} (hW : IsCompact W) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ x ∈ W, scaledJacobiKernel a b N x x ≤ B := by
  have hprod : IsCompact (W ×ˢ W) := hW.prod hW
  obtain ⟨B₀, hB₀⟩ := (hprod.image (continuous_quarterBesselKernel_all a ha)).isBounded.exists_norm_le
  let B := max B₀ 0 + 1
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (jacobiHardEdge_quarter_uniform a b ha hb hprod) 1 zero_lt_one] with N hN x hx
  have hclose := hN (x, x) ⟨hx, hx⟩
  rw [dist_comm, dist_eq_norm] at hclose
  have hlim : ‖quarterBesselKernel a x x‖ ≤ B₀ := hB₀ _ ⟨(x, x), ⟨hx, hx⟩, rfl⟩
  calc
    _ ≤ ‖scaledJacobiKernel a b N x x‖ := le_abs_self _
    _ ≤ ‖quarterBesselKernel a x x‖ +
            ‖scaledJacobiKernel a b N x x - quarterBesselKernel a x x‖ := norm_le_insert' _ _
    _ ≤ B := add_le_add (hlim.trans (le_max_left _ _)) hclose.le

private theorem scaledJacobiKernelDet_nonneg (a b : ℝ) (N : ℕ) {r : ℕ}
    (x : Fin r → Positive) : 0 ≤ kernelDet (scaledJacobiKernel a b N) x :=
  (scaledJacobiKernel_posSemidef a b N x).det_nonneg

private theorem scaledJacobiKernelDet_tendsto (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {r : ℕ} (x : Fin r → Positive) :
    Tendsto (fun N => kernelDet (scaledJacobiKernel a b N) x) atTop
      (𝓝 (kernelDet (quarterBesselKernel a) x)) := by
  have hmat : Tendsto (fun N => Matrix.of
      (fun i j : Fin r => scaledJacobiKernel a b N (x i) (x j))) atTop
      (𝓝 (Matrix.of fun i j : Fin r => quarterBesselKernel a (x i) (x j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_scaledJacobiKernel_all a b ha hb (x i) (x j)
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hmat

/-- Uniform determinant bounds hold on all finite powers of the same compact
window, with one finite-rank threshold for every tuple length. -/
private theorem compactWindow_kernelDet_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {W : Set Positive} (hW : IsCompact W) :
    ∃ B : ℝ, 0 < B ∧
      (∀ᶠ N in atTop, ∀ (r : ℕ) (x : Fin r → Positive), (∀ i, x i ∈ W) →
        kernelDet (scaledJacobiKernel a b N) x ∈ Icc 0 (B ^ r)) ∧
      ∀ (r : ℕ) (x : Fin r → Positive), (∀ i, x i ∈ W) →
        kernelDet (quarterBesselKernel a) x ∈ Icc 0 (B ^ r) := by
  obtain ⟨B, hB, hdiag⟩ := compactWindow_diagonal_bound a b ha hb hW
  have hfin : ∀ᶠ N in atTop, ∀ (r : ℕ) (x : Fin r → Positive), (∀ i, x i ∈ W) →
      kernelDet (scaledJacobiKernel a b N) x ∈ Icc 0 (B ^ r) := by
    filter_upwards [hdiag] with N hN r x hx
    refine ⟨scaledJacobiKernelDet_nonneg a b N x, ?_⟩
    exact det_le_pow_of_posSemidef (scaledJacobiKernel_posSemidef a b N x) fun i => hN _ (hx i)
  refine ⟨B, hB, hfin, fun r x hx => ?_⟩
  have ht := scaledJacobiKernelDet_tendsto a b ha hb x
  exact ⟨ge_of_tendsto' ht (fun N => scaledJacobiKernelDet_nonneg a b N x),
    le_of_tendsto ht (hfin.mono fun _ h => (h r x hx).2)⟩

private theorem correlation_bound_on_window {W : Set Positive} (hW : IsCompact W)
    {K : Positive → Positive → ℝ} (hK : Measurable (fun p : Positive × Positive => K p.1 p.2))
    {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Measurable φ) (hφb : ∀ x, ‖φ x‖ ≤ 1)
    (hφs : Function.support φ ⊆ univ.pi (fun _ => W)) {B : ℝ}
    (hB : ∀ x : Fin r → Positive, (∀ i, x i ∈ W) → kernelDet K x ∈ Icc 0 (B ^ r)) :
    Integrable (correlationTest K φ) (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
    |∫ x, correlationTest K φ x ∂(Measure.pi fun _ : Fin r => positiveLebesgue)| ≤
      (B * (positiveLebesgue W).toReal) ^ r := by
  let μ := Measure.pi fun _ : Fin r => positiveLebesgue
  let S : Set (Fin r → Positive) := univ.pi fun _ => W
  let D := S.indicator (fun _ => B ^ r)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => hW.isClosed.measurableSet
  have hW' : positiveLebesgue W < ∞ := by
    rw [positiveLebesgue, (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
    exact (hW.image continuous_subtype_val).measure_lt_top
  have hμS : μ S = (positiveLebesgue W) ^ r := by
    rw [show μ S = (Measure.pi fun _ : Fin r => positiveLebesgue) (univ.pi fun _ => W) from rfl,
      Measure.pi_pi]
    simp
  have hID : Integrable D μ := by
    apply IntegrableOn.integrable_indicator _ hS
    exact integrableOn_const (hμS ▸ (ENNReal.pow_lt_top hW').ne)
  have hpt (x : Fin r → Positive) : ‖correlationTest K φ x‖ ≤ D x := by
    by_cases hx : x ∈ S
    · have hdet := hB x fun i => hx i (mem_univ i)
      change ‖φ x * kernelDet K x‖ ≤ S.indicator (fun _ => B ^ r) x
      rw [norm_mul, Real.norm_eq_abs (kernelDet K x), abs_of_nonneg hdet.1, indicator_of_mem hx]
      exact (mul_le_of_le_one_left hdet.1 (hφb x)).trans hdet.2
    · have hz : φ x = 0 := not_not.mp (fun hn => hx (hφs hn))
      simp [correlationTest, hz, D, indicator_of_notMem hx]
  have hI := hID.mono' (measurable_correlationTest hK hφ).aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨hI, ?_⟩
  calc
    _ = ‖∫ x, correlationTest K φ x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖correlationTest K φ x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, D x ∂μ := integral_mono hI.norm hID hpt
    _ = _ := by
      rw [show D = S.indicator (fun _ => B ^ r) from rfl, integral_indicator_const _ hS, smul_eq_mul,
        measureReal_def, hμS, ENNReal.toReal_pow, mul_pow, mul_comm]

/-- Uniform exponential bounds on compact-window factorial correlation integrals.
One constant and one finite-rank threshold work for every order and test. -/
private theorem compactWindow_correlation_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {W : Set Positive} (hW : IsCompact W) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ N in atTop, ∀ (r : ℕ) (φ : (Fin r → Positive) → ℝ), Measurable φ →
        (∀ x, ‖φ x‖ ≤ 1) → Function.support φ ⊆ univ.pi (fun _ => W) →
        Integrable (correlationTest (scaledJacobiKernel a b N) φ)
          (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
        |∫ x, correlationTest (scaledJacobiKernel a b N) φ x
          ∂(Measure.pi fun _ : Fin r => positiveLebesgue)| ≤ C ^ r) ∧
      ∀ (r : ℕ) (φ : (Fin r → Positive) → ℝ), Measurable φ →
        (∀ x, ‖φ x‖ ≤ 1) → Function.support φ ⊆ univ.pi (fun _ => W) →
        Integrable (correlationTest (quarterBesselKernel a) φ)
          (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
        |∫ x, correlationTest (quarterBesselKernel a) φ x
          ∂(Measure.pi fun _ : Fin r => positiveLebesgue)| ≤ C ^ r := by
  obtain ⟨B, hB, hfin, hlim⟩ := compactWindow_kernelDet_bound a b ha hb hW
  refine ⟨B * (positiveLebesgue W).toReal, mul_nonneg hB.le ENNReal.toReal_nonneg, ?_, ?_⟩
  · filter_upwards [hfin] with N hN r φ hφ hφb hφs
    exact correlation_bound_on_window hW (measurable_scaledJacobiKernel a b N) hφ hφb hφs (hN r)
  · intro r φ hφ hφb hφs
    exact correlation_bound_on_window hW (continuous_quarterBesselKernel_all a ha).measurable
      hφ hφb hφs (hlim r)

/-- The compact-window exponential bound for actual factorial expectations.
The Jacobi rank threshold is uniform in the length of the tuple. -/
public theorem compactWindow_factorial_bound_all (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {W : Set Positive} (hW : IsCompact W) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (φ : (Fin r → Positive) → ℝ), Measurable φ →
        (∀ x, ‖φ x‖ ≤ 1) → Function.support φ ⊆ univ.pi (fun _ => W) →
        Integrable (fun x => Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)) (jacobiLaw N a b) ∧
        |∫ x, Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x) ∂jacobiLaw N a b| ≤ C ^ r) ∧
      ∀ (r : ℕ) (φ : (Fin r → Positive) → ℝ), Measurable φ →
        (∀ x, ‖φ x‖ ≤ 1) → Function.support φ ⊆ univ.pi (fun _ => W) →
        Integrable (quarterBesselFactorialTest φ) ν.toMeasure ∧
        |∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure| ≤ C ^ r := by
  obtain ⟨C, hC, hfin, hlim⟩ := compactWindow_correlation_bound a b ha hb hW
  obtain ⟨R, hR⟩ := hW.bddAbove_image continuous_subtype_val.continuousOn
  have hR' : ∀ᶠ N : ℕ in atTop, R < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)
  refine ⟨C, hC, ?_, ?_⟩
  · filter_upwards [hfin, hR', eventually_gt_atTop (0 : ℕ)] with N hN hRN hN₀ r φ hφ hφb hφs
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN₀
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN₀
    have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ hN₁ (by decide : (2 : ℕ) ≠ 0)
    have hs : Function.support φ ⊆ {x | ∀ j, (x j).val < (N : ℝ) ^ 2} := by
      intro x hx j
      have hw : x j ∈ W := hφs hx j (mem_univ j)
      exact ((hR (mem_image_of_mem _ hw)).trans_lt hRN).trans_le hsq
    obtain ⟨hI, _, hE⟩ := finiteJacobiScaledPositiveCorrelation_supported ha hb
      (sq_pos_of_pos hNp) N r φ hφ hφb hs
    refine ⟨hI, ?_⟩
    rw [hE]
    exact (hN r φ hφ hφb hφs).2
  · intro r
    cases r with
    | zero =>
      intro φ _ hφb _
      let x : Fin 0 → Positive := Fin.elim0
      have hzero (ω : Omega) : quarterBesselFactorialTest φ ω = φ x := by
        simp only [quarterBesselFactorialTest, factorialTest, tsum_fintype, Finset.univ_unique,
          Finset.sum_singleton, Function.comp_apply, Fin.forall_fin_zero, dite_true]
        exact congrArg φ (Subsingleton.elim _ _)
      refine ⟨?_, ?_⟩
      · rw [funext hzero]
        exact integrable_const _
      · rw [show (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure) = φ x by
            simp [hzero, integral_const, measureReal_def], pow_zero, ← Real.norm_eq_abs]
        exact hφb x
    | succ r =>
      intro φ hφ hφb hφs
      obtain ⟨hI, _, hE⟩ := quarterBesselFactorial_correlation_integral_borel ha hν r hφ
        zero_le_one (fun x => by simpa only [Real.norm_eq_abs] using hφb x)
        (isCompact_univ_pi fun _ => hW) hφs
      refine ⟨hI, ?_⟩
      rw [hE]
      exact (hlim _ φ hφ hφb hφs).2

/-- The compact-window factorial expectations converge for every bounded Borel test. -/
public theorem tendsto_jacobiFactorialTest_borel_all (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (r : ℕ)
    {φ : (Fin (r + 1) → Positive) → ℝ} (hφ : Measurable φ)
    {A : ℝ} (hA : ∀ x, ‖φ x‖ ≤ A) {S : Set (Fin (r + 1) → Positive)} (hS : IsCompact S)
    (hs : Function.support φ ⊆ S) :
    Tendsto (fun N : ℕ => ∫ x, Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)
      ∂jacobiLaw N a b) atTop
      (𝓝 (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure)) := by
  have hA₀ : 0 ≤ A := (norm_nonneg (φ (fun _ => ⟨1, zero_lt_one⟩))).trans (hA _)
  have hAbs (x : Fin (r + 1) → Positive) : |φ x| ≤ A := by simpa only [← Real.norm_eq_abs] using hA x
  have hl := quarterBesselFactorial_correlation_integral_borel ha hν r hφ hA₀ hAbs hS hs
  rw [hl.2.2]
  have hzero : ∀ x ∉ S, φ x = 0 := fun x hx => not_not.mp (fun he => hx (hs he))
  refine (jacobiCorrelationIntegral_tendsto_all a b ha hb hφ hA hS hzero).congr' ?_
  have hfinite := eventually_finiteJacobi_hardEdgeCorrelation_bounded ha hb φ hφ hA hS hs
  exact hfinite.mono fun _ hN => hN.2.2.symm

/-- Joint count probabilities for arbitrary events on a finite set of disjoint
positive windows with common bounds. -/
@[expose] public def DisjointWindowCountConvergence (a b : ℝ) (ν : ProbabilityMeasure Omega) : Prop :=
    ∀ (m : ℕ) (s : Fin m → Set ℝ), (∀ i, MeasurableSet (s i)) →
      Pairwise (fun i j => Disjoint (s i) (s j)) →
      ∀ (δ R : ℝ), 0 < δ → δ ≤ R → (∀ i, s i ⊆ Ioc δ R) →
        ∀ S : Set (Fin m → ℕ),
          Tendsto (fun N : ℕ => (jacobiLaw N a b).real
              {x | (fun i => jacobiWindowCount (s i) (fun j => (N : ℝ) ^ 2 * x j)) ∈ S})
            atTop (𝓝 (ν.toMeasure.real
              {ω | (fun i => ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard) ∈ S}))

private theorem tendsto_jacobiFactorialTest (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {W : Set Positive} (hW : IsCompact W)
    (r : ℕ) (φ : (Fin r → Positive) → ℝ) (hφ : Measurable φ) (hA : ∀ x, ‖φ x‖ ≤ 1)
    (hs : Function.support φ ⊆ univ.pi (fun _ => W)) :
    Tendsto (fun N : ℕ => ∫ x, Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)
      ∂jacobiLaw N a b) atTop (𝓝 (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure)) := by
  cases r with
  | zero =>
    let z : Fin 0 → Positive := Fin.elim0
    have hfinite {N : ℕ} (x : Fin N → ℝ) : Draft.finiteFactorialTest φ x = φ z := by
      simp only [Draft.finiteFactorialTest, Finset.univ_unique, Finset.sum_singleton,
        Fin.forall_fin_zero, dite_true]
      exact congrArg φ (Subsingleton.elim _ _)
    have hinfinite (ω : Omega) : quarterBesselFactorialTest φ ω = φ z := by
      simp only [quarterBesselFactorialTest, factorialTest, tsum_fintype, Finset.univ_unique,
        Finset.sum_singleton, Function.comp_apply, Fin.forall_fin_zero, dite_true]
      exact congrArg φ (Subsingleton.elim _ _)
    have (N : ℕ) : IsProbabilityMeasure (jacobiLaw N a b) :=
      jacobi_isProbability N a b ha hb
    simp_rw [hfinite, hinfinite, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul]
    exact tendsto_const_nhds
  | succ r =>
    exact tendsto_jacobiFactorialTest_borel_all a b ha hb hν r hφ hA
      (isCompact_univ_pi fun _ => hW) hs

/-- Joint count probabilities for disjoint windows at the Jacobi hard edge. -/
public theorem jacobiDisjointWindowCountConvergence_all (a b : ℝ) (ν : ProbabilityMeasure Omega)
    (ha : -1 < a) (hb : -1 < b) (hν : IsBesselLaw a ν) :
    DisjointWindowCountConvergence a b ν := by
  intro m s hsm hd δ R hδ _ hsR A
  have (N : ℕ) : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  let X (N : ℕ) (x : Fin N → ℝ) (i : Fin m) :=
    jacobiWindowCount (s i) (fun j => (N : ℝ) ^ 2 * x j)
  let Y (ω : Omega) (i : Fin m) := ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard
  have hX (N : ℕ) : Measurable (X N) := Measurable.of_eval fun i => by
    simp only [X, jacobiWindowCount_eq_ncard]
    exact measurable_ncard_preimages (fun j => (measurable_pi_apply j).const_mul _) (hsm i)
  have hY : Measurable Y := Measurable.of_eval fun i =>
    measurable_ncard_preimages (fun j => (measurable_pi_apply j).comp measurable_besselPoint) (hsm i)
  let μ (N : ℕ) : ProbabilityMeasure (Fin N → ℝ) := ⟨jacobiLaw N a b, inferInstance⟩
  let μX (N : ℕ) := (μ N).map (X N)
  let νY := ν.map Y
  let W : Set Positive := Subtype.val ⁻¹' Icc δ R
  have hW : IsCompact W :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc (by
      intro x hx
      exact ⟨⟨x, hδ.trans_le hx.1⟩, rfl⟩)
  have hWs (i : Fin m) : Subtype.val ⁻¹' s i ⊆ W := fun _ h => Ioc_subset_Icc_self (hsR i h)
  have hXeq (N : ℕ) (hN : 0 < N) (k : Fin m → ℕ) :
      (fun x => Draft.finiteFactorialTest (windowFactorialTest s k) (((N : ℝ) ^ 2) • x))
        =ᵐ[jacobiLaw N a b] mixedCountMoment k ∘ X N := by
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    exact finiteFactorialTest_windowFactorialTest hd k _ (fun j => mul_pos (sq_pos_of_pos hN') (hx.2 j))
  have hYeq (k : Fin m → ℕ) :
      quarterBesselFactorialTest (windowFactorialTest s k) =ᵐ[ν.toMeasure] mixedCountMoment k ∘ Y := by
    filter_upwards [ae_alphaPlus_pos_of_isBesselLaw ha hν, ae_tendsto_besselPoint_atTop ha hν]
      with ω hp ht
    exact quarterBesselFactorialTest_windowFactorialTest hd k ω hp fun i =>
      (finite_sublevel_of_tendsto_atTop ht R).subset fun _ hj => (hsR i hj).2
  have hMX (N : ℕ) (k : Fin m → ℕ) : AEStronglyMeasurable (mixedCountMoment k)
      (μX N).toMeasure := (measurable_of_countable _).aestronglyMeasurable
  have hMY (k : Fin m → ℕ) : AEStronglyMeasurable (mixedCountMoment k) νY.toMeasure :=
    (measurable_of_countable _).aestronglyMeasurable
  have hIX (N : ℕ) (k : Fin m → ℕ) :
      (∫ n, mixedCountMoment k n ∂(μX N).toMeasure) =
        ∫ x, (mixedCountMoment k ∘ X N) x ∂jacobiLaw N a b :=
    integral_map (hX N).aemeasurable (hMX N k)
  have hIY (k : Fin m → ℕ) :
      (∫ n, mixedCountMoment k n ∂νY.toMeasure) = ∫ ω, (mixedCountMoment k ∘ Y) ω ∂ν.toMeasure :=
    integral_map hY.aemeasurable (hMY k)
  obtain ⟨C, hC, hfin, hlim⟩ := compactWindow_factorial_bound_all a b ha hb hν hW
  have hμmom : ∀ᶠ N in atTop, ∀ k, Integrable (mixedCountMoment k) (μX N).toMeasure ∧
      (∫ n, mixedCountMoment k n ∂(μX N).toMeasure) ≤ C ^ (∑ i, k i) := by
    filter_upwards [hfin, eventually_gt_atTop (0 : ℕ)] with N hfin hN k
    obtain ⟨hI, hB⟩ := hfin _ _ (measurable_windowFactorialTest hsm k)
      (norm_windowFactorialTest_le_one s k) (windowFactorialTest_support s k hWs)
    refine ⟨(integrable_map_measure (hMX N k) (hX N).aemeasurable).2
      (hI.congr (hXeq N hN k)), ?_⟩
    rw [hIX, ← integral_congr_ae (hXeq N hN k)]
    exact (le_abs_self _).trans hB
  have hνmom (k : Fin m → ℕ) : Integrable (mixedCountMoment k) νY.toMeasure ∧
      (∫ n, mixedCountMoment k n ∂νY.toMeasure) ≤ C ^ (∑ i, k i) := by
    obtain ⟨hI, hB⟩ := hlim _ _ (measurable_windowFactorialTest hsm k)
      (norm_windowFactorialTest_le_one s k) (windowFactorialTest_support s k hWs)
    refine ⟨(integrable_map_measure (hMY k) hY.aemeasurable).2 (hI.congr (hYeq k)), ?_⟩
    rw [hIY, ← integral_congr_ae (hYeq k)]
    exact (le_abs_self _).trans hB
  have hM (k : Fin m → ℕ) : Tendsto (fun N => ∫ n, mixedCountMoment k n ∂(μX N).toMeasure)
      atTop (𝓝 (∫ n, mixedCountMoment k n ∂νY.toMeasure)) := by
    rw [hIY, ← integral_congr_ae (hYeq k)]
    refine (tendsto_jacobiFactorialTest a b ha hb hν hW _ _
      (measurable_windowFactorialTest hsm k) (norm_windowFactorialTest_le_one s k)
      (windowFactorialTest_support s k hWs)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [hIX, integral_congr_ae (hXeq N hN k)]
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have ht := tendsto_jointCount_measure_of_moments μX νY C hC hμmom hνmom hM A
  simp_rw [measureReal_def, show ∀ N, (μX N).toMeasure A =
      (jacobiLaw N a b) (X N ⁻¹' A) from fun N => (μ N).map_apply' (hX N).aemeasurable hA,
    show νY.toMeasure A = ν.toMeasure (Y ⁻¹' A) from ν.map_apply' hY.aemeasurable hA] at ht
  exact ht

end

end PainleveOrthogonalSymplectic
