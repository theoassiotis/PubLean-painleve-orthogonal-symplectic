module

public import SymplecticOrthogonal.JacobiCorrelationLimit
public import SymplecticOrthogonal.JacobiProjectionLaw
public import SymplecticOrthogonal.BesselQuarterMeasure
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-! Determinant and factorial expectation bounds on compact positive windows. -/

open Filter MeasureTheory Set InverseWishart
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- A positive semidefinite matrix with diagonal bounded by `B` has determinant
bounded by `B ^ r`. The arithmetic-geometric mean inequality is applied to
the nonnegative eigenvalues. -/
theorem det_le_pow_of_posSemidef {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) {B : ℝ} (hB : ∀ i, A i i ≤ B) : A.det ≤ B ^ r := by
  by_cases hr : r = 0
  · subst r
    simp
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  let e := hA.isHermitian.eigenvalues
  have hnonneg (i : Fin r) : 0 ≤ e i := hA.eigenvalues_nonneg i
  have hAMGM := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin r => (1 : ℝ)) e
    (fun _ _ => zero_le_one) (by simpa using hr') (fun i _ => hnonneg i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hAMGM
  have htrace : (∑ i, e i) ≤ (r : ℝ) * B := by
    calc
      _ = A.trace := by simpa [e] using hA.isHermitian.trace_eq_sum_eigenvalues.symm
      _ ≤ ∑ _ : Fin r, B := Finset.sum_le_sum fun i _ => hB i
      _ = _ := by simp [nsmul_eq_mul]
  have hroot := hAMGM.trans ((div_le_iff₀ hr').mpr (by simpa [mul_comm] using htrace))
  have hp : 0 ≤ ∏ i, e i := Finset.prod_nonneg fun i _ => hnonneg i
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hp _) hroot hr'.le
  rw [← Real.rpow_mul hp, inv_mul_cancel₀ hr'.ne', Real.rpow_one, Real.rpow_natCast] at hpow
  simpa [e, hA.isHermitian.det_eq_prod_eigenvalues] using hpow

/-- The scaled Jacobi projection matrix is the Gram matrix of the scaled
Jacobi polynomial waves. This includes the empty projection at rank zero. -/
theorem scaledJacobiKernel_posSemidef (a b : ℝ) (N : ℕ) {r : ℕ}
    (x : Fin r → Positive) :
    (Matrix.of fun i j : Fin r => scaledJacobiKernel a b N (x i) (x j)).PosSemidef := by
  let F : Matrix (Fin r) (Fin N) ℝ := Matrix.of fun i j =>
    jacobiWave a b (jacobiEndpointSqNorm a b) j.val ((x i).val / (N : ℝ) ^ 2) / N
  have hF : (Matrix.of fun i j : Fin r => scaledJacobiKernel a b N (x i) (x j)) =
      F * F.conjTranspose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, F,
      scaledJacobiKernel, jacobiProjectionKernel, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [div_mul_div_comm, pow_two]
  rw [hF]
  exact Matrix.posSemidef_self_mul_conjTranspose F

private theorem compactWindow_diagonal_bound (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {W : Set Positive} (hW : IsCompact W) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ x ∈ W, scaledJacobiKernel a b N x x ≤ B := by
  have hprod : IsCompact (W ×ˢ W) := hW.prod hW
  obtain ⟨B₀, hB₀⟩ := (hprod.image (continuous_quarterBesselKernel a ha)).isBounded.exists_norm_le
  let B := max B₀ 0 + 1
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (jacobiHardEdge_kernel_uniform a b ha hb hprod) 1 zero_lt_one] with N hN x hx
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

private theorem scaledJacobiKernelDet_tendsto (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {r : ℕ} (x : Fin r → Positive) :
    Tendsto (fun N => kernelDet (scaledJacobiKernel a b N) x) atTop
      (𝓝 (kernelDet (quarterBesselKernel a) x)) := by
  have hmat : Tendsto (fun N => Matrix.of
      (fun i j : Fin r => scaledJacobiKernel a b N (x i) (x j))) atTop
      (𝓝 (Matrix.of fun i j : Fin r => quarterBesselKernel a (x i) (x j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_scaledJacobiKernel a b ha hb (x i) (x j)
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hmat

/-- Uniform determinant bounds hold on all finite powers of the same compact
window, with one finite-rank threshold for every tuple length. -/
theorem compactWindow_kernelDet_bound (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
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
theorem compactWindow_correlation_bound (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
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
    exact correlation_bound_on_window hW (continuous_quarterBesselKernel a ha).measurable
      hφ hφb hφs (hlim r)

/-- The compact-window exponential bound for actual factorial expectations.
The Jacobi rank threshold is uniform in the length of the tuple. -/
theorem compactWindow_factorial_bound (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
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
  have ha' : -1 < a := by linarith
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
    obtain ⟨hI, _, hE⟩ := finiteJacobiScaledPositiveCorrelation_supported ha' hb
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
      obtain ⟨hI, _, hE⟩ := quarterBesselFactorial_correlation_integral_borel ha' hν r hφ
        zero_le_one (fun x => by simpa only [Real.norm_eq_abs] using hφb x)
        (isCompact_univ_pi fun _ => hW) hφs
      refine ⟨hI, ?_⟩
      rw [hE]
      exact (hlim _ φ hφ hφb hφs).2

end SymplecticOrthogonal
