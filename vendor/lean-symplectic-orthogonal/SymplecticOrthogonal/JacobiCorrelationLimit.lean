module

public import SymplecticOrthogonal.JacobiProjectionLimit
public import InverseWishart.CorrelationLimit

/-! Compact-window convergence of the Jacobi factorial correlation integrals. -/

open Filter MeasureTheory Set InverseWishart
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

theorem measurable_scaledJacobiKernel (a b : ℝ) (N : ℕ) :
    Measurable (fun p : Positive × Positive => scaledJacobiKernel a b N p.1 p.2) := by
  have hW : Measurable (jacobiWeight a b) :=
    (measurable_id.pow_const a).mul ((measurable_const.sub measurable_id).pow_const b)
  have hw (j : ℕ) : Measurable (jacobiWave a b (jacobiEndpointSqNorm a b) j) :=
    ((Real.continuous_sqrt.measurable.comp hW).mul
      (jacobiEndpointPolynomial a b j).continuous.measurable).div_const _
  have h₁ : Measurable (fun p : Positive × Positive => p.1.val / (N : ℝ) ^ 2) :=
    (measurable_subtype_coe.comp measurable_fst).div_const _
  have h₂ : Measurable (fun p : Positive × Positive => p.2.val / (N : ℝ) ^ 2) :=
    (measurable_subtype_coe.comp measurable_snd).div_const _
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun j _ => ((hw j.val).comp h₁).mul ((hw j.val).comp h₂)

set_option maxHeartbeats 600000 in
/-- Local uniform convergence of the kernels passes to every bounded Borel
factorial correlation test supported in a compact subset of the positive orthant. -/
theorem jacobiCorrelationIntegral_tendsto (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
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
  obtain ⟨B₀, hB₀⟩ := (hC.image (continuous_quarterBesselKernel a ha)).isBounded.exists_norm_le
  let B := max B₀ 0 + 1
  have hKbd : ∀ᶠ N in atTop, ∀ p ∈ C, ‖scaledJacobiKernel a b N p.1 p.2‖ ≤ B := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (jacobiHardEdge_kernel_uniform a b ha hb hC) 1 zero_lt_one] with N hN p hp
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
      tendsto_scaledJacobiKernel a b ha hb (x i) (x j)
  exact (continuous_id.matrix_det.continuousAt.tendsto.comp hmat).const_mul (φ x)

end SymplecticOrthogonal
