module

public import SymplecticOrthogonal.JacobiElementaryLimit
public import SymplecticOrthogonal.LaguerreElementaryIntegrability
public import SymplecticOrthogonal.LaguerreMinorTransfer
import ExchangeableArrays.MatrixLimits
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Proposition 1.4 after supplying the normalized finite corner
spectral laws and their weak Bessel limit. -/

open Filter MeasureTheory Finset
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace SymplecticOrthogonal

open ExchangeableArrays

noncomputable section

/-- The elementary statistics of the native corner spectrum divided by twice its rank. -/
def halfCornerVector (m N : ℕ) (H : InfiniteHermitian) (j : Fin m) : ℝ :=
  scaledElementaryOfCorner N (j.val + 1) H / ((j.val + 1).factorial : ℝ) / 2 ^ (j.val + 1)

/-- Remove the factorial convention and the native reciprocal scale from the minor limit. -/
def halfCornerLimit (μ : Measure InfiniteHermitian) (m : ℕ) (H : InfiniteHermitian)
    (j : Fin m) : ℝ :=
  symmetricLimit μ (j.val + 1) H / ((j.val + 1).factorial : ℝ) / 2 ^ (j.val + 1)

private theorem halfCornerLimit_map_eq {m p : ℕ} {μ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] (hμ : IsPermutationInvariant μ) (hp : 0 < p)
    {ν : ProbabilityMeasure InverseWishart.Omega}
    (hLp : ∀ j : Fin m, MemLp (fun H => (corner (j.val + 1) H).det.re) (p : ℝ≥0∞) μ)
    (hWeak : ∀ f : BoundedContinuousFunction (Fin m → ℝ) ℝ,
      Tendsto (fun n => ∫ H, f (halfCornerVector m (n + 1) H) ∂μ) atTop
        (𝓝 (∫ ω, f (fun j => besselElementary (j.val + 1) ω) ∂ν.toMeasure))) :
    μ.map (halfCornerLimit μ m) =
      ν.toMeasure.map (fun ω j => besselElementary (j.val + 1) ω) ∧
        AEMeasurable (halfCornerLimit μ m) μ := by
  have hconv (j : Fin m) := scaledElementaryOfCorner_convergence hμ (j.val + 1)
    (Nat.succ_pos _) (p : ℝ) (by exact_mod_cast hp) (by simpa using hLp j)
  have hM : AEMeasurable (halfCornerLimit μ m) μ := by
    refine AEMeasurable.of_eval fun j => ?_
    exact ((hconv j).2.2.1.aemeasurable.div_const _).div_const _
  have hfinite (n : ℕ) : Measurable (halfCornerVector m n) :=
    Measurable.of_eval fun j =>
      ((measurable_scaledElementaryOfCorner n (j.val + 1)).div_const _).div_const _
  let e (ω : InverseWishart.Omega) (j : Fin m) := besselElementary (j.val + 1) ω
  have he : Measurable e := Measurable.of_eval fun j => measurable_besselElementary (j.val + 1)
  have hAE : ∀ᵐ H ∂μ, Tendsto (fun n => halfCornerVector m (n + 1) H)
      atTop (𝓝 (halfCornerLimit μ m H)) := by
    filter_upwards [ae_all_iff.mpr (fun j => (hconv j).1)] with H hH
    apply tendsto_pi_nhds.mpr
    intro j
    exact (((hH j).comp (tendsto_add_atTop_nat 1)).div_const _).div_const _
  let _ : IsProbabilityMeasure (μ.map (halfCornerLimit μ m)) :=
    (Measure.isProbabilityMeasure_map_iff hM).2 inferInstance
  let _ : IsProbabilityMeasure (ν.toMeasure.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  refine ⟨?_, hM⟩
  change μ.map (halfCornerLimit μ m) = ν.toMeasure.map e
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hM f.continuous.aestronglyMeasurable,
    integral_map he.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hfinite (n + 1))).aestronglyMeasurable)
      (integrable_const _) (fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _)
      (hAE.mono fun _ hx => (f.continuous.tendsto _).comp hx))
    (hWeak f)

private theorem prod_halfCornerLimit {m : ℕ} (h : Fin m → ℕ)
    (μ : Measure InfiniteHermitian) (H : InfiniteHermitian) :
    (∏ j, halfCornerLimit μ m H j ^ h j) =
      (∏ j, (symmetricLimit μ (j.val + 1) H / ((j.val + 1).factorial : ℝ)) ^ h j) /
        (2 : ℝ) ^ elementaryWeight h := by
  simp only [halfCornerLimit, div_pow, prod_div_distrib, ← pow_mul, prod_pow_eq_pow_sum,
    elementaryWeight]

/-- Assembly of Proposition 1.4 from the actual matrix law and its
finite and weak-limit spectral identifications. The ordinary Laguerre
integrability is discharged locally. -/
theorem proposition1_4_of_matrix_limits
    (hProof : ∀ (m : ℕ) (a : ℝ) (h : Fin (m + 1) → ℕ)
      (ν : ProbabilityMeasure InverseWishart.Omega), 0 < a → IsBesselLaw a ν →
      h (Fin.last m) ≠ 0 →
      (∑ j, (h j : ℝ)) < a + 1 →
      ∃ μ : ProbabilityMeasure InfiniteHermitian, IsPermutationInvariant μ.toMeasure ∧
        (∀ j : Fin (m + 1), MemLp (fun H => (corner (j.val + 1) H).det.re)
          (∑ j, (h j : ℝ≥0∞)) μ.toMeasure) ∧
        (∀ f : BoundedContinuousFunction (Fin (m + 1) → ℝ) ℝ,
          Tendsto (fun n => ∫ H, f (halfCornerVector (m + 1) (n + 1) H) ∂μ.toMeasure)
            atTop (𝓝 (∫ ω, f (fun j => besselElementary (j.val + 1) ω) ∂ν.toMeasure))) ∧
        ∀ N : ℕ, 0 < N →
          (∫ H, ∏ j, elementaryOfCorner N (j.val + 1) H ^ h j ∂μ.toMeasure) /
            (2 : ℝ) ^ elementaryWeight h =
              ∫ x, elementaryMoment h x ∂InverseWishart.laguerreEigenvalueLaw a N) :
    Proposition1_4 := by
  intro m a h ν ha hν hlast hb
  intro Q
  obtain ⟨μ, hμ, hLp, hWeak, hCorner⟩ := hProof m a h ν ha hν hlast hb
  let p : ℕ := ∑ j, h j
  have hp : 0 < p := (Nat.pos_of_ne_zero hlast).trans_le
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last m)))
  have hpcast : (p : ℝ≥0∞) = ∑ j, (h j : ℝ≥0∞) := by simp [p]
  obtain ⟨hmap, hMeas⟩ := halfCornerLimit_map_eq hμ hp (by simpa only [hpcast] using hLp) hWeak
  have he : Measurable (fun (ω : InverseWishart.Omega) (j : Fin (m + 1)) =>
      besselElementary (j.val + 1) ω) :=
    Measurable.of_eval fun j => measurable_besselElementary (j.val + 1)
  let F (x : Fin (m + 1) → ℝ) := ∏ j, x j ^ h j
  have hF : Continuous F := continuous_finsetProd _ fun j _ => (continuous_apply j).pow _
  obtain ⟨hI, hEq⟩ := exchangeable_elementaryMoment_fin_diff_with_integrability μ.toMeasure hμ m h
    hlast (fun j _ => hLp j)
  have hIhalf : Integrable (F ∘ halfCornerLimit μ.toMeasure (m + 1)) μ.toMeasure := by
    change Integrable (fun H => ∏ j, halfCornerLimit μ.toMeasure (m + 1) H j ^ h j) μ.toMeasure
    simp_rw [prod_halfCornerLimit]
    exact hI.div_const _
  have hIMap := (integrable_map_measure hF.aestronglyMeasurable hMeas).2 hIhalf
  rw [hmap, integrable_map_measure hF.aestronglyMeasurable he.aemeasurable] at hIMap
  refine ⟨hIMap, fun N _ => integrable_laguerre_elementaryMoment h hb, ?_⟩
  have hFMap := congrArg (fun M => ∫ x, F x ∂M) hmap
  rw [integral_map hMeas hF.aestronglyMeasurable,
    integral_map he.aemeasurable hF.aestronglyMeasurable] at hFMap
  change (∫ ω, F _ ∂ν.toMeasure) = _
  rw [← hFMap]
  change (∫ H, ∏ j, halfCornerLimit μ.toMeasure (m + 1) H j ^ h j ∂μ.toMeasure) = _
  simp_rw [prod_halfCornerLimit, integral_div, hEq]
  rw [mul_div_assoc, sum_div]
  apply congrArg (fun y : ℝ => 1 / (Q.factorial : ℝ) * y)
  apply sum_congr rfl
  intro N hN
  rw [mul_div_assoc, hCorner N (lt_of_lt_of_le (Nat.succ_pos _) (mem_Icc.mp hN).1), Nat.add_comm N Q]

end

end SymplecticOrthogonal
