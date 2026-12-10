module

public import SymplecticOrthogonal.BesselScale
import all SymplecticOrthogonal.BesselMeanReduction
import all SymplecticOrthogonal.BesselKernelFirstMean
import all InverseWishart.ParticleVariance
import Batteries.Tactic.OpenPrivate

/-! The native inverse-Bessel coordinates are summable throughout the admissible
parameter range. A local first-moment bound suffices because only finitely many
native coordinates exceed a positive threshold. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open InverseWishart InverseWishart.Draft

open private meanCutoff continuous_meanCutoff meanCutoff_nonneg meanCutoff_le
  monotone_meanCutoff hasCompactSupport_meanCutoff exists_meanCutoff_eq
  from SymplecticOrthogonal.BesselMeanReduction
open private weightedFiniteKernel weightedLimitKernel weightedFiniteKernel_nonneg
  measurable_weightedFiniteKernel weightedKernel_tendsto
  from SymplecticOrthogonal.BesselKernelFirstMean
open private particleWeight_finite from InverseWishart.ParticleVariance

private theorem exists_lintegral_weightedLimitKernel_small {a : ℝ} (ha : -1 < a) :
    ∃ d : ℝ, 0 < d ∧
      (∫⁻ x in {x : Positive | x.val < d},
        ENNReal.ofReal (weightedLimitKernel a x) ∂positiveLebesgue) ≤ 1 := by
  obtain ⟨d, hd, h⟩ := uniformSmallParticles_of_wavefunctionBounds
    (laguerreWavefunctionBounds_of_intermediate laguerreIntermediateWavefunctionBounds)
    a ha 2 (by norm_num)
  let S : Set Positive := {x | x.val < d}
  let μ := positiveLebesgue.restrict S
  let f (N : ℕ) := fun x : Positive => ENNReal.ofReal (weightedFiniteKernel a N x)
  have hf (N : ℕ) : Measurable (f N) := (measurable_weightedFiniteKernel ha N).ennreal_ofReal
  have hbound : ∀ᶠ N : ℕ in atTop, (∫⁻ x, f N x ∂μ) ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    obtain ⟨hi, hle⟩ := h N hN
    have hF : weightedFiniteKernel a N =
        fun x => (1 / 2 : ℝ) * (x.val * scaledInverseLaguerreKernel a N x x) := by
      funext x
      unfold weightedFiniteKernel
      ring
    have hi' : Integrable (weightedFiniteKernel a N) μ := by
      rw [hF]
      exact hi.const_mul _
    rw [show f N = fun x => ENNReal.ofReal (weightedFiniteKernel a N x) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ (weightedFiniteKernel_nonneg ha N))]
    apply ENNReal.ofReal_le_one.mpr
    rw [hF, integral_const_mul]
    linarith
  refine ⟨d, hd, ?_⟩
  calc
    _ = ∫⁻ x, liminf (fun N => f N x) atTop ∂μ := by
      exact lintegral_congr fun x =>
        (ENNReal.tendsto_ofReal (weightedKernel_tendsto ha x)).liminf_eq.symm
    _ ≤ liminf (fun N => ∫⁻ x, f N x ∂μ) atTop := lintegral_liminf_le hf
    _ ≤ 1 := liminf_le_of_frequently_le' hbound.frequently

/-- For every determinantal representative the native positive coordinates are
summable almost surely throughout the admissible parameter range. -/
theorem ae_summable_alphaPlus_of_isBesselLaw {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) :
    ∀ᵐ ω ∂ν.toMeasure, Summable (alphaPlus ω) := by
  classical
  obtain ⟨d, hd, hkernel⟩ := exists_lintegral_weightedLimitKernel_small ha
  let f (n : ℕ) (x : Positive) := min (meanCutoff n x) (max 0 (d - x.val))
  have hf (n : ℕ) : Continuous (f n) :=
    (continuous_meanCutoff n).min (continuous_const.max (continuous_const.sub continuous_subtype_val))
  have hf0 (n : ℕ) (x : Positive) : 0 ≤ f n x :=
    le_min (meanCutoff_nonneg n x) (le_max_left ..)
  have hfs (n : ℕ) : HasCompactSupport (f n) := by
    apply HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_meanCutoff n)
    intro x hx
    apply subset_tsupport
    by_contra h
    have hzero : meanCutoff n x = 0 := not_not.mp h
    exact hx (by simp [f, hzero])
  have hs (n : ℕ) (ω : Omega) : Summable (particleWeight (f n) ω) := by
    obtain ⟨k, hk⟩ := particleWeight_finite (hfs n) ω
    exact summable_of_ne_finset_zero (s := Finset.range k) fun i hi =>
      hk i (Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h))
  have hw (n : ℕ) (ω : Omega) (i : ℕ) : 0 ≤ particleWeight (f n) ω i := by
    unfold particleWeight
    split
    · exact hf0 _ _
    · rfl
  let G (n : ℕ) (ω : Omega) := ENNReal.ofReal (weightedParticleSum (f n) ω)
  have hG (n : ℕ) : Measurable (G n) := by
    apply (Measurable.tsum fun i => ?_).ennreal_ofReal
    have hα := (measurable_pi_apply i).comp measurable_alphaPlus
    have hloc : Measurable (fun ω : {ω : Omega | 0 < alphaPlus ω i} =>
        (⟨alphaPlus ω.val i, ω.property⟩ : Positive)) :=
      (hα.comp measurable_subtype_coe).subtype_mk
    exact ((hf n).measurable.comp hloc).dite measurable_const
      (measurableSet_lt measurable_const hα)
  have hmono : Monotone G := by
    intro m n hmn ω
    apply ENNReal.ofReal_le_ofReal
    exact (hs m ω).tsum_le_tsum (fun i => by
      unfold particleWeight
      split
      · exact min_le_min_right _ (monotone_meanCutoff hmn _)
      · rfl) (hs n ω)
  have hdiag (x : Positive) : 0 ≤ inverseBesselKernel a x x := by
    have h := inverseBesselKernelDet_nonneg_of_limit
      (inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit) a ha (fun _ : Fin 1 => x)
    simpa [kernelDet, Matrix.det_fin_one] using h
  have hGle (n : ℕ) : (∫⁻ ω, G n ω ∂ν.toMeasure) ≤ 1 := by
    obtain ⟨hi, hj, heq⟩ := weightedParticleSum_integral hν (hf n) (hfs n)
    change (∫⁻ ω, ENNReal.ofReal (weightedParticleSum (f n) ω) ∂ν.toMeasure) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => tsum_nonneg (hw n ω)),
      heq, ofReal_integral_eq_lintegral_ofReal hj]
    · let S : Set Positive := {x | x.val < d}
      have hSm : MeasurableSet S := measurableSet_lt measurable_subtype_coe measurable_const
      rw [← lintegral_indicator hSm] at hkernel
      refine (lintegral_mono fun x => ?_).trans hkernel
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right ((min_le_left ..).trans (meanCutoff_le n x)) (hdiag x))
      · have hx' : d ≤ x.val := le_of_not_gt hx
        simp [indicator_of_notMem hx, f, max_eq_left (sub_nonpos.mpr hx'), meanCutoff_nonneg]
    · exact ae_of_all _ fun x => mul_nonneg (hf0 n x) (hdiag x)
  have hsupBound : (∫⁻ ω, (⨆ n, G n ω) ∂ν.toMeasure) ≤ 1 := by
    rw [lintegral_iSup hG hmono]
    exact iSup_le hGle
  filter_upwards [ae_lt_top (Measurable.iSup hG) (hsupBound.trans_lt (by simp)).ne] with ω hfin
  have ht : Tendsto (alphaPlus ω) atTop (𝓝 0) := by
    have ht' := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
      ω.property.2.2.2.2.1.tendsto_atTop_zero
    rw [Real.sqrt_zero] at ht'
    exact ht'.congr fun i => Real.sqrt_sq (ω.property.2.2.1 i)
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 _ (show 0 < d / 2 by positivity))
  rw [← summable_nat_add_iff k]
  apply summable_of_sum_range_le (fun i => ω.property.2.2.1 (i + k))
    (c := 2 * (⨆ n, G n ω).toReal)
  intro m
  have hcut : ∀ i ∈ Finset.range m, ∃ n, ∀ n' ≥ n,
      particleWeight (f n') ω (i + k) = alphaPlus ω (i + k) / 2 := by
    intro i _
    by_cases hp : 0 < alphaPlus ω (i + k)
    · obtain ⟨n, hn⟩ := exists_meanCutoff_eq ⟨alphaPlus ω (i + k), hp⟩
      refine ⟨n, fun n' hnn' => ?_⟩
      have he : meanCutoff n' ⟨alphaPlus ω (i + k), hp⟩ = alphaPlus ω (i + k) / 2 :=
        le_antisymm (meanCutoff_le n' _) (hn ▸ monotone_meanCutoff hnn' _)
      have hx := hk (i + k) (Nat.le_add_left k i)
      have hle : alphaPlus ω (i + k) / 2 ≤ max 0 (d - alphaPlus ω (i + k)) :=
        le_max_of_le_right (by linarith)
      rw [particleWeight, dite_eq_left hp, show f n' ⟨alphaPlus ω (i + k), hp⟩ =
        min (meanCutoff n' ⟨alphaPlus ω (i + k), hp⟩)
          (max 0 (d - alphaPlus ω (i + k))) from rfl, he, min_eq_left hle]
    · refine ⟨0, fun n' _ => ?_⟩
      rw [particleWeight, dite_eq_right hp, le_antisymm (le_of_not_gt hp) (ω.property.2.2.1 _),
        zero_div]
  let n := (Finset.range m).sup fun i =>
    if h : i ∈ Finset.range m then (hcut i h).choose else 0
  have hsum : (∑ i ∈ Finset.range m, alphaPlus ω (i + k) / 2) ≤ weightedParticleSum (f n) ω := by
    calc
      _ = ∑ i ∈ Finset.range m, particleWeight (f n) ω (i + k) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ((hcut i hi).choose_spec n
          (by simpa only [dite_eq_left hi] using Finset.le_sup (f := fun i =>
            if h : i ∈ Finset.range m then (hcut i h).choose else 0) hi)).symm
      _ = ∑ i ∈ (Finset.range m).map ⟨fun i => i + k, fun i j h => Nat.add_right_cancel h⟩,
          particleWeight (f n) ω i := by
        rw [Finset.sum_map]
        rfl
      _ ≤ _ := (hs n ω).sum_le_tsum _ (fun i _ => hw n ω i)
  have hG' : weightedParticleSum (f n) ω ≤ (⨆ n, G n ω).toReal := by
    have hn := ENNReal.toReal_mono hfin.ne (le_iSup (fun n => G n ω) n)
    change (ENNReal.ofReal (weightedParticleSum (f n) ω)).toReal ≤ _ at hn
    have hnonneg : 0 ≤ weightedParticleSum (f n) ω := tsum_nonneg (hw n ω)
    rwa [ENNReal.toReal_ofReal hnonneg] at hn
  rw [← Finset.sum_div] at hsum
  change (∑ i ∈ Finset.range m, alphaPlus ω (i + k)) ≤ _
  linarith

end SymplecticOrthogonal
