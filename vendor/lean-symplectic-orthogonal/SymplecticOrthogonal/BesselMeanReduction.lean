module

public import SymplecticOrthogonal.BesselScale
import InverseWishart.LaguerreHardEdge
import InverseWishart.ParticleVariance

/-! The Bessel first inverse moment reduces to a weighted one-point kernel integral. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open InverseWishart

private def meanCutoff (n : ℕ) (x : Positive) : ℝ :=
  min (x.val / 2) (min (max 0 (((n : ℝ) + 1) * x.val - 1))
    (max 0 ((n : ℝ) + 1 - x.val)))

private theorem continuous_meanCutoff (n : ℕ) : Continuous (meanCutoff n) := by
  unfold meanCutoff
  fun_prop

private theorem meanCutoff_nonneg (n : ℕ) (x : Positive) : 0 ≤ meanCutoff n x :=
  le_min (div_nonneg x.property.le (by norm_num)) (le_min (le_max_left ..) (le_max_left ..))

private theorem meanCutoff_le (n : ℕ) (x : Positive) : meanCutoff n x ≤ x.val / 2 :=
  min_le_left ..

private theorem monotone_meanCutoff : Monotone meanCutoff := by
  intro m n hmn x
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  unfold meanCutoff
  gcongr
  exact x.property.le

private theorem meanCutoff_eq_zero_of_lt (n : ℕ) (x : Positive)
    (hx : x.val < 1 / ((n : ℝ) + 1)) : meanCutoff n x = 0 := by
  have h : ((n : ℝ) + 1) * x.val ≤ 1 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).1 hx]
  have hp : 0 ≤ x.val / 2 := div_nonneg x.property.le (by norm_num)
  simp [meanCutoff, max_eq_left (sub_nonpos.mpr h), hp]

private theorem meanCutoff_eq_zero_of_gt (n : ℕ) (x : Positive)
    (hx : (n : ℝ) + 1 < x.val) : meanCutoff n x = 0 := by
  have hp : 0 ≤ x.val / 2 := div_nonneg x.property.le (by norm_num)
  simp [meanCutoff, max_eq_left (sub_nonpos.mpr hx.le), hp]

private theorem hasCompactSupport_meanCutoff (n : ℕ) : HasCompactSupport (meanCutoff n) := by
  let S : Set Positive := Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hScl : IsClosed S := isClosed_Icc.preimage continuous_subtype_val
  have hS : IsCompact S := by
    rw [Subtype.isCompact_iff]
    have hS' : Subtype.val '' S = Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, (by positivity : 0 < 1 / ((n : ℝ) + 1)).trans_le hx.1⟩, hx, rfl⟩
    rw [hS']
    exact isCompact_Icc
  apply hS.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hScl
  intro x hx
  change meanCutoff n x ≠ 0 at hx
  constructor
  · by_contra! h
    exact hx (meanCutoff_eq_zero_of_lt n x h)
  · by_contra! h
    exact hx (meanCutoff_eq_zero_of_gt n x h)

private theorem exists_meanCutoff_eq (x : Positive) : ∃ n, meanCutoff n x = x.val / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max ((x.val / 2 + 1) / x.val) (x.val / 2 + x.val))
  have h₁ := (div_le_iff₀ x.property).1 ((le_max_left _ _).trans hn)
  have h₂ := (le_max_right _ _).trans hn
  have hm : (n : ℝ) * x.val ≤ ((n : ℝ) + 1) * x.val :=
    mul_le_mul_of_nonneg_right (by linarith) x.property.le
  refine ⟨n, min_eq_left (le_min ?_ ?_)⟩
  · exact (le_sub_iff_add_le.mpr (h₁.trans hm)).trans (le_max_right ..)
  · exact (show x.val / 2 ≤ (n : ℝ) + 1 - x.val by linarith).trans (le_max_right ..)

private theorem measurable_particleWeight_meanCutoff (n i : ℕ) :
    Measurable (fun ω => particleWeight (meanCutoff n) ω i) := by
  classical
  have hα : Measurable (fun ω : Omega => alphaPlus ω i) :=
    (measurable_pi_apply i).comp measurable_alphaPlus
  let S : Set Omega := {ω | 0 < alphaPlus ω i}
  let loc (ω : S) : Positive := ⟨alphaPlus ω.val i, ω.property⟩
  have hloc : Measurable loc := (hα.comp measurable_subtype_coe).subtype_mk
  exact ((continuous_meanCutoff n).measurable.comp hloc).dite measurable_const
    (measurableSet_lt measurable_const hα)

private theorem particleWeight_meanCutoff_nonneg (n : ℕ) (ω : Omega) (i : ℕ) :
    0 ≤ particleWeight (meanCutoff n) ω i := by
  unfold particleWeight
  split
  · exact meanCutoff_nonneg _ _
  · rfl

private theorem summable_particleWeight_meanCutoff (n : ℕ) (ω : Omega) :
    Summable (particleWeight (meanCutoff n) ω) := by
  have hsq : Tendsto (fun i => (alphaPlus ω i) ^ 2) atTop (𝓝 0) :=
    ω.property.2.2.2.2.1.tendsto_atTop_zero
  have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  rw [Real.sqrt_zero] at ht
  have hα : Tendsto (alphaPlus ω) atTop (𝓝 0) :=
    ht.congr fun i => Real.sqrt_sq (ω.property.2.2.1 i)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.mp hα).2 _ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  refine summable_of_ne_finset_zero (s := Finset.range M) fun i hi => ?_
  have hi' : M ≤ i := Nat.le_of_not_gt fun hj => hi (Finset.mem_range.mpr hj)
  unfold particleWeight
  split
  · exact meanCutoff_eq_zero_of_lt n _ (hM i hi')
  · rfl

private theorem monotone_ennreal_particleWeight (ω : Omega) :
    Monotone (fun n i => ENNReal.ofReal (particleWeight (meanCutoff n) ω i)) := by
  intro m n hmn i
  unfold particleWeight
  by_cases hi : 0 < alphaPlus ω i
  · simpa only [dite_eq_left hi] using ENNReal.ofReal_le_ofReal (monotone_meanCutoff hmn _)
  · simp only [dite_eq_right hi, le_refl]

private theorem iSup_ennreal_particleWeight (ω : Omega) (i : ℕ) :
    (⨆ n, ENNReal.ofReal (particleWeight (meanCutoff n) ω i)) =
      ENNReal.ofReal (alphaPlus ω i / 2) := by
  unfold particleWeight
  by_cases hi : 0 < alphaPlus ω i
  · simp only [dite_eq_left hi]
    obtain ⟨n, hn⟩ := exists_meanCutoff_eq ⟨alphaPlus ω i, hi⟩
    apply le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (meanCutoff_le n _))
    exact (congrArg ENNReal.ofReal hn).ge.trans
      (le_iSup (fun m => ENNReal.ofReal (meanCutoff m ⟨alphaPlus ω i, hi⟩)) n)
  · have hz : alphaPlus ω i = 0 := le_antisymm (le_of_not_gt hi) (ω.property.2.2.1 i)
    simp [hz]

private theorem iSup_ennreal_weightedParticleSum (ω : Omega) :
    (⨆ n, ENNReal.ofReal (weightedParticleSum (meanCutoff n) ω)) =
      infinitePowerSumENNReal 1 (besselPoint ω) := by
  unfold weightedParticleSum infinitePowerSumENNReal
  simp only [besselPoint, pow_one, inv_div,
    ENNReal.ofReal_tsum_of_nonneg (particleWeight_meanCutoff_nonneg _ ω)
      (summable_particleWeight_meanCutoff _ ω)]
  simp_rw [← lintegral_count]
  rw [← lintegral_iSup (fun _ => measurable_of_countable _) (monotone_ennreal_particleWeight ω)]
  exact lintegral_congr (iSup_ennreal_particleWeight ω)

/-- The extended Bessel first inverse power sum is the weighted diagonal
expectation of the native reciprocal kernel. -/
theorem lintegral_bessel_firstPowerSum_eq_kernel (a : ℝ) (ha : -1 < a)
    (ν : ProbabilityMeasure Omega) (hν : IsBesselLaw a ν) :
    (∫⁻ ω, infinitePowerSumENNReal 1 (besselPoint ω) ∂ν.toMeasure) =
      ∫⁻ x, ENNReal.ofReal (x.val / 2 * inverseBesselKernel a x x) ∂positiveLebesgue := by
  have hk := inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit
  have hK (x : Positive) : 0 ≤ inverseBesselKernel a x x := by
    have h := inverseBesselKernelDet_nonneg_of_limit hk a ha (fun _ : Fin 1 => x)
    simpa [kernelDet, Matrix.det_fin_one] using h
  have hmK : Measurable (fun x => inverseBesselKernel a x x) :=
    (measurable_inverseBesselKernel_of_limit hk a ha).comp
      (measurable_id.prodMk measurable_id)
  let f (n : ℕ) (ω : Omega) := ENNReal.ofReal (weightedParticleSum (meanCutoff n) ω)
  let g (n : ℕ) (x : Positive) := ENNReal.ofReal (meanCutoff n x * inverseBesselKernel a x x)
  have hf (n : ℕ) : Measurable (f n) :=
    (Measurable.tsum fun i => measurable_particleWeight_meanCutoff n i).ennreal_ofReal
  have hmf : Monotone f := by
    intro m n hmn ω
    unfold f weightedParticleSum
    simp only [ENNReal.ofReal_tsum_of_nonneg (particleWeight_meanCutoff_nonneg _ ω)
      (summable_particleWeight_meanCutoff _ ω)]
    exact ENNReal.tsum_le_tsum (monotone_ennreal_particleWeight ω hmn)
  have hg (n : ℕ) : Measurable (g n) :=
    ((continuous_meanCutoff n).measurable.mul hmK).ennreal_ofReal
  have hmg : Monotone g := fun m n hmn x =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (monotone_meanCutoff hmn x) (hK x))
  have hsup (x : Positive) : (⨆ n, g n x) = ENNReal.ofReal (x.val / 2 * inverseBesselKernel a x x) := by
    obtain ⟨n, hn⟩ := exists_meanCutoff_eq x
    refine le_antisymm (iSup_le fun m => ?_) ?_
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (meanCutoff_le m x) (hK x))
    · exact (show g n x = _ by simp [g, hn]).ge.trans (le_iSup (fun m => g m x) n)
  calc
    _ = ∫⁻ ω, ⨆ n, f n ω ∂ν.toMeasure :=
      lintegral_congr fun ω => (iSup_ennreal_weightedParticleSum ω).symm
    _ = ⨆ n, ∫⁻ ω, f n ω ∂ν.toMeasure := lintegral_iSup hf hmf
    _ = ⨆ n, ∫⁻ x, g n x ∂positiveLebesgue := by
      congr with n
      obtain ⟨hi, hj, he⟩ := weightedParticleSum_integral hν (continuous_meanCutoff n)
        (hasCompactSupport_meanCutoff n)
      have hfi : ∀ᵐ ω ∂ν.toMeasure, 0 ≤ weightedParticleSum (meanCutoff n) ω :=
        ae_of_all _ fun ω => tsum_nonneg (particleWeight_meanCutoff_nonneg n ω)
      have hgi : ∀ᵐ x ∂positiveLebesgue, 0 ≤ meanCutoff n x * inverseBesselKernel a x x :=
        ae_of_all _ fun x => mul_nonneg (meanCutoff_nonneg n x) (hK x)
      exact (ofReal_integral_eq_lintegral_ofReal hi hfi).symm.trans <|
        (congrArg ENNReal.ofReal he).trans (ofReal_integral_eq_lintegral_ofReal hj hgi)
    _ = ∫⁻ x, ⨆ n, g n x ∂positiveLebesgue := (lintegral_iSup hg hmg).symm
    _ = _ := lintegral_congr hsup

/-- The scalar Bessel integral needed in the proof of Proposition 2.5, expressed in
the native reciprocal coordinates. -/
def BesselKernelFirstMean : Prop :=
  ∀ a : ℝ, 0 < a →
    (∫⁻ x, ENNReal.ofReal (x.val / 2 * inverseBesselKernel a x x) ∂positiveLebesgue) =
      ENNReal.ofReal (1 / a)

theorem bessel_firstInverseMean_of_kernel (h : BesselKernelFirstMean) : BesselFirstInverseMean := by
  intro a ν ha hν
  rw [lintegral_bessel_firstPowerSum_eq_kernel a (by linarith) ν hν, h a ha]

end SymplecticOrthogonal
