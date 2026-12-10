module

public import SymplecticOrthogonal.BesselScale
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Pi

/-! Measure-theoretic adapters for the application of Proposition 2.1 in Proposition 2.5. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private def scaleJacobi (N : ℕ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun j => (N : ℝ) ^ 2 * x j

private theorem measurable_scaleJacobi (N : ℕ) : Measurable (scaleJacobi N) := by
  exact Measurable.of_eval fun j => (measurable_pi_apply j).const_mul _

private theorem measurable_powerMoment {m : ℕ} (h : Fin m → ℝ) :
    Measurable (powerMoment h) := by
  exact Finset.measurable_prod _ fun j _ => (measurable_pi_apply j).pow_const (h j)

private theorem measurableSet_strict_positive (ι : Type*) [Countable ι] [Preorder ι] :
    MeasurableSet {x : ι → ℝ | StrictMono x ∧ ∀ j, 0 < x j} := by
  change MeasurableSet ({x : ι → ℝ | StrictMono x} ∩ {x : ι → ℝ | ∀ j, 0 < x j})
  apply MeasurableSet.inter
  · rw [show {x : ι → ℝ | StrictMono x} =
        ⋂ (i : ι) (j : ι) (_ : i < j), {x | x i < x j} by
        ext x
        simp only [StrictMono, mem_ofPred_eq, mem_iInter]]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · rw [show {x : ι → ℝ | ∀ j, 0 < x j} = ⋂ j : ι, {x | 0 < x j} by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)

theorem measurableSet_jacobiChamber (N : ℕ) : MeasurableSet (jacobiChamber N) := by
  change MeasurableSet ({x : Fin N → ℝ | Monotone x} ∩
    {x : Fin N → ℝ | ∀ j, x j ∈ Ioo (0 : ℝ) 1})
  apply MeasurableSet.inter
  · exact isClosed_monotone.measurableSet
  · rw [show {x : Fin N → ℝ | ∀ j, x j ∈ Ioo (0 : ℝ) 1} =
        ⋂ j : Fin N, {x | x j ∈ Ioo (0 : ℝ) 1} by
        ext x
        simp only [mem_ofPred_eq, mem_iInter]]
    exact MeasurableSet.iInter fun j => measurableSet_Ioo.preimage (measurable_pi_apply j)

def jacobiWeight (a b : ℝ) (x : ℝ) : ℝ :=
  Real.rpow x a * Real.rpow (1 - x) b

def realJacobiDensity (N : ℕ) (a b : ℝ) (x : Fin N → ℝ) : ℝ :=
  InverseWishart.vandermonde x ^ 2 * ∏ j, jacobiWeight a b (x j)

private def jacobiDensity (N : ℕ) (a b : ℝ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (realJacobiDensity N a b x)

theorem measurable_realJacobiDensity (N : ℕ) (a b : ℝ) :
    Measurable (realJacobiDensity N a b) := by
  have hv : Measurable (@InverseWishart.vandermonde N) := by
    unfold InverseWishart.vandermonde
    fun_prop
  exact (hv.pow_const 2).mul (Finset.measurable_prod _ fun j _ =>
    ((measurable_pi_apply j).pow_const a).mul
      ((measurable_const.sub (measurable_pi_apply j)).pow_const b))

private theorem measurable_jacobiDensity (N : ℕ) (a b : ℝ) :
    Measurable (jacobiDensity N a b) :=
  (measurable_realJacobiDensity N a b).ennreal_ofReal

theorem jacobiWeight_pos {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < jacobiWeight a b x :=
  mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)

theorem integrableOn_jacobiWeight {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntegrableOn (jacobiWeight a b) (Ioo (0 : ℝ) 1) := by
  have h := Complex.betaIntegral_convergent (u := (a : ℂ) + 1) (v := (b : ℂ) + 1)
    (by simp; linarith) (by simp; linarith)
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h.norm
  apply (hint.mono_set Ioo_subset_Ioc_self).congr_fun _ measurableSet_Ioo
  intro x hx
  dsimp only
  have hx' : 0 < 1 - x := sub_pos.mpr hx.2
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
    Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp [jacobiWeight]

theorem vandermonde_sq_le_one_of_mem_jacobiBox {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) : InverseWishart.vandermonde x ^ 2 ≤ 1 := by
  have hv : |InverseWishart.vandermonde x| ≤ 1 := by
    rw [InverseWishart.vandermonde, Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro p _
    exact abs_le.mpr ⟨by linarith [(hx p.1).1, (hx p.2).2],
      by linarith [(hx p.1).2, (hx p.2).1]⟩
  exact (sq_le_one_iff_abs_le_one _).mpr hv

theorem integrableOn_prod_jacobiWeight {N : ℕ} (a b : Fin N → ℝ)
    (ha : ∀ j, -1 < a j) (hb : ∀ j, -1 < b j) :
    IntegrableOn (fun x : Fin N → ℝ => ∏ j, jacobiWeight (a j) (b j) (x j))
      (univ.pi fun _ => Ioo (0 : ℝ) 1) := by
  change Integrable _ (volume.restrict (univ.pi fun _ => Ioo (0 : ℝ) 1))
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun j => integrableOn_jacobiWeight (ha j) (hb j)

theorem realJacobiDensity_nonneg_of_mem {N : ℕ} {a b : ℝ} {x : Fin N → ℝ}
    (hx : x ∈ jacobiChamber N) : 0 ≤ realJacobiDensity N a b x :=
  mul_nonneg (sq_nonneg _) <| Finset.prod_nonneg fun j _ => (jacobiWeight_pos (hx.2 j)).le

theorem integrableOn_realJacobiDensity (N : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) : IntegrableOn (realJacobiDensity N a b) (jacobiChamber N) := by
  let box : Set (Fin N → ℝ) := univ.pi fun _ => Ioo (0 : ℝ) 1
  have hsubset : jacobiChamber N ⊆ box := fun _ hx j _ => hx.2 j
  have hprod : IntegrableOn (fun x : Fin N → ℝ => ∏ j, jacobiWeight a b (x j)) box :=
    integrableOn_prod_jacobiWeight (fun _ => a) (fun _ => b) (fun _ => ha) (fun _ => hb)
  apply (hprod.mono_set hsubset).mono' (measurable_realJacobiDensity N a b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)] with x hx
  have hw : 0 ≤ ∏ j, jacobiWeight a b (x j) :=
    Finset.prod_nonneg fun j _ => (jacobiWeight_pos (hx.2 j)).le
  rw [realJacobiDensity, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw)]
  exact mul_le_of_le_one_left hw (vandermonde_sq_le_one_of_mem_jacobiBox hx.2)

private def strictJacobiChamber (N : ℕ) : Set (Fin N → ℝ) :=
  {x | StrictMono x ∧ ∀ j, x j ∈ Ioo (0 : ℝ) 1}

private theorem isOpen_strictJacobiChamber (N : ℕ) : IsOpen (strictJacobiChamber N) := by
  change IsOpen ({x : Fin N → ℝ | StrictMono x} ∩
    {x : Fin N → ℝ | ∀ j, x j ∈ Ioo (0 : ℝ) 1})
  apply IsOpen.inter
  · rw [show {x : Fin N → ℝ | StrictMono x} =
        ⋂ (i : Fin N) (j : Fin N) (_ : i < j), {x | x i < x j} by
        ext x
        simp only [StrictMono, mem_ofPred_eq, mem_iInter]]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  · rw [show {x : Fin N → ℝ | ∀ j, x j ∈ Ioo (0 : ℝ) 1} =
        ⋂ j : Fin N, {x | x j ∈ Ioo (0 : ℝ) 1} by
        ext x
        simp only [mem_ofPred_eq, mem_iInter]]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)

private theorem strictJacobiChamber_nonempty (N : ℕ) : (strictJacobiChamber N).Nonempty := by
  refine ⟨fun j => ((j.val : ℝ) + 1) / ((N : ℝ) + 1), ?_, ?_⟩
  · intro i j hij
    have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · intro j
    have hj : (j.val : ℝ) < N := by exact_mod_cast j.isLt
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem jacobiDensity_pos_of_mem_strict {N : ℕ} {a b : ℝ} {x : Fin N → ℝ}
    (hx : x ∈ strictJacobiChamber N) : 0 < jacobiDensity N a b x := by
  have hv : InverseWishart.vandermonde x ≠ 0 := by
    rw [InverseWishart.vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact sub_ne_zero.mpr (hx.1 hp').ne
  exact ENNReal.ofReal_pos.mpr <|
    mul_pos (sq_pos_of_ne_zero hv) (Finset.prod_pos fun j _ => jacobiWeight_pos (hx.2 j))

/-- The normalized Jacobi density is a probability measure for `a,b > -1`. -/
theorem jacobi_isProbability : JacobiIsProbability := by
  intro N a b ha hb
  let raw := (volume.restrict (jacobiChamber N)).withDensity (jacobiDensity N a b)
  have hraw : raw univ = ∫⁻ x in jacobiChamber N, jacobiDensity N a b x := by
    simp [raw, withDensity_apply _ MeasurableSet.univ]
  have hpos : 0 < raw univ := by
    rw [hraw, setLIntegral_pos_iff (measurable_jacobiDensity N a b)]
    apply (isOpen_strictJacobiChamber N).measure_pos volume
      (strictJacobiChamber_nonempty N) |>.trans_le
    exact measure_mono (fun _ hx => ⟨(jacobiDensity_pos_of_mem_strict hx).ne', hx.1.monotone, hx.2⟩)
  have hfin : raw univ < ∞ := by
    rw [hraw]
    change (∫⁻ x in jacobiChamber N, ENNReal.ofReal (realJacobiDensity N a b x)) < ∞
    have hnn : ∀ᵐ x ∂volume.restrict (jacobiChamber N), 0 ≤ realJacobiDensity N a b x :=
      (ae_restrict_mem (measurableSet_jacobiChamber N)).mono fun _ =>
        realJacobiDensity_nonneg_of_mem
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_realJacobiDensity N ha hb) hnn]
    exact ENNReal.ofReal_lt_top
  constructor
  change InverseWishart.normalize raw univ = 1
  rw [InverseWishart.normalize, Measure.smul_apply]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne

/-- The Jacobi law is supported on strictly increasing rows in the open interval. -/
theorem ae_jacobiLaw_strictMono_pos (N : ℕ) (a b : ℝ) :
    ∀ᵐ x ∂jacobiLaw N a b, StrictMono x ∧ ∀ j, 0 < x j := by
  change ∀ᵐ x ∂InverseWishart.normalize ((volume.restrict (jacobiChamber N)).withDensity
    (jacobiDensity N a b)), _
  unfold InverseWishart.normalize
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (measurable_jacobiDensity N a b)).2
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)] with x hx hnonzero
  refine ⟨?_, fun j => (hx.2 j).1⟩
  intro i j hij
  refine lt_of_le_of_ne (hx.1 hij.le) ?_
  intro heq
  have hmem : (i, j) ∈ InverseWishart.indexPairs N := by
    simp [InverseWishart.indexPairs, hij]
  have hv : InverseWishart.vandermonde x = 0 :=
    Finset.prod_eq_zero hmem (sub_eq_zero.mpr heq)
  exact hnonzero (by simp [jacobiDensity, realJacobiDensity, hv])

private theorem scaleJacobi_strict_positive {N : ℕ} {x : Fin N → ℝ}
    (hx : StrictMono x ∧ ∀ j, 0 < x j) :
    StrictMono (scaleJacobi N x) ∧ ∀ j, 0 < scaleJacobi N x j := by
  constructor
  · intro i j hij
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    exact mul_lt_mul_of_pos_left (hx.1 hij) (sq_pos_of_pos hN)
  · intro i
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    exact mul_pos (sq_pos_of_pos hN) (hx.2 i)

private theorem scaledJacobiPowerSum_one_nonneg {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ j, 0 < x j) : 0 ≤ scaledJacobiPowerSum 1 x := by
  rw [scaledJacobiPowerSum_eq]
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun j _ => pow_nonneg (inv_nonneg.mpr (hx j).le) _

private theorem jacobi_firstMean_limit (hmean : JacobiFirstInverseMean) {a b : ℝ}
    (ha : 0 < a) (hb : -1 < b) :
    Tendsto (fun N => ∫⁻ x, ENNReal.ofReal (scaledJacobiPowerSum 1 x) ∂jacobiLaw N a b)
      atTop (𝓝 (ENNReal.ofReal (1 / a))) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT : Tendsto (fun N : ℕ => (1 + (a + b) / (N : ℝ)) / a) atTop
      (𝓝 (1 / a)) := by
    simpa only [add_zero] using ((hN.const_div_atTop (a + b)).const_add 1).div_const a
  refine (ENNReal.tendsto_ofReal hT).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hfi : Integrable (scaledJacobiPowerSum (N := N) 1) (jacobiLaw N a b) := by
    change Integrable (fun x => scaledJacobiPowerSum 1 x) (jacobiLaw N a b)
    simpa only [scaledJacobiPowerSum_eq] using
      ((hmean N a b ha hb).1).div_const ((N : ℝ) ^ (2 * 1 : ℕ))
  have hnonneg : ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ scaledJacobiPowerSum 1 x :=
    (ae_jacobiLaw_strictMono_pos N a b).mono fun _ hx => scaledJacobiPowerSum_one_nonneg hx.2
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnonneg]
  simp_rw [scaledJacobiPowerSum_eq, integral_div, (hmean N a b ha hb).2]
  congr 1
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

/-- A real exponent below `a+1` suffices for the moment cutoff. The support
of the Bessel row is the only ordered-law input to this argument. -/
theorem jacobi_powerSumConvergence_of_inputs_with_support (hprop : Proposition2_1)
    (hedge : JacobiOrderedHardEdge) (hmean : JacobiFirstInverseMean)
    (huniform : JacobiUniformInverseMean)
    (hsupport : ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega), 0 < a → IsBesselLaw a ν →
      ∀ᵐ ω ∂ν.toMeasure, StrictMono (besselPoint ω) ∧ ∀ j, 0 < besselPoint ω j)
    (hbesselMean : BesselFirstInverseMean) :
    ∀ (a b : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
      0 < a → -1 < b → IsBesselLaw a ν →
      ∀ (m : ℕ),
        (∀ f : BoundedContinuousFunction (Fin m → ℝ) ℝ,
          Tendsto (fun N : ℕ => ∫ x, f (fun k => scaledJacobiPowerSum (k.val + 1) x)
            ∂jacobiLaw N a b) atTop (𝓝 (∫ ω, f (fun k => besselPowerSum (k.val + 1) ω)
              ∂ν.toMeasure))) ∧
        ∀ h : Fin m → ℝ, (∀ k, 0 ≤ h k) → momentWeight h < a + 1 →
          (∀ N : ℕ, Integrable (fun x => powerMoment h (fun k =>
            scaledJacobiPowerSum (k.val + 1) x)) (jacobiLaw N a b)) ∧
          Integrable (fun ω => powerMoment h (fun k => besselPowerSum (k.val + 1) ω))
            ν.toMeasure ∧
          Tendsto (fun N : ℕ => ∫ x, powerMoment h (fun k =>
            scaledJacobiPowerSum (k.val + 1) x) ∂jacobiLaw N a b) atTop
            (𝓝 (∫ ω, powerMoment h (fun k => besselPowerSum (k.val + 1) ω) ∂ν.toMeasure)) := by
  intro a b ν ha hb hν
  let μ (N : ℕ) : ProbabilityMeasure (Fin N → ℝ) :=
    ProbabilityMeasure.map (⟨jacobiLaw N a b, jacobi_isProbability N a b (by linarith) hb⟩ :
      ProbabilityMeasure (Fin N → ℝ)) (scaleJacobi N)
  let ν' : ProbabilityMeasure (ℕ → ℝ) := ν.map besselPoint
  have hμmap (N : ℕ) : (μ N).toMeasure = (jacobiLaw N a b).map (scaleJacobi N) := rfl
  have hνmap : ν'.toMeasure = ν.toMeasure.map besselPoint := rfl
  have hμae (N : ℕ) : ∀ᵐ x ∂(μ N).toMeasure, StrictMono x ∧ ∀ j, 0 < x j := by
    rw [hμmap, ae_map_iff (measurable_scaleJacobi N).aemeasurable
      (measurableSet_strict_positive (Fin N))]
    exact (ae_jacobiLaw_strictMono_pos N a b).mono fun _ => scaleJacobi_strict_positive
  have hνae : ∀ᵐ x ∂ν'.toMeasure, StrictMono x ∧ ∀ j, 0 < x j := by
    rw [hνmap, ae_map_iff measurable_besselPoint.aemeasurable (measurableSet_strict_positive ℕ)]
    exact hsupport a ν ha hν
  have hc l : Tendsto (fun N => (μ N).map (finitePrefix l)) atTop
      (𝓝 (ν'.map (infinitePrefix l))) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hfi (N : ℕ) : Measurable (fun x : Fin N → ℝ => f (finitePrefix l x)) :=
      f.continuous.measurable.comp (measurable_finitePrefix N l)
    have hff : Measurable (fun x : ℕ → ℝ => f (infinitePrefix l x)) :=
      f.continuous.measurable.comp (measurable_infinitePrefix l)
    simp_rw [ProbabilityMeasure.toMeasure_map]
    simp_rw [integral_map (measurable_finitePrefix _ _).aemeasurable
      f.continuous.measurable.aestronglyMeasurable,
      integral_map (measurable_infinitePrefix _).aemeasurable
        f.continuous.measurable.aestronglyMeasurable, hμmap, hνmap,
      integral_map (measurable_scaleJacobi _).aemeasurable (hfi _).aestronglyMeasurable,
      integral_map measurable_besselPoint.aemeasurable hff.aestronglyMeasurable]
    exact hedge a b ν ha hb hν l f
  have hbmean : (∫⁻ x, infinitePowerSumENNReal 1 x ∂ν'.toMeasure) =
      ENNReal.ofReal (1 / a) := by
    rw [hνmap, lintegral_map (measurable_infinitePowerSumENNReal 1) measurable_besselPoint]
    exact hbesselMean a ν ha hν
  have hfiniteMean : Tendsto
      (fun N => ∫⁻ x, ENNReal.ofReal (finitePowerSum 1 x) ∂(μ N).toMeasure)
      atTop (𝓝 (∫⁻ x, infinitePowerSumENNReal 1 x ∂ν'.toMeasure)) := by
    simp_rw [hbmean, hμmap, lintegral_map (measurable_finitePowerSum _ 1).ennreal_ofReal
      (measurable_scaleJacobi _)]
    exact jacobi_firstMean_limit hmean ha hb
  obtain ⟨_, hlaw, hmom⟩ := hprop μ ν' ⟨hμae, hνae, hc,
    by rw [hbmean]; exact ENNReal.ofReal_lt_top, hfiniteMean⟩
  intro m
  constructor
  · intro f
    have hfi (N : ℕ) : Measurable (fun x : Fin N → ℝ => f (finitePowerVector m x)) :=
      f.continuous.measurable.comp (measurable_finitePowerVector N m)
    have hff : Measurable (fun x : ℕ → ℝ => f (infinitePowerVector m x)) :=
      f.continuous.measurable.comp (measurable_infinitePowerVector m)
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hlaw m)) f
    simp_rw [ProbabilityMeasure.toMeasure_map] at ht
    simp_rw [integral_map (measurable_finitePowerVector _ _).aemeasurable
      f.continuous.measurable.aestronglyMeasurable,
      integral_map (measurable_infinitePowerVector _).aemeasurable
        f.continuous.measurable.aestronglyMeasurable, hμmap, hνmap,
      integral_map (measurable_scaleJacobi _).aemeasurable (hfi _).aestronglyMeasurable,
      integral_map measurable_besselPoint.aemeasurable hff.aestronglyMeasurable] at ht
    exact ht
  · intro h hh hW
    obtain ⟨r, hr, hra⟩ := exists_between (max_lt (show (1 : ℝ) < a + 1 by linarith) hW)
    have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr.le
    have hWr : momentWeight h < r := (le_max_right _ _).trans_lt hr
    have hu : HasUniformFirstPowerMoment μ r := by
      obtain ⟨C, hC⟩ := huniform a b r ha hb hr₁ hra
      refine ⟨C, fun N => ?_⟩
      have hmeas : Measurable (fun x : Fin N → ℝ =>
          ENNReal.ofReal (Real.rpow (finitePowerSum 1 x) (r : ℝ))) :=
        ((measurable_finitePowerSum N 1).pow_const (r : ℝ)).ennreal_ofReal
      rw [hμmap, lintegral_map hmeas (measurable_scaleJacobi N)]
      exact hC N
    obtain ⟨hfin, hinf, hlim⟩ := hmom r hr₁ hu m h hh hWr
    have hfmeas (N : ℕ) :
        Measurable (fun x : Fin N → ℝ => powerMoment h (finitePowerVector m x)) :=
      (measurable_powerMoment h).comp (measurable_finitePowerVector N m)
    have himeas : Measurable (fun x : ℕ → ℝ => powerMoment h (infinitePowerVector m x)) :=
      (measurable_powerMoment h).comp (measurable_infinitePowerVector m)
    refine ⟨fun N => ?_, ?_, ?_⟩
    · have hfinN := hfin N
      rw [hμmap, integrable_map_measure (hfmeas N).aestronglyMeasurable
        (measurable_scaleJacobi N).aemeasurable] at hfinN
      exact hfinN
    · rw [hνmap, integrable_map_measure himeas.aestronglyMeasurable
        measurable_besselPoint.aemeasurable] at hinf
      exact hinf
    · simp_rw [hμmap, hνmap,
        integral_map (measurable_scaleJacobi _).aemeasurable (hfmeas _).aestronglyMeasurable,
        integral_map measurable_besselPoint.aemeasurable himeas.aestronglyMeasurable] at hlim
      exact hlim

/-- Proposition 2.5 in the stated integer-exponent cutoff convention. -/
theorem proposition2_5_of_inputs_with_support (hprop : Proposition2_1)
    (hedge : JacobiOrderedHardEdge) (hmean : JacobiFirstInverseMean)
    (huniform : JacobiUniformInverseMean)
    (hsupport : ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega), 0 < a → IsBesselLaw a ν →
      ∀ᵐ ω ∂ν.toMeasure, StrictMono (besselPoint ω) ∧ ∀ j, 0 < besselPoint ω j)
    (hbesselMean : BesselFirstInverseMean) : Proposition2_5 := by
  intro a b ν ha hb hν m
  obtain ⟨hlaw, hmom⟩ := jacobi_powerSumConvergence_of_inputs_with_support
    hprop hedge hmean huniform hsupport hbesselMean a b ν ha hb hν m
  exact ⟨hlaw, fun h hh ⟨_, hWr, hra⟩ => hmom h hh (hWr.trans hra)⟩

/-- Proposition 2.5 follows from Proposition 2.1 and the named hard-edge,
ordered-law, and moment inputs. -/
theorem proposition2_5_of_inputs (hprop : Proposition2_1)
    (hedge : JacobiOrderedHardEdge) (hmean : JacobiFirstInverseMean)
    (huniform : JacobiUniformInverseMean) (hordered : BesselOrderedLaw)
    (hbesselMean : BesselFirstInverseMean) : Proposition2_5 :=
  proposition2_5_of_inputs_with_support hprop hedge hmean huniform
    (fun a ν ha hν => (hordered a ν (by linarith) hν).1.mono fun _ hx => ⟨hx.1, hx.2.1⟩)
    hbesselMean

end SymplecticOrthogonal
