module

public import SineBetaBKT.Statements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


 

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory Set Complex
open scoped BigOperators ENNReal Topology

noncomputable def circularAngleBox (N : ℕ) : Set (Fin N → ℝ) :=
  {θ | ∀ j, θ j ∈ Ico (-Real.pi) Real.pi}

noncomputable def circularClosedBox (N : ℕ) : Set (Fin N → ℝ) :=
  Set.pi univ (fun _ => Icc (-Real.pi) Real.pi)

noncomputable def unnormalizedCircularMeasure (N : ℕ) (β : ℝ) : Measure (Fin N → ℝ) :=
  ((volume : Measure (Fin N → ℝ)).restrict (circularAngleBox N)).withDensity
    (fun θ => ENNReal.ofReal (circularWeight β θ))

theorem circularWeight_nonneg {N : ℕ} (β : ℝ) (θ : Fin N → ℝ) : 0 ≤ circularWeight β θ := by
  unfold circularWeight
  exact Finset.prod_nonneg (fun j _ => Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg _) _))

theorem continuous_circularWeight {N : ℕ} {β : ℝ} (hβ : 0 < β) :
    Continuous (circularWeight (N := N) β) := by
  unfold circularWeight
  apply continuous_finsetProd
  intro j hj
  apply continuous_finsetProd
  intro k hk
  exact (Real.continuous_rpow_const hβ.le).comp (by fun_prop)

private theorem complex_exp_injective_unit_interval {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I)) : s = t := by
  have hexp : Complex.exp (((s - t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, he]
    exact div_self (Complex.exp_ne_zero _)
  have hcos : Real.cos (s - t) = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re, hexp]
    rfl
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  have heq := (Real.cos_eq_one_iff_of_lt_of_lt
    (show -(2 * Real.pi) < s - t by linarith [Real.pi_gt_three])
    (show s - t < 2 * Real.pi by linarith [Real.pi_gt_three])).mp hcos
  linarith

/-- Explicit distinct principal angles witnessing strictly positive density. -/
noncomputable def distinctCircularAngles (N : ℕ) (j : Fin N) : ℝ :=
  ((j.val : ℝ) + 1) / ((N : ℝ) + 1)

theorem distinctCircularAngles_mem {N : ℕ} (j : Fin N) :
    distinctCircularAngles N j ∈ Ioo (0 : ℝ) 1 := by
  unfold distinctCircularAngles
  constructor
  · positivity
  · apply (div_lt_one (by positivity : 0 < (N : ℝ) + 1)).mpr
    have h : (j.val : ℝ) < N := by exact_mod_cast j.isLt
    linarith

theorem distinctCircularAngles_injective (N : ℕ) : Function.Injective (distinctCircularAngles N) := by
  intro j k hjk
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  unfold distinctCircularAngles at hjk
  have hval : (j.val : ℝ) = k.val := by
    have h := (div_left_inj' hden).mp hjk
    linarith
  exact Fin.ext (by exact_mod_cast hval)

theorem circularWeight_distinctAngles_pos (N : ℕ) {β : ℝ} (_hβ : 0 < β) :
    0 < circularWeight β (distinctCircularAngles N) := by
  unfold circularWeight
  apply Finset.prod_pos
  intro j hj
  apply Finset.prod_pos
  intro k hk
  have hjk : j < k := (Finset.mem_filter.mp hk).2
  apply Real.rpow_pos_of_pos
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  intro he
  have hθ := complex_exp_injective_unit_interval
    (Ioo_subset_Icc_self (distinctCircularAngles_mem j))
    (Ioo_subset_Icc_self (distinctCircularAngles_mem k)) he
  exact (ne_of_lt hjk) (distinctCircularAngles_injective N hθ)

theorem circularAngleBox_subset_closed (N : ℕ) :
    circularAngleBox N ⊆ circularClosedBox N := by
  intro θ hθ j hj
  exact ⟨(hθ j).1, (hθ j).2.le⟩

theorem integrableOn_circularWeight_box (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (circularWeight β) (circularAngleBox N) := by
  have hcompact : IsCompact (circularClosedBox N) := isCompact_univ_pi (fun _ => isCompact_Icc)
  exact ((continuous_circularWeight hβ).continuousOn.integrableOn_compact hcompact).mono_set
    (circularAngleBox_subset_closed N)

/-- Compactness of the closed angle box gives a finite normalizing mass. -/
theorem unnormalizedCircularMeasure_mass_lt_top (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    unnormalizedCircularMeasure N β univ < ∞ := by
  rw [unnormalizedCircularMeasure, withDensity_apply _ MeasurableSet.univ]
  simpa only [Measure.restrict_univ] using (integrableOn_circularWeight_box N hβ).lintegral_lt_top

/-- A positive-volume open neighborhood of the explicit distinct angles gives
strict positivity of the normalizing mass, including at N=0. -/
theorem unnormalizedCircularMeasure_mass_pos (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < unnormalizedCircularMeasure N β univ := by
  let U : Set (Fin N → ℝ) :=
    {θ | ∀ j, θ j ∈ Ioo (-Real.pi) Real.pi} ∩ {θ | 0 < circularWeight β θ}
  have hopenbox : IsOpen {θ : Fin N → ℝ | ∀ j, θ j ∈ Ioo (-Real.pi) Real.pi} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_Ioo.preimage (continuous_apply j))
  have hopen : IsOpen U := hopenbox.inter (isOpen_lt continuous_const (continuous_circularWeight hβ))
  have hnonempty : U.Nonempty := by
    refine ⟨distinctCircularAngles N, ?_, circularWeight_distinctAngles_pos N hβ⟩
    intro j
    have h := distinctCircularAngles_mem j
    constructor <;> linarith [h.1, h.2, Real.pi_gt_three]
  have hsub : U ⊆ circularAngleBox N := by
    intro θ hθ j
    exact ⟨(hθ.1 j).1.le, (hθ.1 j).2⟩
  have hpos : 0 < ((volume : Measure (Fin N → ℝ)).restrict (circularAngleBox N)) U := by
    rw [Measure.restrict_apply hopen.measurableSet, inter_eq_left.mpr hsub]
    exact hopen.measure_pos volume hnonempty
  have hsupp : U ⊆ Function.support (fun θ : Fin N → ℝ => ENNReal.ofReal (circularWeight β θ)) := by
    intro θ hθ
    exact (ENNReal.ofReal_pos.mpr hθ.2).ne'
  rw [unnormalizedCircularMeasure, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  apply (lintegral_pos_iff_support
    (ENNReal.measurable_ofReal.comp (continuous_circularWeight hβ).measurable)).mpr
  exact hpos.trans_le (measure_mono hsupp)

 
theorem isProbabilityMeasure_circularAngleMeasure (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (circularAngleMeasure N β) := by
  have hpos := unnormalizedCircularMeasure_mass_pos N hβ
  have hfin := unnormalizedCircularMeasure_mass_lt_top N hβ
  change IsProbabilityMeasure ((unnormalizedCircularMeasure N β univ)⁻¹ • unnormalizedCircularMeasure N β)
  constructor
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]

/-- Normalization preserves absolute continuity with respect to labelled-angle volume. -/
theorem circularAngleMeasure_absolutelyContinuous (N : ℕ) (β : ℝ) :
    circularAngleMeasure N β ≪ (volume : Measure (Fin N → ℝ)) := by
  change (unnormalizedCircularMeasure N β univ)⁻¹ • unnormalizedCircularMeasure N β ≪ volume
  exact Measure.smul_absolutelyContinuous.trans
    ((withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))

private theorem circularWeight_eq_zero_of_ordered_eq
    {N : ℕ} {β : ℝ} (hβ : 0 < β) {θ : Fin N → ℝ} {j k : Fin N}
    (hjk : j < k) (hθ : θ j = θ k) : circularWeight β θ = 0 := by
  unfold circularWeight
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hjk⟩)
  simp only [hθ, sub_self, norm_zero, Real.zero_rpow hβ.ne']

/-- A nonzero Vandermonde weight forces distinct labelled angles. -/
theorem circularWeight_ne_zero_injective
    {N : ℕ} {β : ℝ} (hβ : 0 < β) {θ : Fin N → ℝ} (hw : circularWeight β θ ≠ 0) :
    Function.Injective θ := by
  intro j k hθ
  by_contra hjk
  rcases lt_or_gt_of_ne hjk with hjk | hkj
  · exact hw (circularWeight_eq_zero_of_ordered_eq hβ hjk hθ)
  · exact hw (circularWeight_eq_zero_of_ordered_eq hβ hkj hθ.symm)

/-- The normalized circular law almost surely has distinct labelled angles. -/
theorem circularAngleMeasure_ae_injective (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ θ ∂circularAngleMeasure N β, Function.Injective θ := by
  have hu : ∀ᵐ θ ∂unnormalizedCircularMeasure N β, Function.Injective θ := by
    unfold unnormalizedCircularMeasure
    apply (ae_withDensity_iff (ENNReal.measurable_ofReal.comp
      (continuous_circularWeight hβ).measurable)).mpr
    exact Filter.Eventually.of_forall (fun θ hθ =>
      circularWeight_ne_zero_injective hβ (fun hw => hθ (by simp [hw])))
  change ∀ᵐ θ ∂((unnormalizedCircularMeasure N β univ)⁻¹ • unnormalizedCircularMeasure N β), Function.Injective θ
  exact Measure.ae_smul_measure hu _

end SineBetaBKT
