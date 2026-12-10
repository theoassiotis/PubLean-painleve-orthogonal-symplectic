module

public import SymplecticOrthogonal.PowerSums

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The mixed-moment step of Proposition 2.1. The higher moment supplies
uniform integrability of the mixed power product on the finite row laws. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem momentWeight_nonneg {m : ℕ} {h : Fin m → ℝ} (hh : ∀ i, 0 ≤ h i) :
    0 ≤ momentWeight h :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hh i)

private theorem powerMoment_le_rpow {m : ℕ} {h : Fin m → ℝ} (hh : ∀ i, 0 ≤ h i)
    {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) {s : ℝ} (hs : 0 ≤ s)
    (hsup : ∀ i, v i ≤ s ^ (i.val + 1)) : powerMoment h v ≤ s ^ momentWeight h := by
  rw [powerMoment, momentWeight,
    Real.rpow_sum_of_nonneg hs (fun i _ => mul_nonneg (by positivity) (hh i))]
  refine Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hv i) _) fun i _ => ?_
  rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast_mul hs]
  exact Real.rpow_le_rpow (hv i) (hsup i) (hh i)

private def positivePowerMoment {m : ℕ} (h : Fin m → ℝ) (v : Fin m → ℝ) : ℝ :=
  powerMoment h (fun i => max (v i) 0)

private theorem positivePowerMoment_eq {m : ℕ} (h : Fin m → ℝ) (v : Fin m → ℝ)
    (hv : ∀ i, 0 ≤ v i) : positivePowerMoment h v = powerMoment h v := by
  simp [positivePowerMoment, hv]

private theorem positivePowerMoment_nonneg {m : ℕ} (h : Fin m → ℝ) (v : Fin m → ℝ) :
    0 ≤ positivePowerMoment h v := by
  unfold positivePowerMoment powerMoment
  exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (le_max_right (v i) 0) _

private theorem continuous_positivePowerMoment {m : ℕ} {h : Fin m → ℝ} (hh : ∀ i, 0 ≤ h i) :
    Continuous (positivePowerMoment h) := by
  unfold positivePowerMoment powerMoment
  apply continuous_finsetProd
  intro i _
  exact (Real.continuous_rpow_const (hh i)).comp ((continuous_apply i).max continuous_const)

private theorem rpow_le_one_add_rpow {s p q : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hpq : p ≤ q) : s ^ p ≤ 1 + s ^ q := by
  by_cases hs₁ : s ≤ 1
  · calc
      s ^ p ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow hs hs₁ hp
      _ ≤ 1 + s ^ q := by
        rw [Real.one_rpow]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hs _)
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hs₁) hpq).trans
      (le_add_of_nonneg_left zero_le_one)

private def continuousCap {Ω : Type*} [TopologicalSpace Ω] (f : Ω → ℝ)
    (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) (R : ℝ) (hR : 0 ≤ R) :
    BoundedContinuousFunction Ω ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (f x) R, hf.min continuous_const⟩ R (fun x y => by
      change dist (min (f x) R) (min (f y) R) ≤ R
      rw [Real.dist_eq, abs_le]
      have hx := le_min (hf₀ x) hR
      have hy := le_min (hf₀ y) hR
      constructor <;> linarith only [hx, hy, min_le_right (f x) R, min_le_right (f y) R])

private theorem cap_error_le {s q R : ℝ} (hs : 0 ≤ s) (hq : 1 < q)
    (hR : 0 < R) : s - min s R ≤ R ^ (1 - q) * s ^ q := by
  by_cases h : s ≤ R
  · rw [min_eq_left h, sub_self]
    positivity
  · have hlt : R < s := lt_of_not_ge h
    calc
      s - min s R ≤ s := sub_le_self _ (le_min hs hR.le)
      _ = s ^ (1 - q) * s ^ q := by
        rw [← Real.rpow_add (hR.trans hlt), sub_add_cancel, Real.rpow_one]
      _ ≤ R ^ (1 - q) * s ^ q := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR hlt.le (sub_nonpos.mpr hq.le)) (Real.rpow_nonneg hs _)

/-- The bounded continuous caps argument, with the higher moment bound
passed to the limit by Portmanteau. -/
theorem integrable_and_tendsto_integral_of_weak_rpow_bound
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {ρ : ℕ → ProbabilityMeasure Ω} {σ : ProbabilityMeasure Ω}
    (hweak : Tendsto ρ atTop (𝓝 σ)) {f : Ω → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 ≤ f x) {q K : ℝ} (hq : 1 < q)
    (hbound : ∀ n, (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂(ρ n).toMeasure) ≤ ENNReal.ofReal K) :
    (∀ n, Integrable f (ρ n).toMeasure) ∧ Integrable f σ.toMeasure ∧
      Tendsto (fun n => ∫ x, f x ∂(ρ n).toMeasure) atTop (𝓝 (∫ x, f x ∂σ.toMeasure)) := by
  have hq₀ : 0 ≤ q := (zero_le_one.trans hq.le)
  have hfc : Continuous (fun x => f x ^ q) := (Real.continuous_rpow_const hq₀).comp hf
  have hfq₀ (x : Ω) : 0 ≤ f x ^ q := Real.rpow_nonneg (hf₀ x) _
  have hσ : (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂σ.toMeasure) ≤ ENNReal.ofReal K := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hfc hfq₀ (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG)).trans ?_
    exact liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently
  have hI (τ : ProbabilityMeasure Ω)
      (hτ : (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂τ.toMeasure) ≤ ENNReal.ofReal K) :
      Integrable (fun x => f x ^ q) τ.toMeasure ∧ Integrable f τ.toMeasure := by
    have hi : Integrable (fun x => f x ^ q) τ.toMeasure :=
      (lintegral_ofReal_ne_top_iff_integrable hfc.aestronglyMeasurable
        (Eventually.of_forall hfq₀)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hτ)
    refine ⟨hi, ((integrable_const (1 : ℝ)).add hi).mono' hf.aestronglyMeasurable ?_⟩
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (hf₀ x)]
    simpa only [Pi.add_apply, Real.rpow_one] using rpow_le_one_add_rpow (hf₀ x) zero_le_one hq.le
  refine ⟨fun n => (hI (ρ n) (hbound n)).2, (hI σ hσ).2, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let M := max K 0
  have hsmall : Tendsto (fun R : ℝ => R ^ (1 - q) * M) atTop (𝓝 0) := by
    simpa only [neg_sub, zero_mul] using (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).mul_const M
  obtain ⟨R, hR, hsmallR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Metric.tendsto_nhds.mp hsmall (ε / 3) (by positivity))).exists
  let cap := continuousCap f hf hf₀ R hR.le
  have hnear (τ : ProbabilityMeasure Ω)
      (hτ : (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂τ.toMeasure) ≤ ENNReal.ofReal K) :
      dist (∫ x, f x ∂τ.toMeasure) (∫ x, cap x ∂τ.toMeasure) < ε / 3 := by
    obtain ⟨hIq, hIf⟩ := hI τ hτ
    have hIc : Integrable cap τ.toMeasure := cap.integrable τ.toMeasure
    have hcapLe : ∀ x, cap x ≤ f x := fun _ => min_le_left _ _
    have hqLe : (∫ x, f x ^ q ∂τ.toMeasure) ≤ M := by
      rw [← ofReal_integral_eq_lintegral_ofReal hIq (Eventually.of_forall hfq₀)] at hτ
      exact (ENNReal.ofReal_le_ofReal_iff (le_max_right K 0)).mp
        (hτ.trans (ENNReal.ofReal_le_ofReal (le_max_left K 0)))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (integral_mono hIc hIf hcapLe)),
      ← integral_sub hIf hIc]
    calc
      _ ≤ ∫ x, R ^ (1 - q) * f x ^ q ∂τ.toMeasure :=
        integral_mono (hIf.sub hIc) (hIq.const_mul _)
          (fun x => cap_error_le (hf₀ x) hq hR)
      _ ≤ R ^ (1 - q) * M := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hqLe (Real.rpow_nonneg hR.le _)
      _ < ε / 3 := by
        rw [Real.dist_eq, sub_zero] at hsmallR
        exact (le_abs_self _).trans_lt hsmallR
  filter_upwards [Metric.tendsto_nhds.mp
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak cap) (ε / 3)
      (by positivity)] with n hn
  have htri := dist_triangle4 (∫ x, f x ∂(ρ n).toMeasure) (∫ x, cap x ∂(ρ n).toMeasure)
    (∫ x, cap x ∂σ.toMeasure) (∫ x, f x ∂σ.toMeasure)
  rw [dist_comm (∫ x, cap x ∂σ.toMeasure)] at htri
  linarith only [htri, hnear (ρ n) (hbound n), hn, hnear σ hσ]


 
theorem powerSum_joint_moments
    {μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)} {ν : ProbabilityMeasure (ℕ → ℝ)}
    (hμν : PowerSumHypotheses μ ν) {m : ℕ}
    (hweak : Tendsto (fun N => (μ N).map (finitePowerVector m)) atTop
      (𝓝 (ν.map (infinitePowerVector m)))) {r : ℝ} (hr : 1 ≤ r)
    (hmom : HasUniformFirstPowerMoment μ r) {h : Fin m → ℝ} (hh : ∀ k, 0 ≤ h k)
    (hwr : momentWeight h < r) :
    (∀ N, Integrable (fun x => powerMoment h (finitePowerVector m x)) (μ N).toMeasure) ∧
      Integrable (fun x => powerMoment h (infinitePowerVector m x)) ν.toMeasure ∧
      Tendsto (fun N => ∫ x, powerMoment h (finitePowerVector m x) ∂(μ N).toMeasure)
        atTop (𝓝 (∫ x, powerMoment h (infinitePowerVector m x) ∂ν.toMeasure)) := by
  let f := positivePowerMoment h
  have hf : Continuous f := continuous_positivePowerMoment hh
  let q : ℝ := (r + 1) / (momentWeight h + 1)
  have hW₀ := momentWeight_nonneg hh
  have hW : 0 < momentWeight h + 1 := by positivity
  have hq : 1 < q := by
    exact (lt_div_iff₀ hW).mpr (by simpa only [one_mul] using add_lt_add_left hwr 1)
  have hqW : momentWeight h * q ≤ r := by
    have heq : q * (momentWeight h + 1) = r + 1 := div_mul_cancel₀ _ hW.ne'
    nlinarith only [heq, hq]
  obtain ⟨C, hC⟩ := hmom
  have hbound (N : ℕ) :
      (∫⁻ z, ENNReal.ofReal (f z ^ q) ∂((μ N).map (finitePowerVector m)).toMeasure) ≤
        ENNReal.ofReal (1 + (C : ℝ)) := by
    have hqmeas : Measurable (fun z => ENNReal.ofReal (f z ^ q)) :=
      ((Real.continuous_rpow_const (zero_le_one.trans hq.le)).comp hf).measurable.ennreal_ofReal
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hqmeas (measurable_finitePowerVector N m)]
    have hmeas : Measurable (fun x : Fin N → ℝ => finitePowerSum 1 x ^ r) :=
      (Real.continuous_rpow_const (zero_le_one.trans hr)).measurable.comp
        (measurable_finitePowerSum N 1)
    have hcalc (x : Fin N → ℝ) (hx : ∀ j, 0 < x j) :
        f (finitePowerVector m x) ^ q ≤ 1 + finitePowerSum 1 x ^ r := by
      have hx₀ (j : Fin N) : 0 ≤ x j := (hx j).le
      have hs := nonneg_finitePowerSum 1 x hx₀
      have hv (i : Fin m) : 0 ≤ finitePowerVector m x i := nonneg_finitePowerSum _ x hx₀
      calc
        f (finitePowerVector m x) ^ q ≤ (finitePowerSum 1 x ^ momentWeight h) ^ q := by
          refine Real.rpow_le_rpow (positivePowerMoment_nonneg _ _) ?_ (zero_le_one.trans hq.le)
          rw [show f (finitePowerVector m x) = powerMoment h (finitePowerVector m x) from
            positivePowerMoment_eq h _ hv]
          exact powerMoment_le_rpow hh hv hs (fun i => finitePowerSum_le_first_pow x hx i.val)
        _ = finitePowerSum 1 x ^ (momentWeight h * q) := (Real.rpow_mul hs _ _).symm
        _ ≤ 1 + finitePowerSum 1 x ^ r :=
          rpow_le_one_add_rpow hs (mul_nonneg hW₀ (zero_le_one.trans hq.le)) hqW
    calc
      _ ≤ ∫⁻ x, 1 + ENNReal.ofReal (finitePowerSum 1 x ^ r) ∂(μ N).toMeasure := by
        apply lintegral_mono_ae
        filter_upwards [hμν.1 N] with x hx
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (Real.rpow_nonneg (nonneg_finitePowerSum 1 x fun j => (hx.2 j).le) _)]
        exact ENNReal.ofReal_le_ofReal (hcalc x hx.2)
      _ ≤ 1 + (C : ℝ≥0∞) := by
        rw [lintegral_add_right _ hmeas.ennreal_ofReal, lintegral_const, measure_univ, mul_one]
        exact add_le_add_right (hC N) 1
      _ = _ := by simp [ENNReal.ofReal_add]
  obtain ⟨hfinite, hinfinite, hlimit⟩ :=
    integrable_and_tendsto_integral_of_weak_rpow_bound hweak hf (positivePowerMoment_nonneg h)
      hq hbound
  have hfinite_ae (N : ℕ) :
      (fun x => f (finitePowerVector m x)) =ᵐ[(μ N).toMeasure]
        fun x => powerMoment h (finitePowerVector m x) := by
    filter_upwards [hμν.1 N] with x hx
    exact positivePowerMoment_eq h _ fun i => nonneg_finitePowerSum _ x fun j => (hx.2 j).le
  have hinfinite_eq (x : ℕ → ℝ) :
      f (infinitePowerVector m x) = powerMoment h (infinitePowerVector m x) :=
    positivePowerMoment_eq h _ fun _ => ENNReal.toReal_nonneg
  refine ⟨fun N => ?_, ?_, ?_⟩
  · simp only [ProbabilityMeasure.toMeasure_map] at hfinite
    exact ((hfinite N).comp_measurable (measurable_finitePowerVector N m)).congr (hfinite_ae N)
  · rw [ProbabilityMeasure.toMeasure_map] at hinfinite
    exact (hinfinite.comp_measurable (measurable_infinitePowerVector m)).congr
      (Eventually.of_forall hinfinite_eq)
  · simp only [ProbabilityMeasure.toMeasure_map] at hlimit
    simp_rw [integral_map (measurable_finitePowerVector _ m).aemeasurable hf.aestronglyMeasurable,
      integral_map (measurable_infinitePowerVector m).aemeasurable hf.aestronglyMeasurable] at hlimit
    have hefin (N : ℕ) := integral_congr_ae (hfinite_ae N)
    have heinf := integral_congr_ae (μ := ν.toMeasure) (Eventually.of_forall hinfinite_eq)
    simp_rw [hefin, heinf] at hlimit
    exact hlimit

end SymplecticOrthogonal
