module

public import SineBetaBKT.PhaseOccupation
public import SineBetaBKT.ExponentialMartingaleTail
public import SineBetaBKT.OccupationInverseMoments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Assembly of the source small-ball bound (11), keeping the exponential-process
input explicit. Time t∈[0,1] represents the translated final interval u=t−1. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- The exact small-ball constant in (11) follows from (207) and the exponential
maximum inequality. The small-ball estimate itself is not a hypothesis. -/
theorem hasUniformOccupationSmallBall_of_driver_bound
    {Ω ι : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : ι → Ω → ℝ} {M Q : ι → ℝ → Ω → ℝ} {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hI0 : ∀ i ω, 0 ≤ I i ω)
    (hdriver : ∀ i, ∀ᵐ ω ∂μ, d ≤ 2 * I i ω + a * Real.sqrt (2 * I i ω) + unitIntervalMaximumAbs (M i) ω)
    (hbracket : ∀ i, ∀ᵐ ω ∂μ, Q i 1 ω = 2 * I i ω)
    (hM : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun t => M i t ω) (Icc 0 1))
    (hQ : ∀ i, ∀ᵐ ω ∂μ, MonotoneOn (fun t => Q i t ω) (Icc 0 1))
    (hexp : ∀ i, HasDyadicExponentialInput μ (M i) (Q i)) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ HasUniformOccupationSmallBall μ I (d ^ 2 / 16) ε0 := by
  obtain ⟨ε0, hε0, hsmall⟩ := small_occupation_implies_large_driver ha hd
  refine ⟨ε0, hε0, ?_⟩
  intro i ε hε hεle
  have hsub : {ω | I i ω ≤ ε} ≤ᵐ[μ]
      {ω | d / 2 ≤ unitIntervalMaximumAbs (M i) ω ∧ Q i 1 ω ≤ 2 * ε} := by
    filter_upwards [hdriver i, hbracket i] with ω hdω hQω
    intro hω
    change I i ω ≤ ε at hω
    have h := hsmall (I i ω) (unitIntervalMaximumAbs (M i) ω) (Q i 1 ω)
      (hI0 i ω) (hω.trans hεle) hdω hQω
    exact ⟨h.1, by rw [hQω]; linarith⟩
  have hmax := exponential_continuous_supremum (show 0 < d / 2 by positivity)
    (show 0 < 2 * ε by positivity) (hM i) (hQ i) (hexp i)
  apply (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
  apply hmax.trans_eq
  congr 2
  field_simp
  ring

/-- The deterministic occupation theorem chooses a uniform d>0, while the
pathwise comparison and exponential-process premises yield equation (11). -/
theorem exists_phaseOccupation_smallBall
    {Ω ι : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : ι → Ω → ℝ} {M Q : ι → ℝ → Ω → ℝ} {a : ℝ}
    (ha : 0 < a) (x θ : ι → ℝ) (hx : ∀ i, 1 ≤ x i)
    (hI0 : ∀ i ω, 0 ≤ I i ω)
    (hcomparison : ∀ i, ∀ᵐ ω ∂μ, phaseOccupation a (x i) (θ i) ≤
      2 * I i ω + a * Real.sqrt (2 * I i ω) + unitIntervalMaximumAbs (M i) ω)
    (hbracket : ∀ i, ∀ᵐ ω ∂μ, Q i 1 ω = 2 * I i ω)
    (hM : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun t => M i t ω) (Icc 0 1))
    (hQ : ∀ i, ∀ᵐ ω ∂μ, MonotoneOn (fun t => Q i t ω) (Icc 0 1))
    (hexp : ∀ i, HasDyadicExponentialInput μ (M i) (Q i)) :
    ∃ d ε0 : ℝ, 0 < d ∧ 0 < ε0 ∧ HasUniformOccupationSmallBall μ I (d ^ 2 / 16) ε0 := by
  obtain ⟨d, hd, hlower⟩ := exists_uniform_phaseOccupation_lower_bound ha
  obtain ⟨ε0, hε0, hsmall⟩ := hasUniformOccupationSmallBall_of_driver_bound ha hd hI0
    (fun i => (hcomparison i).mono (fun _ h => (hlower (x i) (hx i) (θ i)).trans h)) hbracket hM hQ hexp
  exact ⟨d, ε0, hd, hε0, hsmall⟩

noncomputable def pathOccupation (α : ℝ → ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..0, 1 - Real.cos (α u)

theorem pathOccupation_nonneg (α : ℝ → ℝ) : 0 ≤ pathOccupation α := by
  apply intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 0)
  intro u hu
  exact sub_nonneg.mpr (Real.cos_le_one _)

private theorem sq_integral_le_integral_sq_unit
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 0)) :
    (∫ u in (-1 : ℝ)..0, f u) ^ 2 ≤ ∫ u in (-1 : ℝ)..0, f u ^ 2 := by
  let L : ℝ := ∫ u in (-1 : ℝ)..0, f u
  have hi := hf.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 0)
  have hi2 : IntervalIntegrable (fun u => f u ^ 2) volume (-1) 0 :=
    (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 0)
  have hvar : 0 ≤ ∫ u in (-1 : ℝ)..0, (f u - L) ^ 2 := by
    exact intervalIntegral.integral_nonneg (by norm_num) (fun u _ => sq_nonneg _)
  have heq : (∫ u in (-1 : ℝ)..0, (f u - L) ^ 2) =
      (∫ u in (-1 : ℝ)..0, f u ^ 2) - 2 * L * L + L ^ 2 := by
    have hfun : (fun u : ℝ => (f u - L) ^ 2) = (fun u => f u ^ 2 - (2 * L) * f u + L ^ 2) := by
      ext u
      ring
    rw [hfun, intervalIntegral.integral_add
      (f := fun u => f u ^ 2 - (2 * L) * f u) (g := fun _ => L ^ 2)
      (hi2.sub (hi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun u => f u ^ 2) (g := fun u => (2 * L) * f u)
      hi2 (hi.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    norm_num [L]
  rw [heq] at hvar
  change L ^ 2 ≤ _
  nlinarith

/-- Cauchy–Schwarz and sin²≤2(1−cos), on the unit-length final interval. -/
theorem integral_abs_sin_le_sqrt_occupation
    {α : ℝ → ℝ} (hα : ContinuousOn α (Icc (-1 : ℝ) 0)) :
    (∫ u in (-1 : ℝ)..0, |Real.sin (α u)|) ≤ Real.sqrt (2 * pathOccupation α) := by
  have hs : ContinuousOn (fun u => |Real.sin (α u)|) (Icc (-1 : ℝ) 0) :=
    (Real.continuous_sin.comp_continuousOn hα).norm
  have hcs := sq_integral_le_integral_sq_unit hs
  have hoc : ContinuousOn (fun u => 2 * (1 - Real.cos (α u))) (Icc (-1 : ℝ) 0) := by
    exact continuousOn_const.mul (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hα))
  have hpoint (u : ℝ) : |Real.sin (α u)| ^ 2 ≤ 2 * (1 - Real.cos (α u)) := by
    rw [sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (α u), sq_nonneg (Real.cos (α u) - 1)]
  have hi := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
    ((hs.pow 2).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    (hoc.intervalIntegrable_of_Icc (μ := volume) (by norm_num)) (fun u _ => hpoint u)
  rw [intervalIntegral.integral_const_mul] at hi
  change (∫ u in (-1 : ℝ)..0, |Real.sin (α u)| ^ 2) ≤ 2 * pathOccupation α at hi
  have hroot := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pathOccupation_nonneg α))
  have hL : 0 ≤ ∫ u in (-1 : ℝ)..0, |Real.sin (α u)| :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => abs_nonneg _)
  nlinarith [Real.sqrt_nonneg (2 * pathOccupation α)]

/-- The one-Lipschitz bound for 1−cos turns uniform phase deviation into occupation comparison. -/
theorem phaseOccupation_le_of_deviation
    {a x θ D : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Icc (-1 : ℝ) 0))
    (hdev : ∀ u ∈ Icc (-1 : ℝ) 0, |α u - deterministicPhase a x θ u| ≤ D) :
    phaseOccupation a x θ ≤ pathOccupation α + D := by
  have hp : ContinuousOn (fun u => Real.cos (deterministicPhase a x θ u)) (Icc (-1 : ℝ) 0) :=
    (Real.continuous_cos.comp (continuous_deterministicPhase a x θ)).continuousOn
  have hαcos : ContinuousOn (fun u => Real.cos (α u)) (Icc (-1 : ℝ) 0) :=
    Real.continuous_cos.comp_continuousOn hα
  have hbound (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) :
      1 - Real.cos (deterministicPhase a x θ u) ≤ 1 - Real.cos (α u) + D := by
    have h := (Real.abs_cos_sub_cos_le (α u) (deterministicPhase a x θ u)).trans (hdev u hu)
    nlinarith [le_abs_self (Real.cos (α u) - Real.cos (deterministicPhase a x θ u))]
  have hi := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
    ((continuousOn_const.sub hp).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    (((continuousOn_const.sub hαcos).add continuousOn_const).intervalIntegrable_of_Icc (μ := volume) (by norm_num)) hbound
  simp only [Pi.add_apply, Pi.sub_apply] at hi
  rw [intervalIntegral.integral_add (f := fun u => 1 - Real.cos (α u)) (g := fun _ => D)
    ((continuousOn_const.sub hαcos).intervalIntegrable_of_Icc (μ := volume) (by norm_num)) intervalIntegrable_const,
    intervalIntegral.integral_const] at hi
  simpa only [zero_sub, neg_neg, one_smul, phaseOccupation, pathOccupation] using hi

/-- Equation (207) follows from the pathwise integral equation (9), with the
source signs, Cauchy–Schwarz on [-1,0], and |ℓ|≤1. -/
theorem phaseOccupation_le_of_integralEquation
    {a x θ ℓ K : ℝ} {α D : ℝ → ℝ} (ha : 0 < a)
    (hα : ContinuousOn α (Icc (-1 : ℝ) 0)) (hℓ : |ℓ| ≤ 1)
    (hD : ∀ u ∈ Icc (-1 : ℝ) 0, |D u| ≤ K)
    (heq : ∀ u ∈ Icc (-1 : ℝ) 0, α u = deterministicPhase a x θ u -
      a * (∫ v in (-1 : ℝ)..u, Real.sin (α v)) +
      ℓ * (∫ v in (-1 : ℝ)..u, Real.cos (α v) - 1) + D u) :
    phaseOccupation a x θ ≤
      2 * pathOccupation α + a * Real.sqrt (2 * pathOccupation α) + K := by
  have hscont : ContinuousOn (fun u => |Real.sin (α u)|) (Icc (-1 : ℝ) 0) :=
    (Real.continuous_sin.comp_continuousOn hα).norm
  have hsint := hscont.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 0)
  have hoc : ContinuousOn (fun u => 1 - Real.cos (α u)) (Icc (-1 : ℝ) 0) :=
    continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hα)
  have hoint := hoc.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 0)
  have hsin (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) :
      |∫ v in (-1 : ℝ)..u, Real.sin (α v)| ≤ Real.sqrt (2 * pathOccupation α) := by
    have hnorm := intervalIntegral.abs_integral_le_integral_abs
      (f := fun v => Real.sin (α v)) (μ := volume) hu.1
    have hmono := intervalIntegral.integral_mono_interval (μ := volume)
      (f := fun v => |Real.sin (α v)|) (c := (-1 : ℝ)) (d := 0) le_rfl hu.1 hu.2
      (Eventually.of_forall (fun v => abs_nonneg _)) hsint
    exact hnorm.trans (hmono.trans (integral_abs_sin_le_sqrt_occupation hα))
  have hcos (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) :
      |∫ v in (-1 : ℝ)..u, Real.cos (α v) - 1| ≤ pathOccupation α := by
    have hpartial := (hoc.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc (μ := volume) hu.1
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun v => Real.cos (α v) - 1) hu.1
      (Eventually.of_forall (fun v _ => by
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
        linarith)) hpartial
    have hmono := intervalIntegral.integral_mono_interval (μ := volume)
      (f := fun v => 1 - Real.cos (α v)) (c := (-1 : ℝ)) (d := 0) le_rfl hu.1 hu.2
      (Eventually.of_forall (fun v => sub_nonneg.mpr (Real.cos_le_one _))) hoint
    exact hnorm.trans hmono
  have hdev (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) :
      |α u - deterministicPhase a x θ u| ≤
        a * Real.sqrt (2 * pathOccupation α) + pathOccupation α + K := by
    have he : α u - deterministicPhase a x θ u =
        -a * (∫ v in (-1 : ℝ)..u, Real.sin (α v)) +
        ℓ * (∫ v in (-1 : ℝ)..u, Real.cos (α v) - 1) + D u := by linarith [heq u hu]
    rw [he]
    have htri1 := abs_add_le
      (-a * (∫ v in (-1 : ℝ)..u, Real.sin (α v)) + ℓ * (∫ v in (-1 : ℝ)..u, Real.cos (α v) - 1)) (D u)
    have htri2 := abs_add_le (-a * (∫ v in (-1 : ℝ)..u, Real.sin (α v)))
      (ℓ * (∫ v in (-1 : ℝ)..u, Real.cos (α v) - 1))
    simp only [abs_mul, abs_neg, abs_of_pos ha] at htri2
    have hs := mul_le_mul_of_nonneg_left (hsin u hu) ha.le
    have hc := mul_le_mul_of_nonneg_left (hcos u hu) (abs_nonneg ℓ)
    have hc' := mul_le_mul_of_nonneg_right hℓ (pathOccupation_nonneg α)
    linarith [hD u hu]
  have h := phaseOccupation_le_of_deviation hα hdev
  linarith

/-- Full deterministic and maximal-inequality assembly of (11), leaving only
the pathwise equation, quadratic variation identity, and exponential input explicit. -/
theorem exists_phaseSmallBall_of_integralEquation
    {Ω ι : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : ι → Ω → ℝ} {M Q : ι → ℝ → Ω → ℝ} {α : ι → Ω → ℝ → ℝ}
    {a : ℝ} (ha : 0 < a) (x θ ℓ : ι → ℝ) (hx : ∀ i, 1 ≤ x i) (hℓ : ∀ i, |ℓ i| ≤ 1)
    (hα : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (α i ω) (Icc (-1 : ℝ) 0))
    (hI : ∀ i ω, I i ω = pathOccupation (α i ω))
    (heq : ∀ i, ∀ᵐ ω ∂μ, ∀ u, u ∈ Icc (-1 : ℝ) 0 → α i ω u = deterministicPhase a (x i) (θ i) u -
      a * (∫ v in (-1 : ℝ)..u, Real.sin (α i ω v)) +
      ℓ i * (∫ v in (-1 : ℝ)..u, Real.cos (α i ω v) - 1) + M i (u + 1) ω)
    (hbracket : ∀ i, ∀ᵐ ω ∂μ, Q i 1 ω = 2 * I i ω)
    (hM : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun t => M i t ω) (Icc 0 1))
    (hQ : ∀ i, ∀ᵐ ω ∂μ, MonotoneOn (fun t => Q i t ω) (Icc 0 1))
    (hexp : ∀ i, HasDyadicExponentialInput μ (M i) (Q i)) :
    ∃ d ε0 : ℝ, 0 < d ∧ 0 < ε0 ∧ HasUniformOccupationSmallBall μ I (d ^ 2 / 16) ε0 := by
  apply exists_phaseOccupation_smallBall ha x θ hx
    (fun i ω => by rw [hI]; exact pathOccupation_nonneg _)
  · intro i
    filter_upwards [hα i, hM i, heq i] with ω haω hMω heqω
    rw [hI]
    apply phaseOccupation_le_of_integralEquation ha haω (hℓ i)
      (D := fun u => M i (u + 1) ω)
    · intro u hu
      apply (unitIntervalMaximumAbs_ge_iff hMω _).mpr
      exact ⟨u + 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, le_rfl⟩
    · exact heqω
  · exact hbracket
  · exact hM
  · exact hQ
  · exact hexp

end SineBetaBKT
