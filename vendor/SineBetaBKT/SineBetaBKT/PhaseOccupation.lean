module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The deterministic occupation lower bound (10) in Lemma 3.1,
arXiv:2610.13484v1. No stochastic assumptions occur in this module. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory Set Filter
open scoped Topology

noncomputable def deterministicPhase (a x θ u : ℝ) : ℝ :=
  θ + x * (Real.exp (a * u / 2) - Real.exp (-a / 2))

noncomputable def phaseOccupation (a x θ : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..0, 1 - Real.cos (deterministicPhase a x θ u)

theorem hasDerivAt_deterministicPhase (a x θ u : ℝ) :
    HasDerivAt (deterministicPhase a x θ) (a * x / 2 * Real.exp (a * u / 2)) u := by
  have h := (((((hasDerivAt_id u).const_mul a).div_const 2).exp.sub_const
    (Real.exp (-a / 2))).const_mul x).const_add θ
  convert h using 1
  · rfl
  · simp only [id_eq]
    ring

theorem continuous_deterministicPhase (a x θ : ℝ) : Continuous (deterministicPhase a x θ) := by
  unfold deterministicPhase
  fun_prop

/-- The occupation integral is continuous jointly in frequency and initial phase. -/
theorem continuous_phaseOccupation (a : ℝ) :
    Continuous (fun z : ℝ × ℝ => phaseOccupation a z.1 z.2) := by
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      1 - Real.cos (deterministicPhase a z.1.1 z.1.2 z.2)) := by
    unfold deterministicPhase
    fun_prop
  have h := continuous_parametric_integral_of_continuous (X := ℝ × ℝ)
    (f := fun z u => 1 - Real.cos (deterministicPhase a z.1 z.2 u)) (μ := volume) hc
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 0))
  convert h using 1
  ext z
  unfold phaseOccupation
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), integral_Icc_eq_integral_Ioc]

/-- The deterministic drift prevents the occupation integral from vanishing. -/
theorem phaseOccupation_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (θ : ℝ) :
    0 < phaseOccupation a x θ := by
  have hc := continuous_deterministicPhase a x θ
  have hex : ∃ u ∈ Icc (-1 : ℝ) 0, 0 < 1 - Real.cos (deterministicPhase a x θ u) := by
    by_contra! hnot
    have hcos (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) : Real.cos (deterministicPhase a x θ u) = 1 := by
      have h := hnot u hu
      nlinarith [Real.cos_le_one (deterministicPhase a x θ u)]
    have hsin (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) : Real.sin (deterministicPhase a x θ u) = 0 := by
      have h := Real.sin_sq_add_cos_sq (deterministicPhase a x θ u)
      rw [hcos u hu] at h
      nlinarith [sq_nonneg (Real.sin (deterministicPhase a x θ u))]
    have heq : (fun u : ℝ => Real.sin (deterministicPhase a x θ u)) =ᶠ[nhds (-1 / 2 : ℝ)] (fun _ => 0) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0)] with u hu
      exact hsin u ⟨hu.1.le, hu.2.le⟩
    have hz := (hasDerivAt_const (-1 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq
    have hd := (hasDerivAt_deterministicPhase a x θ (-1 / 2)).sin
    have he := hd.unique hz
    rw [hcos (-1 / 2) (by constructor <;> norm_num)] at he
    have hp : 0 < a * x / 2 * Real.exp (a * (-1 / 2) / 2) := by positivity
    nlinarith
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (-1 : ℝ)) (b := 0) (f := fun _ => (0 : ℝ))
    (g := fun u => 1 - Real.cos (deterministicPhase a x θ u))
    (by norm_num) continuousOn_const (continuous_const.sub (Real.continuous_cos.comp hc)).continuousOn
    (fun u _ => sub_nonneg.mpr (Real.cos_le_one _)) hex
  simpa [phaseOccupation] using h

/-- Initial-phase periodicity closes the compact part of the occupation bound. -/
theorem phaseOccupation_periodic (a x : ℝ) : Function.Periodic (phaseOccupation a x) (2 * Real.pi) := by
  intro θ
  unfold phaseOccupation
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  congr 1
  unfold deterministicPhase
  rw [show θ + 2 * Real.pi + x * (Real.exp (a * u / 2) - Real.exp (-a / 2)) =
    (θ + x * (Real.exp (a * u / 2) - Real.exp (-a / 2))) + 2 * Real.pi by ring]
  exact Real.cos_add_two_pi _

private noncomputable def occupationPrimitive (a x θ u : ℝ) : ℝ :=
  Real.exp (-a * u / 2) * Real.sin (deterministicPhase a x θ u)

private theorem hasDerivAt_occupationPrimitive (a x θ u : ℝ) :
    HasDerivAt (occupationPrimitive a x θ)
      (a * x / 2 * Real.cos (deterministicPhase a x θ u) - a / 2 * occupationPrimitive a x θ u) u := by
  have he := (((hasDerivAt_id u).const_mul (-a)).div_const 2).exp
  have hs := (hasDerivAt_deterministicPhase a x θ u).sin
  convert he.mul hs using 1
  · rfl
  · simp only [id_eq, occupationPrimitive]
    have hcancel : Real.exp (-a * u / 2) * Real.exp (a * u / 2) = 1 := by
      rw [← Real.exp_add, show -a * u / 2 + a * u / 2 = 0 by ring, Real.exp_zero]
    linear_combination -(a * x / 2 * Real.cos (deterministicPhase a x θ u)) * hcancel

private theorem integral_exp_negative {a : ℝ} (ha : 0 < a) :
    (∫ u in (-1 : ℝ)..0, Real.exp (-a * u / 2)) =
      2 / a * (Real.exp (a / 2) - 1) := by
  have hd (u : ℝ) : HasDerivAt (fun y : ℝ => (-2 / a) * Real.exp (-a * y / 2))
      (Real.exp (-a * u / 2)) u := by
    have h := ((((hasDerivAt_id u).const_mul (-a)).div_const 2).exp).const_mul (-2 / a)
    convert h using 1
    · rfl
    · simp only [id_eq]
      field_simp
  have hc : Continuous (fun u : ℝ => Real.exp (-a * u / 2)) := by fun_prop
  have hp : Continuous (fun u : ℝ => (-2 / a) * Real.exp (-a * u / 2)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 0) hp.continuousOn (fun u _ => hd u) (hc.intervalIntegrable _ _)
  norm_num only [mul_zero, zero_div, Real.exp_zero, mul_one, mul_neg_one, neg_neg] at h
  linear_combination h

private theorem abs_occupationPrimitive_le (a x θ u : ℝ) :
    |occupationPrimitive a x θ u| ≤ Real.exp (-a * u / 2) := by
  unfold occupationPrimitive
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)

/-- The source integration-by-parts bound, directly for the real oscillatory integral. -/
theorem abs_integral_cos_deterministicPhase_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (θ : ℝ) :
    |∫ u in (-1 : ℝ)..0, Real.cos (deterministicPhase a x θ u)| ≤
      4 * Real.exp (a / 2) / (a * x) := by
  have hc : Continuous (occupationPrimitive a x θ) := by
    unfold occupationPrimitive
    exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-a * u / 2))).mul
      (Real.continuous_sin.comp (continuous_deterministicPhase a x θ))
  have hcos : Continuous (fun u => Real.cos (deterministicPhase a x θ u)) :=
    Real.continuous_cos.comp (continuous_deterministicPhase a x θ)
  have hdcont : Continuous (fun u => a * x / 2 * Real.cos (deterministicPhase a x θ u) -
      a / 2 * occupationPrimitive a x θ u) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 0) hc.continuousOn
    (fun u _ => hasDerivAt_occupationPrimitive a x θ u) (hdcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((hcos.const_mul _).intervalIntegrable _ _)
    ((hc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hFTC
  have hbound : |∫ u in (-1 : ℝ)..0, occupationPrimitive a x θ u| ≤
      2 / a * (Real.exp (a / 2) - 1) := by
    have he : Continuous (fun u : ℝ => Real.exp (-a * u / 2)) := by fun_prop
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := occupationPrimitive a x θ) (by norm_num : (-1 : ℝ) ≤ 0)
      (Filter.Eventually.of_forall (fun u _ => by simpa only [Real.norm_eq_abs] using abs_occupationPrimitive_le a x θ u))
      (he.intervalIntegrable (-1) 0)
    rw [integral_exp_negative ha] at h
    exact h
  have h0 := abs_occupationPrimitive_le a x θ 0
  have h1 := abs_occupationPrimitive_le a x θ (-1)
  norm_num only [mul_zero, zero_div, Real.exp_zero, mul_neg_one, neg_neg] at h0 h1
  have heq : a * x / 2 * (∫ u in (-1 : ℝ)..0, Real.cos (deterministicPhase a x θ u)) =
      occupationPrimitive a x θ 0 - occupationPrimitive a x θ (-1) +
        a / 2 * (∫ u in (-1 : ℝ)..0, occupationPrimitive a x θ u) := by linarith
  have habs := congrArg abs heq
  rw [abs_mul, abs_of_pos (by positivity : 0 < a * x / 2)] at habs
  have htri := abs_add_le (occupationPrimitive a x θ 0 - occupationPrimitive a x θ (-1))
    (a / 2 * (∫ u in (-1 : ℝ)..0, occupationPrimitive a x θ u))
  have hsub := abs_sub (occupationPrimitive a x θ 0) (occupationPrimitive a x θ (-1))
  rw [abs_mul, abs_of_pos (by positivity : 0 < a / 2)] at htri
  have hb := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ a / 2)
  have hcancel : a / 2 * (2 / a * (Real.exp (a / 2) - 1)) = Real.exp (a / 2) - 1 := by field_simp
  rw [hcancel] at hb
  apply (le_div_iff₀ (mul_pos ha hx)).mpr
  nlinarith

theorem phaseOccupation_eq_one_sub_integral_cos (a x θ : ℝ) :
    phaseOccupation a x θ = 1 - ∫ u in (-1 : ℝ)..0, Real.cos (deterministicPhase a x θ u) := by
  unfold phaseOccupation
  have hi : IntervalIntegrable (fun u => Real.cos (deterministicPhase a x θ u)) volume (-1) 0 :=
    (Real.continuous_cos.comp (continuous_deterministicPhase a x θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
    (g := fun u => Real.cos (deterministicPhase a x θ u)) intervalIntegrable_const hi]
  norm_num

/-- Large frequency gives a uniform occupation lower bound of one half. -/
theorem one_half_le_phaseOccupation {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x)
    (hlarge : 8 * Real.exp (a / 2) / a ≤ x) (θ : ℝ) :
    (1 / 2 : ℝ) ≤ phaseOccupation a x θ := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hbound := abs_integral_cos_deterministicPhase_le ha hx0 θ
  have hax : 8 * Real.exp (a / 2) ≤ a * x := by
    have h := (div_le_iff₀ ha).mp hlarge
    nlinarith
  have hcoef : 4 * Real.exp (a / 2) / (a * x) ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos ha hx0)).mpr
    nlinarith
  have hcos := (le_abs_self (∫ u in (-1 : ℝ)..0, Real.cos (deterministicPhase a x θ u))).trans
    (hbound.trans hcoef)
  rw [phaseOccupation_eq_one_sub_integral_cos]
  linarith

/-- Equation (10): a strictly positive deterministic occupation bound, uniform
in every frequency x≥1 and every initial phase θ. -/
theorem exists_uniform_phaseOccupation_lower_bound {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 1 ≤ x → ∀ θ : ℝ, d ≤ phaseOccupation a x θ := by
  let X : ℝ := max 1 (8 * Real.exp (a / 2) / a)
  let S : Set (ℝ × ℝ) := Icc 1 X ×ˢ Icc 0 (2 * Real.pi)
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hpositive : ∀ z ∈ S, 0 < phaseOccupation a z.1 z.2 := by
    intro z hz
    exact phaseOccupation_pos ha (lt_of_lt_of_le zero_lt_one hz.1.1) z.2
  obtain ⟨d, hd, hmin⟩ := hcompact.exists_forall_le'
    (continuous_phaseOccupation a).continuousOn hpositive
  refine ⟨min d (1 / 2), lt_min hd (by norm_num), ?_⟩
  intro x hx θ
  by_cases hX : X ≤ x
  · apply (min_le_right d (1 / 2)).trans
    exact one_half_le_phaseOccupation ha hx ((le_max_right _ _).trans hX) θ
  · obtain ⟨θ', hθ', heq⟩ := (phaseOccupation_periodic a x).exists_mem_Ico₀
      (by positivity : 0 < 2 * Real.pi) θ
    rw [heq]
    exact (min_le_left d (1 / 2)).trans (hmin (x, θ')
      ⟨⟨hx, le_of_not_ge hX⟩, ⟨hθ'.1, hθ'.2.le⟩⟩)

/-- Deterministic implication behind the small-occupation event estimate (11).
The martingale tail inequality remains a separate probabilistic input. -/
theorem small_occupation_implies_large_driver {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ I M Q : ℝ, 0 ≤ I → I ≤ ε →
      d ≤ 2 * I + a * Real.sqrt (2 * I) + M → Q = 2 * I →
        d / 2 ≤ M ∧ Q ≤ 2 * ε := by
  let ε : ℝ := min (d / 8) (d ^ 2 / (32 * a ^ 2))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro I M Q hI hIε hbound hQ
  have hId : I ≤ d / 8 := hIε.trans (min_le_left _ _)
  have hIa : I ≤ d ^ 2 / (32 * a ^ 2) := hIε.trans (min_le_right _ _)
  have hsq := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hI)
  have hroot0 := Real.sqrt_nonneg (2 * I)
  have hmul : 32 * a ^ 2 * I ≤ d ^ 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 * a ^ 2)).mp hIa
    nlinarith
  have hsqrt : a * Real.sqrt (2 * I) ≤ d / 4 := by
    nlinarith [mul_nonneg ha.le hroot0]
  constructor
  · linarith
  · rw [hQ]
    linarith

end SineBetaBKT
