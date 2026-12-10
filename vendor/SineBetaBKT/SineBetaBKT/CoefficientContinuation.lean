module

public import SineBetaBKT.HalfPlaneUniqueness
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integer interpolation step in §4, Proposition 4.2 of arXiv:2610.13484v1. -/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace SineBetaBKT

open Complex

/-- The candidate amplitude continued to complex parameters. -/
noncomputable def gammaAmplitude (a : ℂ) : ℂ := Complex.Gamma (1 + a⁻¹) ^ 2

@[simp] theorem gammaAmplitude_ofReal (a : ℝ) :
    gammaAmplitude (a : ℂ) = ((Real.Gamma (1 + 1 / a) ^ 2 : ℝ) : ℂ) := by
  have h : (1 + (a : ℂ)⁻¹) = ((1 + 1 / a : ℝ) : ℂ) := by
    push_cast
    simp [one_div]
  rw [gammaAmplitude, h, Gamma_ofReal, Complex.ofReal_pow]

private theorem invArg_re_pos {a : ℂ} (ha : 0 < a.re) : 0 < (1 + a⁻¹).re := by
  rw [Complex.add_re, Complex.one_re, Complex.inv_re]
  exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ha.le (Complex.normSq_nonneg _))

theorem differentiableOn_gammaAmplitude : DifferentiableOn ℂ gammaAmplitude {a | 1 < a.re} := by
  intro a ha
  have har : 0 < a.re := zero_lt_one.trans ha
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz] at har
  have hin : DifferentiableAt ℂ (fun z : ℂ => 1 + z⁻¹) a :=
    (differentiableAt_const (1 : ℂ)).add (differentiableAt_id.inv ha0)
  unfold gammaAmplitude
  exact (((Complex.hasDerivAt_Gamma_of_re_pos (invArg_re_pos har)).differentiableAt.comp a hin).pow
    2).differentiableWithinAt

/-- On `Re a > 3` the Gamma argument stays in a compact subset of the right half-plane. -/
theorem exists_bound_gammaAmplitude : ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℂ,
    3 < a.re → ‖gammaAmplitude a‖ ≤ K := by
  let D := Metric.closedBall (1 : ℂ) (1 / 2)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hc : ContinuousOn Complex.Gamma D := by
    intro z hz
    have hdist : ‖z - 1‖ ≤ 1 / 2 := by simpa [D, Metric.mem_closedBall, dist_eq_norm] using hz
    have hh := (Complex.abs_re_le_norm (z - 1)).trans hdist
    rw [Complex.sub_re, Complex.one_re] at hh
    have hpos : 0 < z.re := by linarith [(abs_le.mp hh).1]
    exact (Complex.hasDerivAt_Gamma_of_re_pos hpos).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := hD.exists_bound_of_continuousOn hc
  refine ⟨(max K 0) ^ 2, sq_nonneg _, fun a ha => ?_⟩
  have haNorm : (2 : ℝ) ≤ ‖a‖ :=
    (show (2 : ℝ) ≤ a.re by linarith).trans (Complex.re_le_norm _)
  have hmem : 1 + a⁻¹ ∈ D := by
    have hapos : 0 < ‖a‖ := (by norm_num : (0 : ℝ) < 2).trans_le haNorm
    have hinv : ‖a‖⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hapos (by norm_num)).2 haNorm
    simpa only [D, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_inv, one_div] using hinv
  rw [gammaAmplitude, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hK _ hmem).trans (le_max_left _ _)) 2

private theorem isOpen_re_gt (b : ℝ) : IsOpen {a : ℂ | b < a.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Divide a polynomially bounded difference by `(a+1)^M`, then apply the bounded
half-plane uniqueness theorem at the positive integers. -/
theorem eq_gammaAmplitude_of_holomorphic_weighted_extension
    {U : ℝ → ℂ} {ψ A : ℂ → ℂ} {C : ℝ} {M : ℕ}
    (hψ : DifferentiableOn ℂ ψ {a | 1 < a.re})
    (hψBound : ∀ a : ℂ, 3 < a.re → ‖ψ a‖ ≤ 1)
    (hψNZ : ∀ a : ℝ, 1 < a → ψ (a : ℂ) ≠ 0)
    (hA : DifferentiableOn ℂ A {a | 1 < a.re})
    (hagree : ∀ a : ℝ, 1 < a → A (a : ℂ) = ψ (a : ℂ) * U a)
    (hC : 0 ≤ C) (hgrowth : ∀ a : ℂ, 3 < a.re → ‖A a‖ ≤ C * (1 + ‖a‖) ^ M)
    (hinteger : ∀ m : ℕ, 4 ≤ m → U (m : ℝ) = gammaAmplitude (m : ℂ)) :
    ∀ a : ℝ, 1 < a → U a = gammaAmplitude (a : ℂ) := by
  let Δ : ℂ → ℂ := fun a => A a - ψ a * gammaAmplitude a
  let F : ℂ → ℂ := fun a => Δ a / (a + 1) ^ M
  have hΔ : DifferentiableOn ℂ Δ {a | 1 < a.re} :=
    hA.sub (hψ.mul differentiableOn_gammaAmplitude)
  have hsub : {a : ℂ | 3 < a.re} ⊆ {a : ℂ | 1 < a.re} :=
    fun _ ha => (by norm_num : (1 : ℝ) < 3).trans ha
  have hone (a : ℂ) (ha : 3 < a.re) : 1 ≤ ‖a + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm (a + 1))
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hne (a : ℂ) (ha : 3 < a.re) : (a + 1) ^ M ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le (hone a ha)))
  have hF : DifferentiableOn ℂ F {a | 3 < a.re} :=
    (hΔ.mono hsub).div ((differentiableOn_id.add (differentiableOn_const (1 : ℂ))).pow M) hne
  obtain ⟨K, hK, hΓ⟩ := exists_bound_gammaAmplitude
  have hbound (a : ℂ) (ha : 3 < a.re) : ‖F a‖ ≤ C * 3 ^ M + K := by
    have ht : ‖a‖ ≤ ‖a + 1‖ + 1 := by
      simpa only [add_sub_cancel_right, norm_one] using norm_sub_le (a + 1) (1 : ℂ)
    have hcomp : 1 + ‖a‖ ≤ 3 * ‖a + 1‖ := by linarith [hone a ha]
    have hA' : ‖A a‖ ≤ (C * 3 ^ M) * ‖a + 1‖ ^ M := by
      calc
        _ ≤ C * (1 + ‖a‖) ^ M := hgrowth a ha
        _ ≤ C * (3 * ‖a + 1‖) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcomp _) hC
        _ = _ := by rw [mul_pow, mul_assoc]
    have hprod : ‖ψ a * gammaAmplitude a‖ ≤ K * ‖a + 1‖ ^ M := by
      calc
        _ ≤ K := by
          rw [norm_mul]
          exact (mul_le_mul (hψBound a ha) (hΓ a ha) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        _ ≤ _ := le_mul_of_one_le_right hK (one_le_pow₀ (hone a ha))
    change ‖Δ a / (a + 1) ^ M‖ ≤ _
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hne a ha)), norm_pow]
    exact (norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add hA' hprod)
  have hzeros (m : ℕ) (hm : 4 ≤ m) : F (m : ℂ) = 0 := by
    have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    have he := hagree (m : ℝ) hm'
    rw [Complex.ofReal_natCast, hinteger m hm] at he
    simp only [F, Δ, he, sub_self, zero_div]
  have hzero := halfPlane_eq_zero_of_differentiableOn_bounded_nat_zeros hF hbound hzeros
  have hnear : Δ =ᶠ[𝓝 (4 : ℂ)] 0 := by
    have h4 : (4 : ℂ) ∈ {a : ℂ | 3 < a.re} := by norm_num
    filter_upwards [(isOpen_re_gt 3).mem_nhds h4] with a ha
    have hz : F a = 0 := hzero ha
    exact (div_eq_zero_iff.mp hz).resolve_right (hne a ha)
  have hz := (hΔ.analyticOnNhd (isOpen_re_gt 1)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt 1).isPreconnected (z₀ := 4) (by norm_num) hnear
  intro a ha
  have hh : Δ (a : ℂ) = 0 := hz (by simpa only [mem_ofPred_eq, Complex.ofReal_re] using ha)
  simp only [Δ, hagree a ha, sub_eq_zero] at hh
  exact mul_left_cancel₀ (hψNZ a ha) hh

end SineBetaBKT
