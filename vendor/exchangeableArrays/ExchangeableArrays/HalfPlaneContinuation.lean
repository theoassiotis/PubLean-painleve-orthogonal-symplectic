module

public import ExchangeableArrays.External.CarlsonHalfPlane
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith

/-! The integer-tail continuation step in Lemma 4.1. -/

public section

open Filter Set

namespace ExchangeableArrays

/-- A holomorphic difference on `Re s > a`, with polynomial growth on a
closed half-plane strictly inside the domain, vanishes if it vanishes at the
positive even translates of the left endpoint. Carlson gives equality on the
smaller half-plane, and the identity theorem extends it to the full domain. -/
theorem eq_zero_on_halfPlane_of_even_translates {f : ℂ → ℂ} {a b C : ℝ} {d : ℕ}
    (hab : a < b) (hd : DifferentiableOn ℂ f {s : ℂ | a < s.re})
    (hGrowth : ∀ z : ℂ, 0 ≤ z.re → ‖f ((b : ℂ) + z)‖ ≤ C * (1 + ‖z‖) ^ d)
    (hZero : ∀ n : ℕ, f ((b : ℂ) + 2 * ((n : ℂ) + 1)) = 0) :
    ∀ s : ℂ, a < s.re → f s = 0 := by
  let g (z : ℂ) := f ((b : ℂ) + z)
  have hmem {z : ℂ} (hz : 0 ≤ z.re) : (b : ℂ) + z ∈ {s : ℂ | a < s.re} := by
    change a < ((b : ℂ) + z).re
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  have hgd : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    hd.comp (differentiable_id.const_add _).differentiableOn (fun _ hz => hmem (le_of_lt hz))
  have hgc : ContinuousOn g {z : ℂ | 0 ≤ z.re} :=
    hd.continuousOn.comp (continuous_const.add continuous_id).continuousOn (fun _ hz => hmem hz)
  have hCarlson : ∀ z : ℂ, 0 ≤ z.re → g z = 0 :=
    External.carlsonHalfPlane_eq_zero_of_growth (A := 0) hgd hgc
      (by simpa using hGrowth) hZero
  have hRight {s : ℂ} (hs : b < s.re) : f s = 0 := by
    have hz : 0 ≤ (s - (b : ℂ)).re := by
      rw [Complex.sub_re, Complex.ofReal_re]
      exact sub_nonneg.mpr hs.le
    simpa [g, sub_eq_add_neg, add_comm, add_left_comm] using hCarlson (s - (b : ℂ)) hz
  have hOpen : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hSmall : IsOpen {s : ℂ | b < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hAt : (↑(b + 1) : ℂ) ∈ {s : ℂ | b < s.re} := by
    change b < (↑(b + 1) : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  have hEvent : ∀ᶠ s : ℂ in nhds (↑(b + 1) : ℂ), f s = 0 :=
    Filter.Eventually.mono (hSmall.mem_nhds hAt) (fun _ hs => hRight hs)
  exact (hd.analyticOnNhd hOpen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt a).isPreconnected (hab.trans hAt) hEvent

/-- For an integral identity checked on an integer tail, the even subsequence
supplies the zeros in the translated Carlson half-plane. -/
theorem eq_zero_on_halfPlane_of_integer_tail {f : ℂ → ℂ} {a C : ℝ} {b d : ℕ}
    (hab : a < b) (hd : DifferentiableOn ℂ f {s : ℂ | a < s.re})
    (hGrowth : ∀ z : ℂ, 0 ≤ z.re → ‖f ((b : ℂ) + z)‖ ≤ C * (1 + ‖z‖) ^ d)
    (hInteger : ∀ n : ℕ, b ≤ n → f n = 0) :
    ∀ s : ℂ, a < s.re → f s = 0 := by
  apply eq_zero_on_halfPlane_of_even_translates hab hd (by simpa using hGrowth)
  intro n
  have h := hInteger (b + 2 * (n + 1)) (Nat.le_add_right _ _)
  push_cast at h ⊢
  exact h

end ExchangeableArrays
