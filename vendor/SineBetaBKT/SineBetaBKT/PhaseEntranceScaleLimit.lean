module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! One-time scaling from the finite starts. Integer starts suffice for the
entrance convergence because any fixed real translate is squeezed between
two cofinal subsequences of those starts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaBKT.PhaseEntranceReceiving

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Convergence of earlier, zero-initialized phases persists under a fixed
translation of the starting times. Only countably many comparisons enter
each fixed terminal-time assertion. -/
theorem shifted_start_tendsto (Y : ℝ → Ω → ℝ) (Z : Ω → ℝ) (t : ℝ)
    (horder : ∀ s s', s ≤ s' → s' ≤ t → ∀ᵐ w ∂μ, Y s' w ≤ Y s w)
    (hlim : ∀ᵐ w ∂μ, Tendsto (fun n : ℕ => Y (-(n:ℝ)) w) atTop (𝓝 (Z w)))
    (u : ℝ) : ∀ᵐ w ∂μ, Tendsto (fun n : ℕ => Y (u-(n:ℝ)) w) atTop (𝓝 (Z w)) := by
  let k : ℕ := ⌈|u|⌉₊
  have h₀ : -(k:ℝ) ≤ u := by linarith [Nat.le_ceil |u|, neg_abs_le u]
  have h₁ : u ≤ (k:ℝ) := (le_abs_self u).trans (Nat.le_ceil _)
  have hleft (n : ℕ) (hn : k ≤ n) : -((n+k:ℕ):ℝ) ≤ u-(n:ℝ) := by
    push_cast
    linarith
  have hright (n : ℕ) (hn : k ≤ n) : u-(n:ℝ) ≤ -((n-k:ℕ):ℝ) := by
    rw [Nat.cast_sub hn]
    linarith
  let N : ℕ := k+⌈-t⌉₊
  have hN (n : ℕ) (hn : N ≤ n) : k ≤ n ∧ -((n-k:ℕ):ℝ) ≤ t := by
    have hk : k ≤ n := (Nat.le_add_right k _).trans hn
    have hkn : ⌈-t⌉₊ ≤ n-k := by omega
    have hcast : (⌈-t⌉₊:ℝ) ≤ ((n-k:ℕ):ℝ) := Nat.cast_le.mpr hkn
    exact ⟨hk, by linarith [Nat.le_ceil (-t)]⟩
  have hc (n : ℕ) : ∀ᵐ w ∂μ, N ≤ n →
      Y (-((n-k:ℕ):ℝ)) w ≤ Y (u-(n:ℝ)) w ∧
      Y (u-(n:ℝ)) w ≤ Y (-((n+k:ℕ):ℝ)) w := by
    by_cases hn : N ≤ n
    · obtain ⟨hk, hb⟩ := hN n hn
      filter_upwards [horder _ _ (hright n hk) hb,
        horder _ _ (hleft n hk) ((hright n hk).trans hb)] with w hlow hhigh
      exact fun _ => ⟨hlow,hhigh⟩
    · exact ae_of_all _ fun _ h => (hn h).elim
  filter_upwards [hlim, ae_all_iff.2 hc] with w hw hcmp
  exact (hw.comp (tendsto_sub_atTop_nat k)).squeeze'
    ((hw.comp (tendsto_add_atTop_nat k)))
    ((eventually_ge_atTop N).mono fun n hn => (hcmp n hn).1)
    ((eventually_ge_atTop N).mono fun n hn => (hcmp n hn).2)

variable [IsProbabilityMeasure μ]

/-- Equal finite-start laws at matched endpoints imply the exact real phase
scale law after taking entrance limits. -/
theorem scaleLaw_of_finiteStarts (a : ℝ) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (phase : ℝ → ℝ → Ω → ℝ)
    (hm : ∀ x, 0 < x → ∀ s t, AEMeasurable (Y x s t) μ)
    (hmPhase : ∀ x, 0 < x → ∀ t, AEMeasurable (phase x t) μ)
    (horder : ∀ x, 0 < x → ∀ s s' t, s ≤ s' → s' ≤ t →
      ∀ᵐ w ∂μ, Y x s' t w ≤ Y x s t w)
    (hlim : ∀ x, 0 < x → ∀ t, ∀ᵐ w ∂μ,
      Tendsto (fun n : ℕ => Y x (-(n:ℝ)) t w) atTop (𝓝 (phase x t w)))
    (hfinite : ∀ x, 0 < x → ∀ u (n : ℕ),
      μ.map (Y x (u-(n:ℝ)) u) = μ.map (Y (x*Real.exp (a*u/2)) (-(n:ℝ)) 0)) :
    ∀ x, 0 < x → ∀ u, μ.map (phase x u) = μ.map (phase (x*Real.exp (a*u/2)) 0) := by
  intro x hx u
  let z := x*Real.exp (a*u/2)
  have hz : 0 < z := mul_pos hx (Real.exp_pos _)
  have hX := tendstoInDistribution_of_ae_tendsto (fun n : ℕ => hm x hx (u-(n:ℝ)) u)
    (hmPhase x hx u)
    (shifted_start_tendsto (fun s => Y x s u) (phase x u) u
      (fun s s' hss' hsu => horder x hx s s' u hss' hsu) (hlim x hx u) u)
  have hY := tendstoInDistribution_of_ae_tendsto (fun n : ℕ => hm z hz (-(n:ℝ)) 0)
    (hmPhase z hz 0) (hlim z hz 0)
  have hg : (fun n : ℕ => (⟨μ.map (Y x (u-(n:ℝ)) u), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      (fun n : ℕ => (⟨μ.map (Y z (-(n:ℝ)) 0), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    funext n
    exact Subtype.ext (hfinite x hx u n)
  have hT := hX.tendsto
  rw [hg] at hT
  exact congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ))
    (tendsto_nhds_unique hT hY.tendsto)

omit [IsProbabilityMeasure μ] in
/-- Equality of translated finite-start laws follows by induction over unit
increments from a common transition rule. The transition depends on the
spectral parameter at the right endpoint. -/
theorem finiteStart_map_eq_of_unit_transition (a : ℝ) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (transition : ℝ → Measure ℝ → Measure ℝ)
    (hstart : ∀ x, 0 < x → ∀ s, μ.map (Y x s s) = Measure.dirac 0)
    (hstep : ∀ x, 0 < x → ∀ s t, s ≤ t →
      μ.map (Y x s (t+1)) = transition (x*Real.exp (a*(t+1)/2)) (μ.map (Y x s t))) :
    ∀ x, 0 < x → ∀ u (n : ℕ),
      μ.map (Y x (u-(n:ℝ)) u) = μ.map (Y (x*Real.exp (a*u/2)) (-(n:ℝ)) 0) := by
  intro x hx u n
  let z := x*Real.exp (a*u/2)
  have hz : 0 < z := mul_pos hx (Real.exp_pos _)
  let s : ℝ := -(n:ℝ)
  have hEq (k : ℕ) :
      μ.map (Y x (u+s) (u+(s+k))) = μ.map (Y z s (s+k)) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, hstart x hx, hstart z hz]
    | succ k hk =>
      have hs : s ≤ s+(k:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
      have hparam : x*Real.exp (a*(u+(s+(k:ℝ))+1)/2) =
          z*Real.exp (a*(s+(k:ℝ)+1)/2) := by
        rw [show a*(u+(s+(k:ℝ))+1)/2 = a*u/2+a*(s+(k:ℝ)+1)/2 by ring,
          Real.exp_add, mul_assoc]
      simp only [Nat.cast_succ, ← add_assoc]
      rw [hstep x hx (u+s) (u+s+(k:ℝ)) (by linarith),
        hstep z hz s (s+(k:ℝ)) hs]
      rw [add_assoc u s (k:ℝ), hparam, hk]
  simpa only [s, neg_add_cancel, add_zero, sub_eq_add_neg] using hEq n

end SineBetaBKT.PhaseEntranceReceiving
