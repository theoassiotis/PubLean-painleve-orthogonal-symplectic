module

public import SineBetaBKT.FlowWeightMoments
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The triangular coefficient algebra of the higher tilt variations in
Lemma 3.1. The highest derivative has exactly the original linear rate.
Only lower positive-order variations enter the other terms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace SineBetaBKT.PhaseHigherVariation

open GaussianIBP MeasureTheory ProbabilityTheory
open WeightExpression

/-- Remainder polynomials for the trigonometric jets at order `n+1`.
The leading term of the sine jet is `cos(α) * ∂^(n+1)α`. In the cosine
jet it is `-sin(α) * ∂^(n+1)α`. -/
def trigRemainders : ℕ → WeightExpression × WeightExpression
  | 0 => (const 0, const 0)
  | n+1 =>
    let r := trigRemainders n
    (add (derivativeWith (const 0) r.1) (mul (reciprocalDeriv 0) r.2),
     add (derivativeWith (const 0) r.2) (neg (mul (reciprocalDeriv 0) (add (reciprocalDeriv n) r.1))))

/-- The (n)-th derivative of the sine of the phase given its jets. -/
def sinJet (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.sin (u 0)
  | n+1 => Real.cos (u 0) * (u (n+1) + (trigRemainders n).1.eval 0 (fun k => u (k+1))) +
      Real.sin (u 0) * (trigRemainders n).2.eval 0 (fun k => u (k+1))

/-- The (n)-th derivative of the cosine of the phase given its jets. -/
def cosJet (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.cos (u 0)
  | n+1 => Real.cos (u 0) * (trigRemainders n).2.eval 0 (fun k => u (k+1)) -
      Real.sin (u 0) * (u (n+1) + (trigRemainders n).1.eval 0 (fun k => u (k+1)))

/-- Exact derivative succession for the sine and cosine coefficient jets. -/
theorem hasDerivAt_sinJet_cosJet {u : ℕ → ℝ → ℝ} {ell : ℝ}
    (hu : ∀ k, HasDerivAt (u k) (u (k+1) ell) ell) (n : ℕ) :
    HasDerivAt (fun s => sinJet (fun k => u k s) n) (sinJet (fun k => u k ell) (n+1)) ell ∧
    HasDerivAt (fun s => cosJet (fun k => u k s) n) (cosJet (fun k => u k ell) (n+1)) ell := by
  have hs := (Real.hasDerivAt_sin (u 0 ell)).comp ell (hu 0)
  have hc := (Real.hasDerivAt_cos (u 0 ell)).comp ell (hu 0)
  cases n with
  | zero =>
    constructor
    · simpa only [sinJet, trigRemainders, eval, add_zero, mul_zero, Function.comp_def] using hs
    · simpa only [cosJet, trigRemainders, eval, add_zero, mul_zero, zero_sub, neg_mul, Function.comp_def] using hc
  | succ n =>
    let R := (trigRemainders n).1
    let T := (trigRemainders n).2
    have hR := hasDerivAt_eval_of_jets (Z := fun _ => 0) (d := const 0) (hasDerivAt_const ell 0)
      (fun k => hu (k+1)) R
    have hT := hasDerivAt_eval_of_jets (Z := fun _ => 0) (d := const 0) (hasDerivAt_const ell 0)
      (fun k => hu (k+1)) T
    have hU := (hu (n+1)).fun_add hR
    constructor
    · convert (hc.fun_mul hU).fun_add (hs.fun_mul hT) using 1
      · rfl
      · change sinJet _ n.succ.succ = _
        simp only [sinJet, trigRemainders, eval, R, T, Function.comp_apply, Nat.zero_add]
        ring
    · convert (hc.fun_mul hT).fun_sub (hs.fun_mul hU) using 1
      · rfl
      · change cosJet _ n.succ.succ = _
        simp only [cosJet, trigRemainders, eval, R, T, Function.comp_apply, Nat.zero_add]
        ring

/-- Tilt jets of the two canonical diffusion coefficients. The subtraction
of one survives only at order zero. -/
def noiseJet (j : Fin 2) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  if j = 0 then cosJet u n - (if n = 0 then 1 else 0) else sinJet u n

theorem hasDerivAt_noiseJet {u : ℕ → ℝ → ℝ} {ell : ℝ}
    (hu : ∀ k, HasDerivAt (u k) (u (k+1) ell) ell) (n : ℕ) (j : Fin 2) :
    HasDerivAt (fun s => noiseJet j (fun k => u k s) n) (noiseJet j (fun k => u k ell) (n+1)) ell := by
  have h := hasDerivAt_sinJet_cosJet hu n
  by_cases hj : j = 0
  · simpa only [noiseJet, hj, ↓reduceIte, Nat.add_one_ne_zero, sub_zero] using
      h.2.sub_const (if n = 0 then (1 : ℝ) else 0)
  · simpa only [noiseJet, hj, ↓reduceIte] using h.1

/-- Tilt jets of the drift at a fixed elapsed time. The external forcing
is independent of the tilt and is absent at every positive order. -/
def driftJet (a forcing ell : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => forcing - a * sinJet u 0 + ell * noiseJet 0 u 0
  | n+1 => -a * sinJet u (n+1) + ell * noiseJet 0 u (n+1) + (n+1 : ℕ) * noiseJet 0 u n

theorem hasDerivAt_driftJet {u : ℕ → ℝ → ℝ} {ell : ℝ}
    (hu : ∀ k, HasDerivAt (u k) (u (k+1) ell) ell) (a forcing : ℝ) (n : ℕ) :
    HasDerivAt (fun s => driftJet a forcing s (fun k => u k s) n)
      (driftJet a forcing ell (fun k => u k ell) (n+1)) ell := by
  have hs := (hasDerivAt_sinJet_cosJet hu n).1
  have hn := hasDerivAt_noiseJet hu n 0
  have hm := (hasDerivAt_id ell).fun_mul hn
  cases n with
  | zero =>
    convert ((hs.const_mul a).const_sub forcing).fun_add hm using 1
    · rfl
    · change driftJet _ _ _ _ (Nat.succ 0) = _
      simp only [driftJet, id_eq, Nat.cast_one, zero_add, one_mul]
      ring
  | succ n =>
    have hp := (hasDerivAt_noiseJet hu n 0).const_mul ((n+1 : ℕ) : ℝ)
    convert ((hs.const_mul (-a)).fun_add hm).fun_add hp using 1
    · rfl
    · change driftJet _ _ _ _ n.succ.succ = _
      simp only [driftJet, id_eq, Nat.cast_add, Nat.cast_one]
      ring

/-- Drift forcing in the equation for the `n+1` tilt variation. -/
def driftRemainder (a ell : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  let R := (trigRemainders n).1.eval 0 (fun k => u (k+1))
  let T := (trigRemainders n).2.eval 0 (fun k => u (k+1))
  (-a) * (Real.cos (u 0) * R + Real.sin (u 0) * T) +
    ell * (Real.cos (u 0) * T - Real.sin (u 0) * R) + (n+1 : ℕ) * noiseJet 0 u n

/-- Diffusion forcing in the equation for the `n+1` tilt variation. -/
def noiseRemainder (j : Fin 2) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  let R := (trigRemainders n).1.eval 0 (fun k => u (k+1))
  let T := (trigRemainders n).2.eval 0 (fun k => u (k+1))
  if j = 0 then Real.cos (u 0) * T - Real.sin (u 0) * R
  else Real.cos (u 0) * R + Real.sin (u 0) * T

theorem driftJet_eq_linear_add_remainder (a forcing ell : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    driftJet a forcing ell u (n+1) = (-a * Real.cos (u 0) - ell * Real.sin (u 0)) *
      u (n+1) + driftRemainder a ell u n := by
  simp only [driftJet, driftRemainder, noiseJet, ↓reduceIte, Nat.add_one_ne_zero, sub_zero, sinJet, cosJet]
  ring

theorem noiseJet_eq_linear_add_remainder (j : Fin 2) (u : ℕ → ℝ) (n : ℕ) :
    noiseJet j u (n+1) = (if j = 0 then -Real.sin (u 0) else Real.cos (u 0)) *
      u (n+1) + noiseRemainder j u n := by
  by_cases hj : j = 0 <;>
    simp only [noiseJet, noiseRemainder, hj, ↓reduceIte, Nat.add_one_ne_zero, sub_zero, sinJet, cosJet] <;> ring

@[fun_prop]
private theorem continuous_eval_trigExpression (e : WeightExpression) :
    Continuous (fun u : ℕ → ℝ => e.eval 0 (fun k => u (k+1))) := by
  induction e with
  | const _ | endpoint => exact continuous_const
  | reciprocalDeriv k => exact continuous_apply (k+1)
  | add _ _ he hf => exact he.add hf
  | mul _ _ he hf => exact he.mul hf
  | neg _ he => exact he.neg

@[fun_prop]
theorem continuous_sinJet (n : ℕ) : Continuous (fun u : ℕ → ℝ => sinJet u n) := by
  cases n <;> simp only [sinJet] <;> fun_prop

@[fun_prop]
theorem continuous_cosJet (n : ℕ) : Continuous (fun u : ℕ → ℝ => cosJet u n) := by
  cases n <;> simp only [cosJet] <;> fun_prop

@[fun_prop]
theorem continuous_noiseJet (j : Fin 2) (n : ℕ) : Continuous (fun u : ℕ → ℝ => noiseJet j u n) := by
  by_cases hj : j = 0 <;> simp only [noiseJet, hj, ↓reduceIte] <;> fun_prop

@[fun_prop]
theorem continuous_driftJet (a : ℝ) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ × (ℕ → ℝ) => driftJet a z.1 z.2.1 z.2.2 n) := by
  cases n <;> simp only [driftJet] <;> fun_prop

@[fun_prop]
theorem continuous_driftRemainder (a : ℝ) (n : ℕ) :
    Continuous (fun z : ℝ × (ℕ → ℝ) => driftRemainder a z.1 z.2 n) := by
  have h0 : Continuous (fun z : ℝ × (ℕ → ℝ) => z.2 0) := (continuous_apply 0).comp continuous_snd
  have hcos := Real.continuous_cos.comp h0
  have hsin := Real.continuous_sin.comp h0
  have hR := (continuous_eval_trigExpression (trigRemainders n).1).comp
    (continuous_snd : Continuous (Prod.snd : ℝ × (ℕ → ℝ) → ℕ → ℝ))
  have hT := (continuous_eval_trigExpression (trigRemainders n).2).comp
    (continuous_snd : Continuous (Prod.snd : ℝ × (ℕ → ℝ) → ℕ → ℝ))
  exact ((((hcos.mul hR).add (hsin.mul hT)).const_mul (-a)).add
    (continuous_fst.mul ((hcos.mul hT).sub (hsin.mul hR)))).add
    (((continuous_noiseJet 0 n).comp continuous_snd).const_mul ↑(n+1))

@[fun_prop]
theorem continuous_noiseRemainder (j : Fin 2) (n : ℕ) : Continuous (fun u : ℕ → ℝ => noiseRemainder j u n) := by
  by_cases hj : j = 0 <;> simp only [noiseRemainder, hj, ↓reduceIte] <;> fun_prop

private def UsesJetsBelow (n : ℕ) : WeightExpression → Prop
  | const _ | endpoint => True
  | reciprocalDeriv k => k < n
  | add e f | mul e f => UsesJetsBelow n e ∧ UsesJetsBelow n f
  | neg e => UsesJetsBelow n e

private theorem usesJetsBelow_mono {n m : ℕ} (h : n ≤ m) (e : WeightExpression) :
    UsesJetsBelow n e → UsesJetsBelow m e := by
  induction e with
  | const _ | endpoint => exact id
  | reciprocalDeriv k => exact fun hkn => lt_of_lt_of_le hkn h
  | add e f he hf | mul e f he hf => exact fun hm => ⟨he hm.1, hf hm.2⟩
  | neg e he => exact he

private theorem usesJetsBelow_deriv {n : ℕ} (e : WeightExpression) :
    UsesJetsBelow n e → UsesJetsBelow (n+1) (derivativeWith (const 0) e) := by
  induction e with
  | const _ | endpoint => exact fun _ => trivial
  | reciprocalDeriv k => exact fun hkn => Nat.succ_lt_succ hkn
  | add e f he hf => exact fun h => ⟨he h.1, hf h.2⟩
  | mul e f he hf => exact fun h =>
      ⟨⟨he h.1, usesJetsBelow_mono (Nat.le_succ n) f h.2⟩,
        ⟨usesJetsBelow_mono (Nat.le_succ n) e h.1, hf h.2⟩⟩
  | neg e he => exact he

private theorem trigRemainders_usesJetsBelow (n : ℕ) :
    UsesJetsBelow n (trigRemainders n).1 ∧ UsesJetsBelow n (trigRemainders n).2 := by
  induction n with
  | zero => exact ⟨trivial, trivial⟩
  | succ n h =>
    refine ⟨⟨usesJetsBelow_deriv _ h.1, ⟨Nat.zero_lt_succ n, usesJetsBelow_mono (Nat.le_succ n) _ h.2⟩⟩,
      ⟨usesJetsBelow_deriv _ h.2, ⟨Nat.zero_lt_succ n, Nat.lt_succ_self n, usesJetsBelow_mono (Nat.le_succ n) _ h.1⟩⟩⟩

section Moments

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u : ℕ → ι → Ω → ℝ} {ell : ι → ℝ}

private theorem uniformAbsMoments_eval_of_usesJetsBelow {n : ℕ}
    (h : ∀ k < n, UniformAbsMoments P (u (k+1))) (e : WeightExpression) :
    UsesJetsBelow n e → UniformAbsMoments P (fun i w => e.eval 0 (fun k => u (k+1) i w)) := by
  induction e with
  | const r => exact fun _ => UniformAbsMoments.const r
  | endpoint => exact fun _ => UniformAbsMoments.const 0
  | reciprocalDeriv k => exact h k
  | add e f he hf => exact fun hm => (he hm.1).add (hf hm.2)
  | mul e f he hf => exact fun hm => (he hm.1).mul (hf hm.2)
  | neg e he => exact fun hm => (he hm).neg

/-- If lower positive-order tilt variations have all uniform natural
moments, so do the drift and diffusion forcings for the next equation.
There is no moment hypothesis on the phase itself. -/
theorem uniformAbsMoments_remainders_of_tilt_bound (a : ℝ) (n : ℕ) (R : ℝ) (hR₀ : 0 ≤ R)
    (hphase : ∀ i, AEMeasurable (u 0 i) P) (hell : ∀ i, |ell i| ≤ R)
    (h : ∀ k < n, UniformAbsMoments P (u (k+1))) :
    UniformAbsMoments P (fun i w => driftRemainder a (ell i) (fun k => u k i w) n) ∧
    ∀ j, UniformAbsMoments P (fun i w => noiseRemainder j (fun k => u k i w) n) := by
  have hcos : UniformAbsMoments P (fun i w => Real.cos (u 0 i w)) :=
    UniformAbsMoments.of_bounded (fun i => Real.continuous_cos.measurable.comp_aemeasurable (hphase i))
      zero_le_one (fun _ _ => Real.abs_cos_le_one _)
  have hsin : UniformAbsMoments P (fun i w => Real.sin (u 0 i w)) :=
    UniformAbsMoments.of_bounded (fun i => Real.continuous_sin.measurable.comp_aemeasurable (hphase i))
      zero_le_one (fun _ _ => Real.abs_sin_le_one _)
  have ht : UniformAbsMoments P (fun i (_ : Ω) => ell i) :=
    UniformAbsMoments.of_bounded (fun _ => aemeasurable_const) hR₀ (fun i _ => hell i)
  have hm k (hk : k ≤ n) : UniformAbsMoments P (fun i w => noiseJet 0 (fun j => u j i w) k) := by
    cases k with
    | zero =>
      exact hcos.add (UniformAbsMoments.const (-1))
    | succ k =>
      have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hk
      have hprev m (hm : m < k) := h m (hm.trans hkn)
      have hR := uniformAbsMoments_eval_of_usesJetsBelow hprev _ (trigRemainders_usesJetsBelow k).1
      have hT := uniformAbsMoments_eval_of_usesJetsBelow hprev _ (trigRemainders_usesJetsBelow k).2
      simpa only [noiseJet, ↓reduceIte, Nat.succ_ne_zero, cosJet, sub_eq_add_neg, neg_zero, add_zero] using
        (hcos.mul hT).add (hsin.mul ((h k hkn).add hR)).neg
  have hR := uniformAbsMoments_eval_of_usesJetsBelow h _ (trigRemainders_usesJetsBelow n).1
  have hT := uniformAbsMoments_eval_of_usesJetsBelow h _ (trigRemainders_usesJetsBelow n).2
  have hS := (hcos.mul hR).add (hsin.mul hT)
  have hC := (hcos.mul hT).add (hsin.mul hR).neg
  refine ⟨?_, fun j => ?_⟩
  · simpa only [driftRemainder, sub_eq_add_neg] using
      (((UniformAbsMoments.const (-a)).mul hS).add (ht.mul hC)).add
        ((UniformAbsMoments.const (((n+1 : ℕ) : ℝ))).mul (hm n le_rfl))
  · by_cases hj : j = 0
    · simpa only [noiseRemainder, hj, ↓reduceIte, sub_eq_add_neg] using hC
    · simpa only [noiseRemainder, hj, ↓reduceIte] using hS

theorem uniformAbsMoments_remainders (a : ℝ) (n : ℕ)
    (hphase : ∀ i, AEMeasurable (u 0 i) P) (hell : ∀ i, |ell i| ≤ 1)
    (h : ∀ k < n, UniformAbsMoments P (u (k+1))) :
    UniformAbsMoments P (fun i w => driftRemainder a (ell i) (fun k => u k i w) n) ∧
    ∀ j, UniformAbsMoments P (fun i w => noiseRemainder j (fun k => u k i w) n) :=
  uniformAbsMoments_remainders_of_tilt_bound a n 1 zero_le_one hphase hell h

end Moments

end SineBetaBKT.PhaseHigherVariation
