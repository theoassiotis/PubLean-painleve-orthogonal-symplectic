module

public import SineBetaBKT.GaussianFourierIBP
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial structure and uniform moments of the repeated integration-by-parts
weights in §3.1, given the uniform reciprocal-derivative moments of Step 2. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.GaussianIBP

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

/-- All natural absolute moments of a family have a common bound in its parameters. -/
structure UniformAbsMoments {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ι → Ω → ℝ) : Prop where
  aemeasurable : ∀ i, AEMeasurable (X i) μ
  bound : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    Integrable (fun ω => |X i ω| ^ m) μ ∧ (∫ ω, |X i ω| ^ m ∂μ) ≤ C

namespace UniformAbsMoments

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ι → Ω → ℝ}

theorem reindex {κ : Type*} (hX : UniformAbsMoments μ X) (f : κ → ι) :
    UniformAbsMoments μ (fun k => X (f k)) := by
  refine ⟨fun k => hX.aemeasurable (f k), fun m => ?_⟩
  obtain ⟨C, hC, hM⟩ := hX.bound m
  exact ⟨C, hC, fun k => hM (f k)⟩

theorem congr (hX : UniformAbsMoments μ X) (h : ∀ i, X i =ᵐ[μ] Y i) :
    UniformAbsMoments μ Y := by
  refine ⟨fun i => (hX.aemeasurable i).congr (h i), fun m => ?_⟩
  obtain ⟨C, hC, hM⟩ := hX.bound m
  refine ⟨C, hC, fun i => ?_⟩
  have he : (fun w => |X i w| ^ m) =ᵐ[μ] (fun w => |Y i w| ^ m) :=
    (h i).mono fun _ hxy => congrArg (fun x : ℝ => |x| ^ m) hxy
  exact ⟨(hM i).1.congr he, (integral_congr_ae he.symm).trans_le (hM i).2⟩

theorem const [IsProbabilityMeasure μ] (r : ℝ) :
    UniformAbsMoments μ (fun (_ : ι) (_ : Ω) => r) := by
  refine ⟨fun _ => aemeasurable_const, fun m => ⟨|r| ^ m, by positivity, fun _ => ?_⟩⟩
  exact ⟨integrable_const _, by simp⟩

theorem neg (hX : UniformAbsMoments μ X) :
    UniformAbsMoments μ (fun i ω => -X i ω) := by
  exact ⟨fun i => (hX.aemeasurable i).neg, by simpa only [abs_neg] using hX.bound⟩

theorem add (hX : UniformAbsMoments μ X) (hY : UniformAbsMoments μ Y) :
    UniformAbsMoments μ (fun i ω => X i ω + Y i ω) := by
  refine ⟨fun i => (hX.aemeasurable i).add (hY.aemeasurable i), ?_⟩
  intro m
  obtain ⟨CX, hCX, hbX⟩ := hX.bound m
  obtain ⟨CY, hCY, hbY⟩ := hY.bound m
  refine ⟨2 ^ m * (CX + CY), by positivity, fun i => ?_⟩
  obtain ⟨hXi, hIX⟩ := hbX i
  obtain ⟨hYi, hIY⟩ := hbY i
  have hmaj : Integrable (fun ω => 2 ^ m * (|X i ω| ^ m + |Y i ω| ^ m)) μ :=
    (hXi.add hYi).const_mul _
  have hb (ω : Ω) : |X i ω + Y i ω| ^ m ≤
      2 ^ m * (|X i ω| ^ m + |Y i ω| ^ m) := by
    let M := max |X i ω| |Y i ω|
    have h₁ : |X i ω| + |Y i ω| ≤ 2 * M := by
      linarith [le_max_left |X i ω| |Y i ω|, le_max_right |X i ω| |Y i ω|]
    have h₂ : M ^ m ≤ |X i ω| ^ m + |Y i ω| ^ m := by
      dsimp [M]
      rcases le_total |X i ω| |Y i ω| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ (2 * M) ^ m := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans h₁) _
      _ = 2 ^ m * M ^ m := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hMeas : AEStronglyMeasurable (fun ω => |X i ω + Y i ω| ^ m) μ := by
    have h := (hX.aemeasurable i).add (hY.aemeasurable i)
    have hcont : Continuous (fun x : ℝ => |x| ^ m) := by fun_prop
    exact (hcont.measurable.comp_aemeasurable h).aestronglyMeasurable
  have hI : Integrable (fun ω => |X i ω + Y i ω| ^ m) μ :=
    hmaj.mono' hMeas (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (X i ω + Y i ω)) m)]
      exact hb ω)
  refine ⟨hI, (integral_mono hI hmaj hb).trans ?_⟩
  rw [integral_const_mul, integral_add hXi hYi]
  exact mul_le_mul_of_nonneg_left (add_le_add hIX hIY) (by positivity)

theorem mul (hX : UniformAbsMoments μ X) (hY : UniformAbsMoments μ Y) :
    UniformAbsMoments μ (fun i ω => X i ω * Y i ω) := by
  refine ⟨fun i => (hX.aemeasurable i).mul (hY.aemeasurable i), ?_⟩
  intro m
  obtain ⟨CX, hCX, hbX⟩ := hX.bound (2 * m)
  obtain ⟨CY, hCY, hbY⟩ := hY.bound (2 * m)
  refine ⟨(CX + CY) / 2, by positivity, fun i => ?_⟩
  obtain ⟨hXi, hIX⟩ := hbX i
  obtain ⟨hYi, hIY⟩ := hbY i
  have hmaj : Integrable (fun ω => (1 / 2 : ℝ) *
      (|X i ω| ^ (2 * m) + |Y i ω| ^ (2 * m))) μ := (hXi.add hYi).const_mul _
  have hb (ω : Ω) : |X i ω * Y i ω| ^ m ≤ (1 / 2 : ℝ) *
      (|X i ω| ^ (2 * m) + |Y i ω| ^ (2 * m)) := by
    rw [abs_mul, mul_pow, mul_comm 2 m, pow_mul, pow_mul]
    nlinarith [sq_nonneg (|X i ω| ^ m - |Y i ω| ^ m)]
  have hMeas : AEStronglyMeasurable (fun ω => |X i ω * Y i ω| ^ m) μ := by
    have h := (hX.aemeasurable i).mul (hY.aemeasurable i)
    have hcont : Continuous (fun x : ℝ => |x| ^ m) := by fun_prop
    exact (hcont.measurable.comp_aemeasurable h).aestronglyMeasurable
  have hI : Integrable (fun ω => |X i ω * Y i ω| ^ m) μ :=
    hmaj.mono' hMeas (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (X i ω * Y i ω)) m)]
      exact hb ω)
  refine ⟨hI, (integral_mono hI hmaj hb).trans ?_⟩
  rw [integral_const_mul, integral_add hXi hYi]
  linarith

/-- A common standard Gaussian marginal supplies uniform moments of all orders. -/
theorem of_standardGaussian (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) :
    UniformAbsMoments μ X := by
  refine ⟨fun i => (hX i).aemeasurable, ?_⟩
  intro m
  let ν := gaussianReal 0 1
  let f := fun x : ℝ => |x| ^ m
  have hI : Integrable f ν := by
    by_cases hm : m = 0
    · subst m
      simpa only [f, pow_zero] using (integrable_const (μ := ν) (1 : ℝ))
    · have hgauss : HasGaussianLaw (id : ℝ → ℝ) ν := IsGaussian.hasGaussianLaw_id
      have hmem := hgauss.memLp (p := (m : ℝ≥0∞)) (by simp)
      simpa only [f, id_eq, Real.norm_eq_abs] using hmem.integrable_norm_pow hm
  refine ⟨∫ x, f x ∂ν, integral_nonneg (fun _ => by dsimp [f]; positivity), fun i => ?_⟩
  exact ⟨(hX i).integrable_comp hI, ((hX i).integral_comp hI.aestronglyMeasurable).le⟩

theorem of_bounded [IsProbabilityMeasure μ] {C : ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hC : 0 ≤ C) (h : ∀ i ω, |X i ω| ≤ C) :
    UniformAbsMoments μ X := by
  refine ⟨hX, fun m => ⟨C ^ m, pow_nonneg hC m, fun i => ?_⟩⟩
  have hm : AEStronglyMeasurable (fun ω => |X i ω| ^ m) μ := by
    have hc : Continuous (fun x : ℝ => |x| ^ m) := by fun_prop
    exact (hc.measurable.comp_aemeasurable (hX i)).aestronglyMeasurable
  have hpow (ω : Ω) : |X i ω| ^ m ≤ C ^ m :=
    pow_le_pow_left₀ (abs_nonneg _) (h i ω) m
  have hi := integrable_const (μ := μ) (C ^ m)
  have hi' : Integrable (fun ω => |X i ω| ^ m) μ := by
    refine hi.mono' hm (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (X i ω)) m)]
    exact hpow ω
  exact ⟨hi', (integral_mono hi' hi hpow).trans_eq (by simp)⟩

end UniformAbsMoments

/-- An expression in the translated endpoint and the derivatives of 1/L. -/
inductive WeightExpression
  | const : ℝ → WeightExpression
  | endpoint : WeightExpression
  | reciprocalDeriv : ℕ → WeightExpression
  | add : WeightExpression → WeightExpression → WeightExpression
  | mul : WeightExpression → WeightExpression → WeightExpression
  | neg : WeightExpression → WeightExpression

namespace WeightExpression

/-- Substitute the endpoint and reciprocal derivatives in a weight expression. -/
def eval (z : ℝ) (R : ℕ → ℝ) : WeightExpression → ℝ
  | const c => c
  | endpoint => z
  | reciprocalDeriv k => R k
  | add e f => eval z R e + eval z R f
  | mul e f => eval z R e * eval z R f
  | neg e => -eval z R e

/-- Symbolic product differentiation with a supplied derivative for the distinguished input. -/
def derivativeWith (d : WeightExpression) : WeightExpression → WeightExpression
  | const _ => const 0
  | endpoint => d
  | reciprocalDeriv k => reciprocalDeriv (k + 1)
  | add e f => add (derivativeWith d e) (derivativeWith d f)
  | mul e f => add (mul (derivativeWith d e) f) (mul e (derivativeWith d f))
  | neg e => neg (derivativeWith d e)

/-- Differentiate the expression in the translation parameter. -/
def derivative (e : WeightExpression) : WeightExpression := derivativeWith (const 1) e

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_eval_of_jets {Z : ℝ → ℝ} {l : ℝ} {R : ℕ → ℝ → ℝ}
    {d : WeightExpression} (hZ : HasDerivAt Z (d.eval (Z l) (fun k => R k l)) l)
    (hR : ∀ k, HasDerivAt (R k) (R (k + 1) l) l) (e : WeightExpression) :
    HasDerivAt (fun t => e.eval (Z t) (fun k => R k t))
      ((derivativeWith d e).eval (Z l) (fun k => R k l)) l := by
  induction e with
  | const r => simpa only [eval, derivativeWith] using hasDerivAt_const l r
  | endpoint => simpa only [eval, derivativeWith] using hZ
  | reciprocalDeriv k => simpa only [eval, derivativeWith] using hR k
  | add e f he hf => simpa only [eval, derivativeWith] using he.fun_add hf
  | mul e f he hf => simpa only [eval, derivativeWith] using he.fun_mul hf
  | neg e he => simpa only [eval, derivativeWith] using he.fun_neg

theorem hasDerivAt_eval {Z l : ℝ} {R : ℕ → ℝ → ℝ}
    (hR : ∀ k, HasDerivAt (R k) (R (k + 1) l) l) (e : WeightExpression) :
    HasDerivAt (fun t => e.eval (Z + t) (fun k => R k t))
      (e.derivative.eval (Z + l) (fun k => R k l)) l :=
  hasDerivAt_eval_of_jets ((hasDerivAt_id l).const_add Z) hR e

theorem uniformAbsMoments_eval
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hZ : UniformAbsMoments μ Z) (hR : ∀ k, UniformAbsMoments μ (R k)) (e : WeightExpression) :
    UniformAbsMoments μ (fun i ω => e.eval (Z i ω) (fun k => R k i ω)) := by
  induction e with
  | const c => exact UniformAbsMoments.const c
  | endpoint => exact hZ
  | reciprocalDeriv k => exact hR k
  | add e f he hf => exact he.add hf
  | mul e f he hf => exact he.mul hf
  | neg e he => exact he.neg

/-- The actual source weight recurrence expressed as a polynomial in the reciprocal derivatives. -/
def sourceWeight : ℕ → WeightExpression
  | 0 => const 1
  | j + 1 =>
      let ratio := mul (sourceWeight j) (reciprocalDeriv 0)
      add (mul endpoint ratio) (neg ratio.derivative)

/-- With R₀=1/L and its actual jet, the polynomial weight satisfies the source recursion. -/
theorem eval_sourceWeight_succ {Z l : ℝ} {R : ℕ → ℝ → ℝ}
    (hR : ∀ k, HasDerivAt (R k) (R (k + 1) l) l) (j : ℕ) :
    (sourceWeight (j + 1)).eval (Z + l) (fun k => R k l) =
      (Z + l) * ((sourceWeight j).eval (Z + l) (fun k => R k l) * R 0 l) -
        deriv (fun t => (sourceWeight j).eval (Z + t) (fun k => R k t) * R 0 t) l := by
  let ratio := mul (sourceWeight j) (reciprocalDeriv 0)
  have h := (hasDerivAt_eval (Z := Z) hR ratio).deriv
  change deriv (fun t => (sourceWeight j).eval (Z + t) (fun k => R k t) * R 0 t) l =
    ratio.derivative.eval (Z + l) (fun k => R k l) at h
  rw [h]
  simp [sourceWeight, eval, ratio, sub_eq_add_neg]

/-- In particular the source weights have the uniform first moments used in (14). -/
theorem sourceWeight_uniformAbsMoments
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hZ : UniformAbsMoments μ Z) (hR : ∀ k, UniformAbsMoments μ (R k)) (j : ℕ) :
    UniformAbsMoments μ (fun i ω => (sourceWeight j).eval (Z i ω) (fun k => R k i ω)) :=
  uniformAbsMoments_eval hZ hR (sourceWeight j)

end WeightExpression

end SineBetaBKT.GaussianIBP
