module

public import SymplecticOrthogonal.FinitePowerSums
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Inverse power sums and the proposed statements for Proposition 2.1. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

/-- Keep the first `l` entries of a row, padding at zero when `l > N`.
The padding is irrelevant along the tail of the sequence for each fixed `l`. -/
def finitePrefix {N : ℕ} (l : ℕ) (x : Fin N → ℝ) (j : Fin l) : ℝ :=
  if hj : j.val < N then x ⟨j.val, hj⟩ else 0

def infinitePrefix (l : ℕ) (x : ℕ → ℝ) (j : Fin l) : ℝ := x j.val

/-- The extended sum records finiteness separately from its real-valued realization. -/
def infinitePowerSumENNReal (k : ℕ) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal ((x j)⁻¹ ^ k)

def infinitePowerSum (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  (infinitePowerSumENNReal k x).toReal

def finitePowerVector {N : ℕ} (m : ℕ) (x : Fin N → ℝ) (k : Fin m) : ℝ :=
  finitePowerSum (k.val + 1) x

def infinitePowerVector (m : ℕ) (x : ℕ → ℝ) (k : Fin m) : ℝ :=
  infinitePowerSum (k.val + 1) x

def powerMoment {m : ℕ} (h : Fin m → ℝ) (p : Fin m → ℝ) : ℝ :=
  ∏ k, Real.rpow (p k) (h k)

def momentWeight {m : ℕ} (h : Fin m → ℝ) : ℝ :=
  ∑ k, (k.val + 1 : ℝ) * h k

/-- The setup of Section 2, including (13) and (14). -/
def PowerSumHypotheses (μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ))
    (ν : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  (∀ N, ∀ᵐ x ∂(μ N).toMeasure, StrictMono x ∧ ∀ j, 0 < x j) ∧
  (∀ᵐ x ∂ν.toMeasure, StrictMono x ∧ ∀ j, 0 < x j) ∧
  (∀ l, Tendsto (fun N => (μ N).map (finitePrefix l)) atTop
    (𝓝 (ν.map (infinitePrefix l)))) ∧
  (∫⁻ x, infinitePowerSumENNReal 1 x ∂ν.toMeasure) < ∞ ∧
  Tendsto (fun N => ∫⁻ x, ENNReal.ofReal (finitePowerSum 1 x) ∂(μ N).toMeasure) atTop
    (𝓝 (∫⁻ x, infinitePowerSumENNReal 1 x ∂ν.toMeasure))

/-- (15), with the supremum encoded by one finite upper bound. -/
def HasUniformFirstPowerMoment (μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ))
    (r : ℝ) : Prop :=
  ∃ C : NNReal, ∀ N,
    (∫⁻ x, ENNReal.ofReal (Real.rpow (finitePowerSum 1 x) r) ∂(μ N).toMeasure) ≤ C

/-- Proposition 2.1. The first conclusion includes finiteness of every limit power sum. -/
def Proposition2_1 : Prop :=
  ∀ (μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)) (ν : ProbabilityMeasure (ℕ → ℝ)),
    PowerSumHypotheses μ ν →
    (∀ k : ℕ, ∀ᵐ x ∂ν.toMeasure, infinitePowerSumENNReal (k + 1) x < ∞) ∧
    (∀ m : ℕ, Tendsto (fun N => (μ N).map (finitePowerVector m)) atTop
      (𝓝 (ν.map (infinitePowerVector m)))) ∧
    ∀ (r : ℝ), 1 ≤ r → HasUniformFirstPowerMoment μ r →
      ∀ (m : ℕ) (h : Fin m → ℝ), (∀ k, 0 ≤ h k) → momentWeight h < r →
        (∀ N, Integrable (fun x => powerMoment h (finitePowerVector m x)) (μ N).toMeasure) ∧
        Integrable (fun x => powerMoment h (infinitePowerVector m x)) ν.toMeasure ∧
        Tendsto (fun N => ∫ x, powerMoment h (finitePowerVector m x) ∂(μ N).toMeasure)
          atTop (𝓝 (∫ x, powerMoment h (infinitePowerVector m x) ∂ν.toMeasure))

theorem infinitePowerSumENNReal_le_first_pow (x : ℕ → ℝ) (hx : ∀ j, 0 < x j)
    (k : ℕ) :
    infinitePowerSumENNReal (k + 1) x ≤ infinitePowerSumENNReal 1 x ^ (k + 1) := by
  have hn : ∀ j, 0 ≤ (x j)⁻¹ := fun j => inv_nonneg.mpr (hx j).le
  apply ENNReal.summable.tsum_le_of_sum_le
  intro s
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => pow_nonneg (hn j) _]
  refine (ENNReal.ofReal_le_ofReal (sum_pow_le_pow_sum s (fun j => (x j)⁻¹)
    (fun j _ => hn j) k)).trans ?_
  rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun j _ => hn j),
    ENNReal.ofReal_sum_of_nonneg fun j _ => hn j]
  apply pow_le_pow_left'
  simpa only [infinitePowerSumENNReal, pow_one] using
    (ENNReal.sum_le_tsum (f := fun j : ℕ => ENNReal.ofReal ((x j)⁻¹)) s)

theorem measurable_infinitePowerSumENNReal (k : ℕ) : Measurable (infinitePowerSumENNReal k) := by
  apply Measurable.tsum
  intro j
  exact (((measurable_pi_apply j).inv).pow_const k).ennreal_ofReal

theorem measurable_finitePrefix (N l : ℕ) : Measurable (@finitePrefix N l) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j.val < N
  · simpa only [finitePrefix, dite_eq_left hj] using measurable_pi_apply (⟨j.val, hj⟩ : Fin N)
  · simp only [finitePrefix, dite_eq_right hj]
    exact measurable_const

theorem measurable_infinitePrefix (l : ℕ) : Measurable (infinitePrefix l) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

theorem measurable_finitePowerSum (N k : ℕ) : Measurable (@finitePowerSum N k) := by
  unfold finitePowerSum
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).inv.pow_const k

theorem measurable_finitePowerVector (N m : ℕ) : Measurable (@finitePowerVector N m) :=
  Measurable.of_eval fun j => measurable_finitePowerSum N (j.val + 1)

theorem measurable_infinitePowerSum (k : ℕ) : Measurable (infinitePowerSum k) :=
  ENNReal.measurable_toReal.comp (measurable_infinitePowerSumENNReal k)

theorem measurable_infinitePowerVector (m : ℕ) : Measurable (infinitePowerVector m) :=
  Measurable.of_eval fun j => measurable_infinitePowerSum (j.val + 1)

theorem nonneg_finitePowerSum {N : ℕ} (k : ℕ) (x : Fin N → ℝ)
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ finitePowerSum k x :=
  Finset.sum_nonneg fun j _ => pow_nonneg (inv_nonneg.mpr (hx j)) _

theorem ae_infinitePowerSum_lt_top
    {μ : (N : ℕ) → ProbabilityMeasure (Fin N → ℝ)} {ν : ProbabilityMeasure (ℕ → ℝ)}
    (h : PowerSumHypotheses μ ν) (k : ℕ) :
    ∀ᵐ x ∂ν.toMeasure, infinitePowerSumENNReal (k + 1) x < ∞ := by
  filter_upwards [h.2.1, ae_lt_top (measurable_infinitePowerSumENNReal 1)
    h.2.2.2.1.ne] with x hx hfinite
  exact (infinitePowerSumENNReal_le_first_pow x hx.2 k).trans_lt
    (ENNReal.pow_lt_top hfinite)

end

end SymplecticOrthogonal
