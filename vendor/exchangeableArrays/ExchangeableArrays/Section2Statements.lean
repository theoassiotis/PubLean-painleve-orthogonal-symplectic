module

public import ExchangeableArrays.Array
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.List
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Conditional

/-! Proposition specifications for the results of Section 2. These proposition definitions introduce no proof assumptions. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

@[expose] public section

universe u

namespace ExchangeableArrays

noncomputable section

instance (k : ℕ) : Countable (Index k) :=
  inferInstanceAs (Countable {J : Finset ℕ // 0 < J.card ∧ J.card ≤ k})

/-- Theorem 2.3 on the canonical law, using the finite-product formulation in Mathlib. -/
def Theorem2_3 : Prop :=
  ∀ (k : ℕ) (_hk : 1 ≤ k) (V : Type u) [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ],
    IsExchangeable μ → ∀ (J : ℕ → Index k),
      Pairwise (fun i j => Disjoint (J i).val (J j).val) →
      ProbabilityTheory.iCondIndepFun exchangeableSigma exchangeableSigma_le
        (fun i a => a (J i)) μ

/-- Lemma 2.5. Disjoint adjacent intervals are independent given the array tail. -/
def Lemma2_5 : Prop :=
  ∀ (k : ℕ) (V : Type u) [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ],
    IsExchangeable μ → ∀ (c : ℕ → ℕ) (J : ℕ → Index k),
      c 0 = 0 → StrictMono c →
      (∀ j, (J j).val = Finset.Ico (c j) (c (j + 1))) →
      ProbabilityTheory.iCondIndepFun tailSigma tailSigma_le (fun i a => a (J i)) μ

/-- Proposition 2.6. The reverse inclusion of σ-algebras holds modulo null events. -/
def Proposition2_6 : Prop :=
  ∀ (k : ℕ) (V : Type u) [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ],
    IsExchangeable μ → ∀ A : Set (Array k V), MeasurableSet[exchangeableSigma] A →
      ∃ B : Set (Array k V), MeasurableSet[tailSigma] B ∧ A =ᵐ[μ] B

/-- The first `d` labels define the reference coordinate for subsets of size `d`. -/
def prefixIndex {k : ℕ} {d : ℕ} (hd : 0 < d) (hdk : d ≤ k) : Index k :=
  ⟨Finset.range d, by simpa using And.intro hd hdk⟩

/-- Extend a real array to the unused indices by zero. -/
def coordinate {k : ℕ} (a : Array k ℝ) (J : Finset ℕ) : ℝ :=
  if h : 0 < J.card ∧ J.card ≤ k then a ⟨J, h⟩ else 0

/-- The unnormalised sum over the `d`-subsets of the first `N` labels. -/
def subsetSum {k : ℕ} (d N : ℕ) (a : Array k ℝ) : ℝ :=
  ∑ J ∈ (Finset.range N).powersetCard d, coordinate a J

/-- The binomially normalised statistic in (23). -/
def uStatistic {k : ℕ} (d N : ℕ) (a : Array k ℝ) : ℝ :=
  subsetSum d N a / (N.choose d : ℝ)

/-- The asymptotically equivalent normalisation in Proposition 2.7. -/
def scaledUStatistic {k : ℕ} (d N : ℕ) (a : Array k ℝ) : ℝ :=
  (d.factorial : ℝ) / (N : ℝ) ^ d * subsetSum d N a

abbrev condLimit {k : ℕ} (μ : Measure (Array k ℝ)) (J : Index k) : Array k ℝ → ℝ :=
  μ[fun a => a J | exchangeableSigma]

def TendstoLp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ) (f : ℕ → Ω → E) (g : Ω → E) : Prop :=
  let q := ENNReal.ofReal p
  (∀ N, MemLp (f N) q μ) ∧ MemLp g q μ ∧
    Tendsto (fun N => eLpNorm (f N - g) q μ) atTop (𝓝 0)

/-- Finite-level conditional-expectation identity in the proof of Proposition 2.7. -/
def UStatisticCondExp : Prop :=
  ∀ (k : ℕ) (μ : Measure (Array k ℝ)) [IsProbabilityMeasure μ],
    IsExchangeable μ → ∀ (N : ℕ) (J : Index k),
      J.val ⊆ Finset.range N → Integrable (fun a => a J) μ →
      uStatistic J.val.card N =ᵐ[μ] μ[fun a => a J | exchangeableAt N]

/-- Proposition 2.7 including its printed integrability provisos. The single
condition `1 ≤ p` includes the `L¹` case and yields `L¹` by monotonicity for `p > 1`. -/
def Proposition2_7 : Prop :=
  ∀ (k : ℕ) (μ : Measure (Array k ℝ)) [IsProbabilityMeasure μ],
    IsExchangeable μ → ∀ (J : Index k) (p : ℝ), 1 ≤ p →
      MemLp (fun a => a J) (ENNReal.ofReal p) μ →
      (∀ᵐ a ∂μ, Tendsto (fun N => scaledUStatistic J.val.card N a) atTop
        (𝓝 (condLimit μ J a))) ∧
      TendstoLp μ p (scaledUStatistic J.val.card) (condLimit μ J)

def mixedAbsProduct {Ω : Type*} {l : ℕ} (r : Fin l → ℝ)
    (f : Fin l → Ω → ℝ) (x : Ω) : ℝ :=
  ∏ j, |f j x| ^ r j

/-- Proposed correction of Proposition 2.8. Each input has an `L¹` moment as
well as the moment of order `∑ r`, encoded by the single maximum. -/
def Proposition2_8 : Prop :=
  ∀ (k l : ℕ) (μ : Measure (Array k ℝ)) [IsProbabilityMeasure μ],
    IsExchangeable μ → ∀ (J : Fin l → Index k) (r : Fin l → ℝ),
      (∀ j, 0 < r j) →
      (∀ j, MemLp (fun a => a (J j)) (ENNReal.ofReal (max 1 (∑ j, r j))) μ) →
      (∀ N, Integrable (mixedAbsProduct r (fun j => uStatistic (J j).val.card N)) μ) ∧
      Integrable (mixedAbsProduct r (fun j => condLimit μ (J j))) μ ∧
      Tendsto (fun N => ∫ a, mixedAbsProduct r (fun j => uStatistic (J j).val.card N) a ∂μ)
        atTop (𝓝 (∫ a, mixedAbsProduct r (fun j => condLimit μ (J j)) a ∂μ))

/-- Proposition 2.9, with one disjoint set for each copy of a factor. The
paper's union condition follows for the canonical blocks and is immaterial to factorisation. -/
def Proposition2_9 : Prop :=
  ∀ (k l : ℕ) (μ : Measure (Array k ℝ)) [IsProbabilityMeasure μ],
    IsExchangeable μ → ∀ (I : Fin l → Index k) (h : Fin l → ℕ),
      0 < ∑ j, h j →
      (∀ j, MemLp (fun a => a (I j)) (∑ j, (h j : ℝ≥0∞)) μ) →
      ∀ (J : (Σ j : Fin l, Fin (h j)) → Index k),
        Pairwise (fun i j => Disjoint (J i).val (J j).val) →
        (∀ j, (J j).val.card = (I j.1).val.card) →
        Integrable (fun a => ∏ j, (condLimit μ (I j) a) ^ h j) μ ∧
        Integrable (fun a => ∏ j, a (J j)) μ ∧
        (∫ a, ∏ j, (condLimit μ (I j) a) ^ h j ∂μ) = ∫ a, ∏ j, a (J j) ∂μ

end

end ExchangeableArrays
