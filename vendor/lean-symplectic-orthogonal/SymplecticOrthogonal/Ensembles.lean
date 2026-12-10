module

public import SymplecticOrthogonal.PowerSums
public import InverseWishart.Kernels
public import Mathlib.Order.Interval.Finset.Nat

/-! The Jacobi and Bessel conventions for Proposition 2.5 and Proposition 1.4. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

def jacobiChamber (N : ℕ) : Set (Fin N → ℝ) :=
  {x | Monotone x ∧ ∀ j, x j ∈ Ioo (0 : ℝ) 1}

def jacobiLaw (N : ℕ) (a b : ℝ) : Measure (Fin N → ℝ) :=
  InverseWishart.normalize ((volume.restrict (jacobiChamber N)).withDensity fun x =>
    ENNReal.ofReal (InverseWishart.vandermonde x ^ 2 *
      ∏ j, Real.rpow (x j) a * Real.rpow (1 - x j) b))

/-- Native inverse-Wishart coordinates are the reciprocals `8/x` of
standard Bessel points. The paper's moment formulas use the points `x/4`. -/
def IsBesselLaw (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega) : Prop :=
  InverseWishart.HasDeterminantalPositiveSpectrum ν (InverseWishart.inverseBesselKernel a)

def besselPoint (ω : InverseWishart.Omega) (j : ℕ) : ℝ :=
  2 / InverseWishart.alphaPlus ω j

def besselPowerSum (k : ℕ) (ω : InverseWishart.Omega) : ℝ :=
  infinitePowerSum k (besselPoint ω)

/-- Definition 1.2 with the quarter-scale Bessel points used in the moment formulas. -/
def BesselLawExists : Prop :=
  ∀ a : ℝ, -1 < a → ∃ ν : ProbabilityMeasure InverseWishart.Omega, IsBesselLaw a ν

def BesselOrderedLaw : Prop :=
  ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega), -1 < a → IsBesselLaw a ν →
    (∀ᵐ ω ∂ν.toMeasure, StrictMono (besselPoint ω) ∧
      (∀ j, 0 < besselPoint ω j) ∧ infinitePowerSumENNReal 1 (besselPoint ω) < ∞) ∧
    ∀ ν' : ProbabilityMeasure InverseWishart.Omega, IsBesselLaw a ν' →
      ν.map besselPoint = ν'.map besselPoint

/-- The Jacobi density has total mass one after normalization. -/
def JacobiIsProbability : Prop :=
  ∀ (N : ℕ) (a b : ℝ), -1 < a → -1 < b → IsProbabilityMeasure (jacobiLaw N a b)

def JacobiOrderedHardEdge : Prop :=
  ∀ (a b : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
    0 < a → -1 < b → IsBesselLaw a ν →
    ∀ (l : ℕ) (f : BoundedContinuousFunction (Fin l → ℝ) ℝ),
      Tendsto (fun N : ℕ => ∫ x, f (finitePrefix l (fun j => (N : ℝ) ^ 2 * x j))
        ∂jacobiLaw N a b) atTop (𝓝 (∫ ω, f (infinitePrefix l (besselPoint ω)) ∂ν.toMeasure))

def JacobiFirstInverseMean : Prop :=
  ∀ (N : ℕ) (a b : ℝ), 0 < a → -1 < b →
    Integrable (finitePowerSum 1) (jacobiLaw N a b) ∧
    (∫ x, finitePowerSum 1 x ∂jacobiLaw N a b) = (N : ℝ) * (N + a + b) / a

def JacobiUniformInverseMean : Prop :=
  ∀ (a b r : ℝ), 0 < a → -1 < b → 1 ≤ r → r < a + 1 →
    ∃ C : NNReal, ∀ N : ℕ,
      (∫⁻ x, ENNReal.ofReal (Real.rpow (scaledJacobiPowerSum 1 x) r) ∂jacobiLaw N a b) ≤ C

def BesselFirstInverseMean : Prop :=
  ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega), 0 < a → IsBesselLaw a ν →
    (∫⁻ ω, infinitePowerSumENNReal 1 (besselPoint ω) ∂ν.toMeasure) = ENNReal.ofReal (1 / a)

/-- Proposition 2.5 with the scaled Jacobi powers and with the paper's strict
integer threshold encoded by the existence of an integer strictly below `a+1`. -/
def Proposition2_5 : Prop :=
  ∀ (a b : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
    0 < a → -1 < b → IsBesselLaw a ν →
    ∀ (m : ℕ),
      (∀ f : BoundedContinuousFunction (Fin m → ℝ) ℝ,
        Tendsto (fun N : ℕ => ∫ x, f (fun k => scaledJacobiPowerSum (k.val + 1) x)
          ∂jacobiLaw N a b) atTop (𝓝 (∫ ω, f (fun k => besselPowerSum (k.val + 1) ω)
          ∂ν.toMeasure))) ∧
      ∀ h : Fin m → ℝ, (∀ k, 0 ≤ h k) →
        (∃ r : ℕ, momentWeight h < (r : ℝ) ∧ (r : ℝ) < a + 1) →
        (∀ N : ℕ, Integrable (fun x => powerMoment h (fun k =>
          scaledJacobiPowerSum (k.val + 1) x)) (jacobiLaw N a b)) ∧
        Integrable (fun ω => powerMoment h (fun k => besselPowerSum (k.val + 1) ω))
          ν.toMeasure ∧
        Tendsto (fun N : ℕ => ∫ x, powerMoment h (fun k =>
          scaledJacobiPowerSum (k.val + 1) x) ∂jacobiLaw N a b) atTop
          (𝓝 (∫ ω, powerMoment h (fun k => besselPowerSum (k.val + 1) ω) ∂ν.toMeasure))

def finiteElementary {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.powersetCard k, ∏ j ∈ S, x j

def besselElementary (k : ℕ) (ω : InverseWishart.Omega) : ℝ :=
  ∑' S : {S : Finset ℕ // S.card = k}, ∏ j ∈ S.val, (besselPoint ω j)⁻¹

def elementaryMoment {N m : ℕ} (h : Fin m → ℕ) (x : Fin N → ℝ) : ℝ :=
  ∏ k, finiteElementary (k.val + 1) (fun j => (x j)⁻¹) ^ h k

def besselElementaryMoment {m : ℕ} (h : Fin m → ℕ) (ω : InverseWishart.Omega) : ℝ :=
  ∏ k, besselElementary (k.val + 1) ω ^ h k

def elementaryWeight {m : ℕ} (h : Fin m → ℕ) : ℕ :=
  ∑ k, (k.val + 1) * h k

/-- Proposition 1.4 with the proposed forward-difference prefactor `1 / Q!`.
The `m+1` positive orders are indexed by `Fin (m+1)`. -/
def Proposition1_4 : Prop :=
  ∀ (m : ℕ) (a : ℝ) (h : Fin (m + 1) → ℕ) (ν : ProbabilityMeasure InverseWishart.Omega),
    0 < a → IsBesselLaw a ν → h (Fin.last m) ≠ 0 →
    (∑ k, (h k : ℝ)) < a + 1 →
    let Q := elementaryWeight h
    Integrable (besselElementaryMoment h) ν.toMeasure ∧
    (∀ j ∈ Finset.Icc (m + 1) Q, Integrable (elementaryMoment h)
      (InverseWishart.laguerreEigenvalueLaw a j)) ∧
    (∫ ω, besselElementaryMoment h ω ∂ν.toMeasure) =
      (1 / (Nat.factorial Q : ℝ)) *
        ∑ j ∈ Finset.Icc (m + 1) Q, (-1 : ℝ) ^ (Q + j) * (Nat.choose Q j : ℝ) *
          (∫ x, elementaryMoment h x ∂InverseWishart.laguerreEigenvalueLaw a j)

end

end SymplecticOrthogonal
