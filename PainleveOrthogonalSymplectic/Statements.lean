module

public import PainleveOrthogonalSymplectic.JacobiMoment
public import SymplecticOrthogonal.GroupMoments
public import SymplecticOrthogonal.FinitePowerSums
public import SymplecticOrthogonal.JacobiProjection
public import SymplecticOrthogonal.JacobiOrthogonality
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg


 

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators Classical Matrix Matrix.Norms.Operator Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

open SymplecticOrthogonal

/-- The inverse sum with the standard Bessel kernel of Definition 1.1.
The native inverse-Wishart coordinates are 8 divided by the standard points. -/
def standardBesselInverseSum (ω : InverseWishart.Omega) : ℝ :=
  besselPowerSum 1 ω / 4

def limitStatistic (ω : InverseWishart.Omega) : ℝ :=
  1 + 2 * standardBesselInverseSum ω

def besselMoment (ν : ProbabilityMeasure InverseWishart.Omega) (h : ℂ) : ℂ :=
  ∫ ω, positiveCpow (limitStatistic ω) h ∂ν.toMeasure

def angularMomentIntegrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℝ) (h : ℂ) : ℂ :=
  positiveCpow ‖angularCharacteristic A 0‖ ((s : ℂ) - h) *
    positiveCpow ‖iteratedDeriv 2 (angularCharacteristic A) 0‖ h

def uspMoment (N : ℕ) (s : ℝ) (h : ℂ) : ℂ :=
  ∫ A : Sp N, angularMomentIntegrand (spMatrix A) s h ∂spHaar N

def soMoment (N : ℕ) (s : ℝ) (h : ℂ) : ℂ :=
  ∫ A : SO N, angularMomentIntegrand (soComplexMatrix A) s h ∂soHaar N

def uspPureMoment (N : ℕ) (s : ℝ) : ℝ :=
  ∫ A : Sp N, Real.rpow ‖angularCharacteristic (spMatrix A) 0‖ s ∂spHaar N

def soPureMoment (N : ℕ) (s : ℝ) : ℝ :=
  ∫ A : SO N, Real.rpow ‖angularCharacteristic (soComplexMatrix A) 0‖ s ∂soHaar N

def USpLemma1_6 : Prop :=
  ∀ (N : ℕ) (s : ℝ) (h : ℂ), 0 < N → -(3 / 2 : ℝ) < s → h.re < s + 3 / 2 →
    Integrable (fun A : Sp N => angularMomentIntegrand (spMatrix A) s h) (spHaar N) ∧
    Integrable (fun A : Sp N => Real.rpow ‖angularCharacteristic (spMatrix A) 0‖ s) (spHaar N) ∧
    Integrable (fun x => positiveCpow (jacobiStatistic x) h) (jacobiLaw N (s + 1 / 2) (1 / 2)) ∧
    uspMoment N s h = (uspPureMoment N s : ℂ) * positiveCpow N (2 * h) *
      jacobiMoment N (s + 1 / 2) (1 / 2) h

def SOLemma1_6 : Prop :=
  ∀ (N : ℕ) (s : ℝ) (h : ℂ), 0 < N → -(1 / 2 : ℝ) < s → h.re < s + 1 / 2 →
    Integrable (fun A : SO N => angularMomentIntegrand (soComplexMatrix A) s h) (soHaar N) ∧
    Integrable (fun A : SO N => Real.rpow ‖angularCharacteristic (soComplexMatrix A) 0‖ s) (soHaar N) ∧
    Integrable (fun x => positiveCpow (jacobiStatistic x) h) (jacobiLaw N (s - 1 / 2) (-1 / 2)) ∧
    soMoment N s h = (soPureMoment N s : ℂ) * positiveCpow N (2 * h) *
      jacobiMoment N (s - 1 / 2) (-1 / 2) h

/-- The positive continuous USp prefactor, written with positive Barnes and Gamma arguments. -/
def uspConstant (s : ℝ) : ℝ :=
  Real.rpow 2 (s ^ 2 / 2) *
    Real.sqrt (barnesG (2 + s) ^ 2 / barnesG (3 + 2 * s) *
      (Real.rpow 2 (2 * s + 1) * Real.Gamma (s + 3 / 2) / Real.sqrt Real.pi))

def USpTheorem1_3 : Prop :=
  ∀ (s : ℝ) (h : ℂ) (ν : ProbabilityMeasure InverseWishart.Omega),
    -(3 / 2 : ℝ) < s → h.re < s + 3 / 2 → IsBesselLaw (s + 1 / 2) ν →
    Integrable (fun ω => positiveCpow (limitStatistic ω) h) ν.toMeasure ∧
    Tendsto (fun N : ℕ => uspMoment N s h /
      positiveCpow N ((↑(s * (s + 1) / 2) : ℂ) + 2 * h)) atTop
      (𝓝 ((uspConstant s : ℂ) * besselMoment ν h))

def SOTheorem1_3 : Prop :=
  ∀ (s : ℝ) (h : ℂ) (ν : ProbabilityMeasure InverseWishart.Omega),
    -(1 / 2 : ℝ) < s → h.re < s + 1 / 2 → IsBesselLaw (s - 1 / 2) ν →
    Integrable (fun ω => positiveCpow (limitStatistic ω) h) ν.toMeasure ∧
    Tendsto (fun N : ℕ => soMoment N s h /
      positiveCpow N ((↑(s * (s - 1) / 2) : ℂ) + 2 * h)) atTop
      (𝓝 ((soBarnesConstant s : ℂ) * besselMoment ν h))

def Proposition1_11 : Prop :=
  ∀ (a b : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
    -1 < a → -1 < b → IsBesselLaw a ν →
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N : ℕ => ∫ x, f (jacobiInverseSum x) ∂jacobiLaw N a b)
        atTop (𝓝 (∫ ω, f (4 * standardBesselInverseSum ω) ∂ν.toMeasure))

def jacobiKernel (N : ℕ) (a b : ℝ) : ℝ → ℝ → ℝ :=
  jacobiProjectionKernel a b (jacobiEndpointSqNorm a b) N

/-- The two finite Jacobi diagonal bounds of Lemma 5.1, with the unscaled kernel. -/
def JacobiDiagonalBounds : Prop :=
  ∀ a b : ℝ, -1 < a → -1 < b →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C > (0 : ℝ),
      ∀ N ≥ N₀,
        (∀ x ∈ Ioc 0 (c₀ / (N : ℝ) ^ 2), jacobiKernel N a b x x ≤
          C * (N : ℝ) ^ 2 * Real.rpow ((N : ℝ) ^ 2 * x) a) ∧
        (∀ x ∈ Icc (c₀ / (N : ℝ) ^ 2) (1 / 4), jacobiKernel N a b x x ≤
          C * N / Real.sqrt x)

/-- The standard Bessel diagonal bounds of Lemma 5.1. -/
def BesselDiagonalBounds : Prop :=
  ∀ a > (-1 : ℝ), ∃ C > (0 : ℝ), ∀ u : InverseWishart.Positive,
    InverseWishart.besselKernel a u u ≤ C *
      if (u : ℝ) ≤ 1 then Real.rpow u a else Real.rpow u (-1 / 2)

/-- The finite kernel at standard Bessel scale, with the Jacobian included. -/
def standardScaledJacobiKernel (N : ℕ) (a b : ℝ) (x y : ℝ) : ℝ :=
  let c : ℝ := 4 * (N : ℝ) ^ 2
  (jacobiKernel N a b (x / c) (y / c)) / c

def JacobiHardEdgeKernelLimit : Prop :=
  ∀ a b : ℝ, -1 < a → -1 < b →
    ∀ (ε C : InverseWishart.Positive), ε ≤ C → ∀ η > (0 : ℝ), ∀ᶠ N in atTop,
      ∀ x ∈ Icc ε C, ∀ y ∈ Icc ε C,
        |standardScaledJacobiKernel N a b x y - InverseWishart.besselKernel a x y| ≤ η

def jacobiLaplaceAtHalf (N : ℕ) (a b : ℝ) : ℝ → ℝ :=
  laplace (jacobiLaw N a b) fun x => jacobiInverseSum x / 2

def isNonnegativeInteger (a : ℝ) : Prop := ∃ m : ℕ, a = m

def rho (a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  1 + Real.rpow x (a + 1 - k) * if isNonnegativeInteger a then |Real.log x| else 1

def sigmaIntegral (σ : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, σ t / t

def sigmaTau (σ : ℝ → ℝ) (z : ℝ) : ℝ := Real.exp (sigmaIntegral σ z)

def SigmaIIIEquation (a : ℝ) (σ : ℝ → ℝ) : Prop :=
  ∀ t > 0, (t * iteratedDeriv 2 σ t) ^ 2 +
    4 * (deriv σ t + 1) ^ 2 * (t * deriv σ t - σ t) -
    (a * deriv σ t + a + 1 / 2) ^ 2 = 0

/-- Proposition 1.8 using (24) to express the leading factor via σ. -/
def Proposition1_8 (σ : ℝ → ℝ → ℝ) : Prop :=
  ∀ a : ℝ, -1 < a →
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ δ : ℕ → ℝ,
      (∀ j, δ j ∈ Ioo 0 1) ∧
      ∀ b : ℝ, -1 < b → ∃ correction : ℕ → ℝ → ℝ,
        (∀ N : ℕ, 0 < N → ∀ z > 0,
          IntervalIntegrable (correction N) volume 0 z ∧
          IntervalIntegrable (fun x => (∫ t in (0 : ℝ)..x, correction N t) / x) volume 0 z ∧
          IntervalIntegrable (fun x => (σ a x + x) / x) volume 0 z ∧
          jacobiLaplaceAtHalf N a b z =
            Real.exp (∫ x in (0 : ℝ)..z, (σ a x + x) / x) *
            Real.exp (∫ x in (0 : ℝ)..z, (∫ t in (0 : ℝ)..x, correction N t) / x)) ∧
        (∀ N ≥ N₀, ContDiffOn ℝ ⊤ (correction N) (Ioi 0)) ∧
        ∀ j : ℕ, ∃ C > (0 : ℝ), ∀ N ≥ N₀, ∀ x ∈ Ioc 0 (δ j),
          |iteratedDeriv j (correction N) x| ≤
            C * (rho a (j + 1) x / (N : ℝ)) * (1 + 1 / (N : ℝ))

def sigmaExpansion (a : ℝ) (c : ℕ → ℝ) (d : ℕ → ℕ → ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 (M + 1), c k * x ^ k) +
    ∑ l ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.Icc l (M + 1),
      d k l * (if isNonnegativeInteger a then Real.log x ^ l else 1) *
        Real.rpow x ((k : ℝ) + l * a)

def sigmaExpansionError (a : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  if isNonnegativeInteger a then
    max (|Real.log x| ^ (M + 2) * Real.rpow x (a + M + 2)) (x ^ (M + 2))
  else max (Real.rpow x ((a + 1) * (M + 2))) (x ^ (M + 2))

def Proposition1_9 (σ : ℝ → ℝ → ℝ) : Prop :=
  ∀ a : ℝ, -1 < a →
    ∃ (δ : ℝ) (c : ℕ → ℝ) (d : ℕ → ℕ → ℝ), δ ∈ Ioo 0 1 ∧
      ∀ M : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
        |σ a x - sigmaExpansion a c d M x| ≤ C * sigmaExpansionError a M x

def sigmaLeading (a x : ℝ) : ℝ :=
  if a = 0 then x / 2 * (Real.log (x / 2) + 3 * Real.eulerMascheroniConstant - 3)
  else
    let coeff : ℝ :=
      if isNonnegativeInteger a then (-1 : ℝ) ^ ⌊a⌋₊ * Real.log x
      else Real.pi / Real.sin (Real.pi * a)
    x * (-(1 + 2 * a) / (2 * a)) +
      coeff * Real.rpow x (a + 1) * Real.rpow 2 (-a - 1) /
        (Real.Gamma (1 + a) ^ 2 * Real.Gamma (2 + a))

def sigmaLeadingError (a x : ℝ) : ℝ :=
  if a = 0 then x ^ 2 * |Real.log x| ^ 2
  else if isNonnegativeInteger a then x ^ 2
  else max (x ^ 2) (Real.rpow x (2 * a + 2))

def Proposition1_10 (σ : ℝ → ℝ → ℝ) : Prop :=
  ∀ a : ℝ, -1 < a →
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |σ a x - sigmaLeading a x| ≤ C * sigmaLeadingError a x

def momentOrder (h : ℂ) : ℕ :=
  if h.re < 0 then 0 else ⌊h.re⌋₊ + 1

theorem re_lt_momentOrder (h : ℂ) : h.re < (momentOrder h : ℝ) := by
  unfold momentOrder
  split_ifs with hneg
  · simpa using hneg
  · simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one h.re

/-- The integrable identity in Theorem 1.5, expressed for the single Jacobi parameter
and then specialized to the two groups. -/
def PainleveMomentIdentity (a : ℝ) (σ : ℝ → ℝ) : Prop :=
  ∀ (ν : ProbabilityMeasure InverseWishart.Omega) (h : ℂ), IsBesselLaw a ν →
    h.re < a + 1 →
    Integrable (fun ω => positiveCpow (limitStatistic ω) h) ν.toMeasure ∧
    IntegrableOn (fun z : ℝ =>
      positiveCpow z ((momentOrder h : ℂ) - h - 1) *
        ((iteratedDeriv (momentOrder h) (sigmaTau σ) z : ℝ) : ℂ)) (Ioi 0) ∧
    besselMoment ν h = laplaceMoment (sigmaTau σ) h (momentOrder h)

abbrev RHMatrix := Matrix (Fin 2) (Fin 2) ℂ

def rhRayAngle (j : Fin 3) : ℝ :=
  ![2 * Real.pi / 3, Real.pi, -2 * Real.pi / 3] j

def rhRayDir (j : Fin 3) : ℂ :=
  Complex.exp ((rhRayAngle j : ℂ) * Complex.I)

def rhRay (j : Fin 3) : Set ℂ :=
  {z | ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * rhRayDir j}

def rhDomain : Set ℂ := {z | z ≠ 0 ∧ ∀ j : Fin 3, z ∉ rhRay j}

def rhLower (c : ℂ) : RHMatrix := !![1, 0; c, 1]

def rhUpper (c : ℂ) : RHMatrix := !![1, c; 0, 1]

def rhDiagonal (c d : ℂ) : RHMatrix := !![c, 0; 0, d]

def rhPhase (a : ℝ) : ℂ := Complex.exp ((↑(Real.pi * a) : ℂ) * Complex.I)

def rhJump (a : ℝ) (j : Fin 3) : RHMatrix :=
  ![rhLower (rhPhase a), !![0, 1; -1, 0], rhLower (rhPhase (-a))] j

/-- The rays in Figure 1 are oriented towards zero. Positive traces are on their left. -/
def rhSide (j : Fin 3) (ξ : ℂ) (plus : Bool) : Set ℂ :=
  rhDomain ∩ {z | 0 <
    (if plus then -1 else 1) * ((star (rhRayDir j)) * (z - ξ)).im}

def rhTrace (Ψ : ℂ → RHMatrix) (j : Fin 3) (ξ : ℂ) (plus : Bool) (V : RHMatrix) : Prop :=
  Tendsto Ψ (𝓝[rhSide j ξ plus] ξ) (𝓝 V)

/-- The Cauchy factor in RHP 2.1(d), equation (30). -/
def rhOriginCauchy (a x : ℝ) (ξ : ℂ) : ℂ :=
  Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I) *
    ∫ u : ℝ in Iio 0, ((Real.rpow (-u) a * Real.exp (u + 2 * x / u) : ℝ) : ℂ) /
      ((u : ℂ) - ξ)

def rhSectorFactor (a : ℝ) (ξ : ℂ) : RHMatrix :=
  if 2 * Real.pi / 3 < ξ.arg then rhLower (-rhPhase a)
  else if ξ.arg < -2 * Real.pi / 3 then rhLower (rhPhase (-a))
  else 1

def rhOriginFactor (a x : ℝ) (ξ : ℂ) : RHMatrix :=
  rhUpper (rhOriginCauchy a x ξ) *
    rhDiagonal (Complex.exp ((x : ℂ) / ξ)) (Complex.exp (-(x : ℂ) / ξ)) *
    rhDiagonal (ξ ^ ((a : ℂ) / 2)) (ξ ^ (-(a : ℂ) / 2)) *
    rhSectorFactor a ξ

/-- Right inverse of the explicit factors in (29). -/
def rhInfinityNormalizer (ξ : ℂ) : RHMatrix :=
  rhDiagonal (Complex.exp (-(ξ ^ (1 / 2 : ℂ)))) (Complex.exp (ξ ^ (1 / 2 : ℂ))) *
    ((↑((Real.sqrt 2)⁻¹) : ℂ) • !![1, -Complex.I; -Complex.I, 1]) *
    rhDiagonal (ξ ^ (1 / 4 : ℂ)) (ξ ^ (-1 / 4 : ℂ))

/-- RHP 2.1. A function is extended by zero on the excluded rays for uniqueness. -/
structure ModelRH (a x : ℝ) (Ψ : ℂ → RHMatrix) (C₁ : RHMatrix) : Prop where
  analytic : AnalyticOnNhd ℂ Ψ rhDomain
  extension : ∀ ξ ∉ rhDomain, Ψ ξ = 0
  jumps : ∀ (j : Fin 3) (ξ : ℂ), ξ ∈ rhRay j →
    ∃ m p : RHMatrix, rhTrace Ψ j ξ false m ∧ rhTrace Ψ j ξ true p ∧
      p = m * rhJump a j
  infinity : ∃ (R C : ℝ), 0 < R ∧ 0 < C ∧
    ∀ ξ ∈ rhDomain, R ≤ ‖ξ‖ →
      ‖Ψ ξ * rhInfinityNormalizer ξ - 1 - ξ⁻¹ • C₁‖ ≤ C / ‖ξ‖ ^ 2
  origin : ∃ (δ : ℝ) (A : ℂ → RHMatrix), 0 < δ ∧
    AnalyticOnNhd ℂ A (Metric.ball 0 δ) ∧
    (∀ ξ ∈ Metric.ball 0 δ, (A ξ).det = 1) ∧
    (∀ ξ ∈ rhDomain ∩ Metric.ball 0 δ, Ψ ξ = A ξ * rhOriginFactor a x ξ)

def ModelRHWellPosed : Prop :=
  ∀ a > (-1 : ℝ), ∀ x > (0 : ℝ),
    ∃! sol : (ℂ → RHMatrix) × RHMatrix, ModelRH a x sol.1 sol.2

/-- Equation (10), with both real and imaginary parts specified by complex equality. -/
def IsModelSigma (a : ℝ) (σ : ℝ → ℝ) : Prop :=
  ∀ x > 0, ∃ (Ψ : ℂ → RHMatrix) (C₁ : RHMatrix), ModelRH a x Ψ C₁ ∧
    (σ x : ℂ) = -(Complex.I / 2) * C₁ 0 1 + (1 - 4 * (a : ℂ) ^ 2) / 16 - x

def Theorem1_5For (σ : ℝ → ℝ → ℝ) : Prop :=
  ModelRHWellPosed ∧
  ∀ a > (-1 : ℝ), IsModelSigma a (σ a) ∧
    AnalyticOnNhd ℝ (σ a) (Ioi 0) ∧ SigmaIIIEquation a (σ a) ∧
    (∀ z > 0, IntervalIntegrable (fun x => σ a x / x) volume 0 z) ∧
    PainleveMomentIdentity a (σ a)

def Theorem1_5 : Prop := ∃ σ : ℝ → ℝ → ℝ, Theorem1_5For σ

/-- The paper's common distinguished solution is used throughout the two strands. -/
def MainStatements : Prop :=
  BesselLawExists ∧ BesselOrderedLaw ∧
  USpLemma1_6 ∧ SOLemma1_6 ∧ USpTheorem1_3 ∧ SOTheorem1_3 ∧ Proposition1_11 ∧
    ∃ σ : ℝ → ℝ → ℝ, Theorem1_5For σ ∧
      Proposition1_8 σ ∧ Proposition1_9 σ ∧ Proposition1_10 σ

end

end PainleveOrthogonalSymplectic
