module

public import SymplecticOrthogonal.Ensembles
public import SymplecticOrthogonal.Groups
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! The joint characteristic-polynomial moments of Section 1.2. -/

open Filter MeasureTheory
open scoped BigOperators Topology

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

def angularCharacteristic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (θ : ℝ) : ℂ :=
  (1 - Complex.exp (-Complex.I * (θ : ℂ)) • A).det

def angularJointIntegrand {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (A : Matrix ι ι ℂ) (h₀ : ℝ) (h : Fin m → ℝ) : ℝ :=
  Real.rpow ‖angularCharacteristic A 0‖ h₀ *
    ∏ k, Real.rpow ‖iteratedDeriv (k.val + 1) (angularCharacteristic A) 0‖ (h k)

def uspJointMoment {m : ℕ} (N : ℕ) (h₀ : ℝ) (h : Fin m → ℝ) : ℝ :=
  ∫ A : Sp N, angularJointIntegrand (spMatrix A) h₀ h ∂spHaar N

def soJointMoment {m : ℕ} (N : ℕ) (h₀ : ℝ) (h : Fin m → ℝ) : ℝ :=
  ∫ A : SO N, angularJointIntegrand (soComplexMatrix A) h₀ h ∂soHaar N

/-- The Barnes Weierstrass series on the positive real axis. The same series
is used by `JointMoments.barnesG`. -/
def barnesG (x : ℝ) : ℝ :=
  let u := x - 1
  Real.exp (u / 2 * Real.log (2 * Real.pi) -
    ((1 + Real.eulerMascheroniConstant) * u ^ 2 + u) / 2 +
    ∑' n : ℕ, (((n : ℝ) + 1) * Real.log (1 + u / ((n : ℝ) + 1)) -
      u + u ^ 2 / (2 * ((n : ℝ) + 1))))

def uspBarnesConstant (s : ℝ) : ℝ :=
  Real.rpow 2 (s ^ 2 / 2) * barnesG (1 + s) * Real.sqrt (Real.Gamma (1 + s)) /
    Real.sqrt (barnesG (1 + 2 * s) * Real.Gamma (1 + 2 * s))

def soBarnesConstant (s : ℝ) : ℝ :=
  Real.rpow 2 (s ^ 2 / 2) * barnesG (1 + s) * Real.sqrt (Real.Gamma (1 + 2 * s)) /
    Real.sqrt (barnesG (1 + 2 * s) * Real.Gamma (1 + s))

/-- A partition into ones and twos is determined by its number `j` of twos. -/
def derivativeLimit (k : ℕ) (ω : InverseWishart.Omega) : ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    (Nat.factorial k : ℝ) / (4 ^ j * (Nat.factorial (k - 2 * j) : ℝ)) *
      besselElementary j ω

def derivativeLimitMoment {m : ℕ} (h : Fin m → ℝ) (ω : InverseWishart.Omega) : ℝ :=
  ∏ k, Real.rpow (derivativeLimit (k.val + 1) ω) (h k)

def USpLimit {m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ)
    (ν : ProbabilityMeasure InverseWishart.Omega) : Prop :=
  let s := h₀ + ∑ k, h k
  Integrable (derivativeLimitMoment h) ν.toMeasure ∧
  Tendsto (fun N : ℕ => uspJointMoment N h₀ h /
    Real.rpow (N : ℝ) (s * (s + 1) / 2 + momentWeight h)) atTop
    (𝓝 (uspBarnesConstant s * ∫ ω, derivativeLimitMoment h ω ∂ν.toMeasure))

def SOLimit {m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ)
    (ν : ProbabilityMeasure InverseWishart.Omega) : Prop :=
  let s := h₀ + ∑ k, h k
  Integrable (derivativeLimitMoment h) ν.toMeasure ∧
  Tendsto (fun N : ℕ => soJointMoment N h₀ h /
    Real.rpow (N : ℝ) (s * (s - 1) / 2 + momentWeight h)) atTop
    (𝓝 (soBarnesConstant s * ∫ ω, derivativeLimitMoment h ω ∂ν.toMeasure))

/-- Theorem 1.3, unitary symplectic part. -/
def Theorem1_3_USp : Prop :=
  ∀ (m : ℕ) (h₀ : ℝ) (h : Fin m → ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
    0 ≤ h₀ → (∀ k, 0 ≤ h k) → IsBesselLaw (h₀ + (∑ k, h k) + 1 / 2) ν →
    USpLimit h₀ h ν

/-- Theorem 1.3, even special orthogonal part. -/
def Theorem1_3_SO : Prop :=
  ∀ (m : ℕ) (h₀ : ℝ) (h : Fin m → ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
    1 / 2 < h₀ → (∀ k, 0 ≤ h k) → IsBesselLaw (h₀ + (∑ k, h k) - 1 / 2) ν →
    SOLimit h₀ h ν

/-- Corollary 1.10, with integer derivative exponents and all nonnegative `h₀`. -/
def Corollary1_10 : Prop :=
  ∀ (m : ℕ) (h₀ : ℝ) (h : Fin m → ℕ) (ν : ProbabilityMeasure InverseWishart.Omega),
    0 ≤ h₀ → IsBesselLaw (h₀ + (∑ k, (h k : ℝ)) - 1 / 2) ν →
    SOLimit h₀ (fun k => (h k : ℝ)) ν

end

end SymplecticOrthogonal
