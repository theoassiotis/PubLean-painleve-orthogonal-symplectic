module

public import SymplecticOrthogonal.GroupMoments
public import SymplecticOrthogonal.Painleve

/-! Source-facing targets for Corollaries 1.8 and 1.12 with proposed corrections. -/

open Filter MeasureTheory
open scoped BigOperators Topology

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

def uspRatio (N k : ℕ) (s : ℝ) : ℝ :=
  uspJointMoment N (s - 2) (fun j : Fin k => if j.val + 1 = k then 2 else 0) /
    ((N : ℝ) ^ (2 * k) * uspJointMoment N s (fun j : Fin 0 => j.elim0))

def soRatio (N k : ℕ) (s : ℝ) : ℝ :=
  soJointMoment N (s - 2) (fun j : Fin k => if j.val + 1 = k then 2 else 0) /
    ((N : ℝ) ^ (2 * k) * soJointMoment N s (fun j : Fin 0 => j.elim0))

/-- Corollary 1.8 with the proposed normalization by the pure Haar moment and
by the derivative power of `N`. -/
def Corollary1_8 : Prop :=
  (∀ s : ℝ, 1 / 2 < s →
    Tendsto (fun N : ℕ => uspRatio N 2 s) atTop
      (𝓝 (4 * (2 * s ^ 3 + 5 * s ^ 2 + 2 * s - 2) /
        ((2 * s + 1) * (2 * s - 1) * (2 * s + 3)))) ∧
    Tendsto (fun N : ℕ => uspRatio N 4 s) atTop
      (𝓝 (16 * (4 * s ^ 6 + 56 * s ^ 5 + 307 * s ^ 4 + 806 * s ^ 3 +
        967 * s ^ 2 + 380 * s + 36) /
        ((2 * s + 1) ^ 2 * (2 * s + 7) * (2 * s + 5) * (2 * s + 3) * (2 * s - 1))))) ∧
  ∀ s : ℝ, 3 / 2 < s →
    Tendsto (fun N : ℕ => soRatio N 2 s) atTop
      (𝓝 (4 * (2 * s ^ 3 - s ^ 2 - 2 * s - 1) /
        ((2 * s - 1) * (2 * s - 3) * (2 * s + 1)))) ∧
    Tendsto (fun N : ℕ => soRatio N 4 s) atTop
      (𝓝 (16 * (4 * s ^ 6 + 32 * s ^ 5 + 87 * s ^ 4 + 58 * s ^ 3 -
        109 * s ^ 2 - 108 * s + 72) /
        ((2 * s - 1) ^ 2 * (2 * s + 5) * (2 * s + 3) * (2 * s + 1) * (2 * s - 3))))

def polynomialCharacteristic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℝ) : ℝ :=
  ((1 - (z : ℂ) • A).det).re

def uspPolynomialMoment (N s k : ℕ) : ℝ :=
  ∫ A : Sp N, iteratedDeriv k (polynomialCharacteristic (spMatrix A)) 1 ^ s ∂spHaar N

def soPolynomialMoment (N s k : ℕ) : ℝ :=
  ∫ A : SO N, iteratedDeriv k (polynomialCharacteristic (soComplexMatrix A)) 1 ^ s ∂soHaar N

/-- The right-hand side of Corollary 1.12 uses one expectation for each tuple of
elementary symmetric functions of the same Bessel configuration. -/
def polynomialDerivativeConstant (s k : ℕ) (ν : ProbabilityMeasure InverseWishart.Omega) : ℝ :=
  ∑ j : Fin s → Fin (k / 2 + 1),
    (∏ i, (Nat.factorial k : ℝ) /
      (4 ^ (j i).val * (Nat.factorial (k - 2 * (j i).val) : ℝ))) *
    (∫ ω, ∏ i, besselElementary (j i).val ω ∂ν.toMeasure)

def PolynomialDerivativeConstantIntegrable (s k : ℕ)
    (ν : ProbabilityMeasure InverseWishart.Omega) : Prop :=
  ∀ j : Fin s → Fin (k / 2 + 1),
    Integrable (fun ω => ∏ i, besselElementary (j i).val ω) ν.toMeasure

/-- Corollary 1.12 with the joint elementary moment. The endpoint Laplace
evaluation is a separate proof obligation. -/
def Corollary1_12 : Prop :=
  ∀ (s k : ℕ), 0 < s → 0 < k →
    (∀ ν : ProbabilityMeasure InverseWishart.Omega, IsBesselLaw ((s : ℝ) + 1 / 2) ν →
      PolynomialDerivativeConstantIntegrable s k ν ∧
      Tendsto (fun N : ℕ => uspPolynomialMoment N s k /
        Real.rpow (N : ℝ) ((s : ℝ) * (s + 1) / 2 + (k : ℝ) * s)) atTop
        (𝓝 (uspBarnesConstant s * polynomialDerivativeConstant s k ν))) ∧
    ∀ ν : ProbabilityMeasure InverseWishart.Omega, IsBesselLaw ((s : ℝ) - 1 / 2) ν →
      PolynomialDerivativeConstantIntegrable s k ν ∧
      Tendsto (fun N : ℕ => soPolynomialMoment N s k /
        Real.rpow (N : ℝ) ((s : ℝ) * (s - 1) / 2 + (k : ℝ) * s)) atTop
        (𝓝 (soBarnesConstant s * polynomialDerivativeConstant s k ν))

end

end SymplecticOrthogonal
