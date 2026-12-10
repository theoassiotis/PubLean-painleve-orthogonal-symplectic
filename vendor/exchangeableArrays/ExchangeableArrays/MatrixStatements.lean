module

public import ExchangeableArrays.Section2Statements
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Proposed declarations for Section 2.2 and Theorem 1.7. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace ExchangeableArrays

noncomputable section

/-- Infinite Hermitian matrices have the measurable structure induced by their entries. -/
abbrev InfiniteHermitian := {H : Matrix ℕ ℕ ℂ // H.IsHermitian}

def corner (N : ℕ) (H : InfiniteHermitian) : Matrix (Fin N) (Fin N) ℂ :=
  H.val.submatrix Fin.val Fin.val

theorem corner_isHermitian (N : ℕ) (H : InfiniteHermitian) : (corner N H).IsHermitian :=
  H.property.submatrix Fin.val

def matrixRelabel (σ : Equiv.Perm ℕ) (H : InfiniteHermitian) : InfiniteHermitian :=
  ⟨H.val.submatrix σ σ, by exact H.property.submatrix σ⟩

def IsPermutationInvariant (μ : Measure InfiniteHermitian) : Prop :=
  ∀ (N : ℕ) (σ : Equiv.Perm ℕ), FixesFrom N σ → Measure.map (matrixRelabel σ) μ = μ

def principalMinor (J : Finset ℕ) (H : InfiniteHermitian) : ℝ :=
  (H.val.submatrix (Subtype.val : J → ℕ) (Subtype.val : J → ℕ)).det.re

def minorArray (k : ℕ) (H : InfiniteHermitian) : Array k ℝ :=
  fun J => principalMinor J.val H

def elementaryOfCorner (N d : ℕ) (H : InfiniteHermitian) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
    ∏ j ∈ J, (corner_isHermitian N H).eigenvalues j

def scaledElementaryOfCorner (N d : ℕ) (H : InfiniteHermitian) : ℝ :=
  (d.factorial : ℝ) / (N : ℝ) ^ d * elementaryOfCorner N d H

def symmetricLimit (μ : Measure InfiniteHermitian) (d : ℕ) (H : InfiniteHermitian) : ℝ :=
  if hd : 0 < d then
    condLimit (μ.map (minorArray d)) (prefixIndex hd le_rfl) (minorArray d H)
  else 1

def reverseCharacteristic (N : ℕ) (H : InfiniteHermitian) : Polynomial ℂ :=
  Matrix.det (1 + (Polynomial.X : Polynomial ℂ) •
    (((-(N : ℂ)⁻¹) • corner N H).map Polynomial.C))

/-- Coefficients of the normalised reverse characteristic polynomial are real. -/
def coefficient (N d : ℕ) (H : InfiniteHermitian) : ℝ :=
  ((reverseCharacteristic N H).coeff d).re

/-- The principal-minor identity used in the proof of Proposition 2.11. -/
def PrincipalMinorExpansion : Prop :=
  ∀ (N d : ℕ) (H : InfiniteHermitian),
    coefficient N d H = (-1 : ℝ) ^ d / (N : ℝ) ^ d *
      ∑ J ∈ (Finset.range N).powersetCard d, principalMinor J H

/-- Proposition 2.11 and (28), with the same low-exponent provision as Proposition 2.8. -/
def Proposition2_11 : Prop :=
  ∀ (μ : Measure InfiniteHermitian) [IsProbabilityMeasure μ], IsPermutationInvariant μ →
    (∀ (d : ℕ) (p : ℝ), 0 < d → 1 ≤ p →
      MemLp (fun H => (corner d H).det.re) (ENNReal.ofReal p) μ →
      (∀ᵐ H ∂μ, Tendsto (fun N => scaledElementaryOfCorner N d H) atTop
        (𝓝 (symmetricLimit μ d H))) ∧
      TendstoLp μ p (fun N => scaledElementaryOfCorner N d) (symmetricLimit μ d)) ∧
    (∀ (l : ℕ) (d : Fin l → ℕ) (r : Fin l → ℝ),
      (∀ j, 0 < d j ∧ 0 < r j) →
      (∀ j, MemLp (fun H => (corner (d j) H).det.re)
        (ENNReal.ofReal (max 1 (∑ j, r j))) μ) →
      (∀ N, Integrable (mixedAbsProduct r (fun j => scaledElementaryOfCorner N (d j))) μ) ∧
      Integrable (mixedAbsProduct r (fun j => symmetricLimit μ (d j))) μ ∧
      Tendsto (fun N => ∫ H, mixedAbsProduct r (fun j => scaledElementaryOfCorner N (d j)) H ∂μ)
        atTop (𝓝 (∫ H, mixedAbsProduct r (fun j => symmetricLimit μ (d j)) H ∂μ)))

/-- Proposition 2.12. Inclusion–exclusion leaves only disjoint principal-minor blocks. -/
def Proposition2_12 : Prop :=
  ∀ (μ : Measure InfiniteHermitian) [IsProbabilityMeasure μ], IsPermutationInvariant μ →
    ∀ (l : ℕ) (d r : Fin l → ℕ), 0 < l → StrictAnti d →
      (∀ j, 0 < d j ∧ 0 < r j) →
      (∀ j, MemLp (fun H => (corner (d j) H).det.re) (∑ j, (r j : ℝ≥0∞)) μ) →
      let L := ∑ j, r j * d j
      (∀ N, Integrable (fun H => ∏ j, elementaryOfCorner N (d j) H ^ r j) μ) ∧
      Integrable (fun H => ∏ j, symmetricLimit μ (d j) H ^ r j) μ ∧
      (∫ H, ∏ j, symmetricLimit μ (d j) H ^ r j ∂μ) =
        (∏ j, ((d j).factorial : ℝ) ^ r j) / (L.factorial : ℝ) *
          ∑ N ∈ Finset.range (L + 1), (-1 : ℝ) ^ (N + L) * (L.choose N : ℝ) *
            (∫ H, ∏ j, elementaryOfCorner N (d j) H ^ r j ∂μ)

/-- Theorem 1.7, including its proposed corrected integer formula (12). -/
def Theorem1_7 : Prop :=
  ∀ (μ : Measure InfiniteHermitian) [IsProbabilityMeasure μ],
    IsPermutationInvariant μ → ∀ (m : ℕ) (p : ℝ), 1 ≤ p →
      (∀ d, 0 < d → d ≤ m →
        MemLp (fun H => (corner d H).det.re) (ENNReal.ofReal p) μ) →
      ∃ a : ℕ → InfiniteHermitian → ℝ,
        (∀ d, 0 < d → d ≤ m →
          (∀ᵐ H ∂μ, Tendsto (fun N => coefficient N d H) atTop (𝓝 (a d H))) ∧
          TendstoLp μ p (fun N => coefficient N d) (a d)) ∧
        (∀ r : Fin m → ℝ, (∀ j, 0 ≤ r j) → (∑ j, r j) = p →
          (∀ N, Integrable (mixedAbsProduct r (fun j => coefficient N (j.val + 1))) μ) ∧
          Integrable (mixedAbsProduct r (fun j => a (j.val + 1))) μ ∧
          Tendsto (fun N => ∫ H, mixedAbsProduct r (fun j => coefficient N (j.val + 1)) H ∂μ)
            atTop (𝓝 (∫ H, mixedAbsProduct r (fun j => a (j.val + 1)) H ∂μ))) ∧
        (∀ (l : ℕ) (d r : Fin l → ℕ), StrictAnti d →
          (∀ j, 0 < d j ∧ d j ≤ m ∧ 0 < r j) →
          ((∑ j, r j : ℕ) : ℝ) ≤ p →
          let L := ∑ j, r j * d j
          (∀ n, Integrable (fun H => ∏ j, coefficient n (d j) H ^ r j) μ) ∧
          Integrable (fun H => ∏ j, a (d j) H ^ r j) μ ∧
          (∫ H, ∏ j, a (d j) H ^ r j ∂μ) =
            (∑ n ∈ Finset.range (L + 1), (-1 : ℝ) ^ (n + L) * (L.choose n : ℝ) *
              (n : ℝ) ^ L * (∫ H, ∏ j, coefficient n (d j) H ^ r j ∂μ)) /
                (L.factorial : ℝ))

end

end ExchangeableArrays
