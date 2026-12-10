module

public import InterlacingDiffusions.Basic



 

@[expose] public section

open MeasureTheory

namespace InterlacingDiffusions.Specification

def FibreNormalization : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), StrictMono x →
    (∫ y in fibre x, vandermonde y) = vandermonde x / (n.factorial : ℝ)

def PositiveTopVandermonde : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), StrictMono x → 0 < vandermonde x

def BrownianDensityNormalization : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), StrictMono x →
    (∫ y in fibre x, brownianDensity x y) = 1

def BrownianDensityNonnegative : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), StrictMono x →
    ∀ y ∈ fibre x, 0 ≤ brownianDensity x y

end InterlacingDiffusions.Specification
