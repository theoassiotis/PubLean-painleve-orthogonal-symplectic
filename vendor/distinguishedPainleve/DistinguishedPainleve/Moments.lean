import DistinguishedPainleve.HuaPickrell
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.NormNum

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

/-- A real Lebesgue density, including integrability and pointwise nonnegativity. -/
def HasDensity (μ : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  Measurable p ∧ Integrable p ∧ (∀ x, 0 ≤ p x) ∧
    μ = volume.withDensity (fun x => ENNReal.ofReal (p x))

def cauchyDensity (x : ℝ) : ℝ := 1 / (Real.pi * (1 + x ^ 2))

def absComplexPower (x : ℝ) (z : ℂ) : ℂ := ((|x| : ℝ) : ℂ) ^ z

/-- The extension of the finite Haar integral (4) to complex h. -/
def finiteJointIntegrand {N : ℕ} (s : ℝ) (h : ℂ)
    (U : JointMoments.UnitaryMatrix N) : ℂ :=
  absComplexPower (JointMoments.unitaryModifiedCharacteristic U 0) (2 * (s : ℂ) - 2 * h) *
    absComplexPower (deriv (JointMoments.unitaryModifiedCharacteristic U) 0) (2 * h)

def finiteJointMoment (N : ℕ) (s : ℝ) (h : ℂ) : ℂ :=
  ∫ U, finiteJointIntegrand s h U ∂JointMoments.unitaryHaar N

/-- The extension of R(s,h) in (20). -/
def complexJointMoment (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (h : ℂ) : ℂ :=
  (JointMoments.barnesConstant s : ℂ) * (2 : ℂ) ^ (-2 * h) *
    ∫ x, absComplexPower x (2 * h) ∂(xLaw s hs).toMeasure

def momentStrip (s : ℝ) : Set ℂ := {h | -(1 / 2 : ℝ) < h.re ∧ h.re < s + 1 / 2}

theorem zeroParameter_admissible : -(1 / 2 : ℝ) < (0 : ℝ) := by norm_num

/-- Theorem 1.4, (18) and (19), for every strictly positive finite rank. -/
def Theorem1_4 : Prop :=
  let hs := zeroParameter_admissible
  HasDensity (xLaw 0 hs).toMeasure cauchyDensity ∧
    ∀ h ∈ momentStrip 0,
      Integrable (fun x => absComplexPower x (2 * h)) (xLaw 0 hs).toMeasure ∧
      complexJointMoment 0 hs h = (2 : ℂ) ^ (-2 * h) / Complex.cos (Real.pi * h) ∧
      ∀ N : ℕ, 0 < N →
        Integrable (finiteJointIntegrand (N := N) 0 h) (JointMoments.unitaryHaar N) ∧
        finiteJointMoment N 0 h / (N : ℂ) ^ (2 * h) = complexJointMoment 0 hs h

def rising (z : ℂ) (k : ℕ) : ℂ := ∏ j ∈ Finset.range k, (z + j)

/-- The hypergeometric series in the two specializations (21)–(24). -/
def hypergeometric (a b : List ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((a.map (fun c => rising c k)).prod /
    ((b.map (fun c => rising c k)).prod * (k.factorial : ℂ))) * z ^ k

def densityOne (x : ℝ) : ℝ :=
  (-1 + Real.exp (2 / (1 + x ^ 2)) * Real.cos (2 * x / (1 + x ^ 2))) / (2 * Real.pi)

def densityTwo (x : ℝ) : ℝ :=
  ((1 - Complex.I * (x : ℂ))⁻¹ *
    hypergeometric [5 / 2, 1] [5, 4] (8 / (1 - Complex.I * (x : ℂ)))).re / Real.pi

/-- The coefficient in (26) and the coefficient in (25) divided by k!. -/
def densityCoefficient (s k : ℕ) : ℂ :=
  ∑ κ ∈ (Fintype.piFinset (fun _ : Fin s => Finset.range (k + 1))).filter
      (fun κ => (∑ i, κ i) = k),
    (Matrix.of (fun i j : Fin s => ((κ i + i.val + j.val + 1).factorial : ℂ)⁻¹)).det *
      ∏ j : Fin s, ((κ j).factorial : ℂ)⁻¹

def densitySeriesTerm (s : ℕ) (x : ℝ) (k : ℕ) : ℂ :=
  densityCoefficient s k * (k.factorial : ℂ) * (2 / (1 - Complex.I * (x : ℂ))) ^ (k + 1)

def densitySeries (s : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (s * (s - 1) / 2) / (2 * Real.pi * JointMoments.barnesConstant (s : ℝ)) *
    (∑' k : ℕ, densitySeriesTerm s x k).re

def momentSeriesTerm (s : ℕ) (h : ℂ) (k : ℕ) : ℂ :=
  densityCoefficient s k * rising (-2 * h) k * (2 : ℂ) ^ k

def momentNumerator (s : ℕ) (h : ℂ) : ℂ :=
  (-1 : ℂ) ^ (s * (s - 1) / 2) * ∑' k : ℕ, momentSeriesTerm s h k

def momentCosine (h : ℂ) : ℂ := Complex.cos (Real.pi * h)

def momentQuotient (numerator : ℂ → ℂ) (h : ℂ) : ℂ :=
  (2 : ℂ) ^ (-2 * h) * numerator h / momentCosine h

theorem naturalParameter_admissible (s : ℕ) : -(1 / 2 : ℝ) < (s : ℝ) :=
  (by norm_num : -(1 / 2 : ℝ) < 0).trans_le (Nat.cast_nonneg s)

/-- The complex moment exists on the full strip. At zeros of the cosine,
the quotient is interpreted via its complex punctured limit and the simple-zero formula. -/
def ComplexMomentFormula (s : ℕ) (numerator : ℂ → ℂ) : Prop :=
  let hs := naturalParameter_admissible s
  AnalyticOnNhd ℂ numerator (momentStrip (s : ℝ)) ∧
  AnalyticOnNhd ℂ (complexJointMoment (s : ℝ) hs) (momentStrip (s : ℝ)) ∧
  ∀ h ∈ momentStrip (s : ℝ),
    Integrable (fun x => absComplexPower x (2 * h)) (xLaw (s : ℝ) hs).toMeasure ∧
    (momentCosine h ≠ 0 →
      complexJointMoment (s : ℝ) hs h = momentQuotient numerator h) ∧
    (momentCosine h = 0 →
      numerator h = 0 ∧ deriv momentCosine h ≠ 0 ∧
      Tendsto (momentQuotient numerator) (nhdsWithin h ({h}ᶜ : Set ℂ))
        (𝓝 (complexJointMoment (s : ℝ) hs h)) ∧
      complexJointMoment (s : ℝ) hs h =
        (2 : ℂ) ^ (-2 * h) * deriv numerator h / deriv momentCosine h)

/-- Theorem 1.5, (21)–(26) and the removable singularities in Remark 1.6.
The positive integers are used for the general formulas, as in the paper. -/
def Theorem1_5 : Prop :=
  HasDensity (xLaw ((1 : ℕ) : ℝ) (naturalParameter_admissible 1)).toMeasure densityOne ∧
  ComplexMomentFormula 1 (fun h => hypergeometric [-2 * h] [2] 2) ∧
  HasDensity (xLaw ((2 : ℕ) : ℝ) (naturalParameter_admissible 2)).toMeasure densityTwo ∧
  ComplexMomentFormula 2 (fun h => hypergeometric [5 / 2, -2 * h] [5, 4] 8 / 12) ∧
  ∀ s : ℕ, 0 < s →
    (∀ x : ℝ, Summable (densitySeriesTerm s x)) ∧
    HasDensity (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure (densitySeries s) ∧
    (∀ h ∈ momentStrip (s : ℝ), Summable (momentSeriesTerm s h)) ∧
    ComplexMomentFormula s (momentNumerator s)

/-- The entire series obtained from `I_m(2 √u)` after removing `u^(m/2)`. -/
def modifiedBesselSeries (m : ℕ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, u ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))

/-- Proposition 2.6, (60). Row and column powers are canceled in each
Leibniz term. The resulting determinant also states the continuous value at zero. -/
def Proposition2_6 : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ t : ℝ,
    phi (s : ℝ) (naturalParameter_admissible s) t =
      (((-1 : ℝ) ^ (s * (s - 1) / 2) * Real.exp (-|t| / 2) /
        JointMoments.barnesConstant (s : ℝ)) *
          (Matrix.of (fun j k : Fin s => modifiedBesselSeries (j.val + k.val + 1) |t|)).det : ℝ)

end

end DistinguishedPainleve
