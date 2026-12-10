module

public import SymplecticOrthogonal.BesselScale
public import InverseWishart.ReciprocalChamber
import InverseWishart.FiniteKernelTransport

/-! The native reciprocal point law gives the quarter-scale Bessel correlations. -/

open MeasureTheory
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open InverseWishart

/-- The coordinatewise reciprocal change of variables from native to quarter scale. -/
def quarterReciprocal (r : ℕ) : (Fin r → Positive) ≃ₜ (Fin r → Positive) :=
  reciprocalPositivePi r (c := 2) (by norm_num)

/-- A labelled factorial test on the quarter-scale points. A native zero
coordinate is omitted by the original factorial-test convention. -/
def quarterBesselFactorialTest {r : ℕ} (φ : (Fin r → Positive) → ℝ) (ω : Omega) : ℝ :=
  factorialTest (φ ∘ quarterReciprocal r) ω

/-- On the positive native rows, the observable is the factorial sum over the
actual quarter-scale points. -/
theorem quarterBesselFactorialTest_eq_tsum_of_positive {r : ℕ}
    (φ : (Fin r → Positive) → ℝ) (ω : Omega) (hω : ∀ j, 0 < alphaPlus ω j) :
    quarterBesselFactorialTest φ ω = ∑' labels : Fin r ↪ ℕ,
      φ (fun j => ⟨besselPoint ω (labels j), div_pos (by norm_num) (hω (labels j))⟩) := by
  unfold quarterBesselFactorialTest factorialTest
  refine tsum_congr fun labels => ?_
  rw [dite_eq_left (fun j => hω (labels j))]
  rfl

theorem inverseBesselKernel_eq_quarter (a : ℝ) (x y : Positive) :
    inverseBesselKernel a x y = (2 / (x.val * y.val)) *
      quarterBesselKernel a (reciprocalPositive (c := 2) (by norm_num) x)
        (reciprocalPositive (c := 2) (by norm_num) y) := by
  have hscale (z : Positive) :
      (⟨4 * (reciprocalPositive (c := 2) (by norm_num) z).val,
        mul_pos (by norm_num) (reciprocalPositive (c := 2) (by norm_num) z).property⟩ : Positive) =
        reciprocalEight z := by
    apply Subtype.ext
    change 4 * (2 / z.val) = 8 / z.val
    ring
  unfold inverseBesselKernel quarterBesselKernel
  rw [hscale, hscale]
  ring

theorem inverseBesselCorrelation_eq_quarter {r : ℕ} (a : ℝ)
    (φ : (Fin r → Positive) → ℝ) (x : Fin r → Positive) :
    correlationTest (inverseBesselKernel a) (φ ∘ quarterReciprocal r) x =
      (2 ^ r * ∏ i, ((x i).val ^ 2)⁻¹) *
        correlationTest (quarterBesselKernel a) φ (quarterReciprocal r x) := by
  unfold correlationTest
  simp only [Function.comp_apply]
  let L := Matrix.of fun i j : Fin r =>
    quarterBesselKernel a (quarterReciprocal r x i) (quarterReciprocal r x j)
  have hmat : (Matrix.of fun i j : Fin r => inverseBesselKernel a (x i) (x j)) =
      Matrix.of fun i j => (2 / ((x i).val * (x j).val)) * L i j := by
    ext i j
    change inverseBesselKernel a (x i) (x j) = (2 / ((x i).val * (x j).val)) * L i j
    exact inverseBesselKernel_eq_quarter a _ _
  rw [hmat, det_reciprocalKernel 2 (fun i => (x i).val) L]
  change φ (quarterReciprocal r x) * ((2 ^ r * ∏ i, ((x i).val ^ 2)⁻¹) * L.det) =
    (2 ^ r * ∏ i, ((x i).val ^ 2)⁻¹) * (φ (quarterReciprocal r x) * L.det)
  ring

/-- Compact continuous factorial tests of the paper's points have the Bessel
correlation integral at quarter scale. The Jacobian is accounted for in each
kernel entry before taking the determinant. -/
theorem quarterBesselFactorial_correlation_integral {a : ℝ}
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν)
    (r : ℕ) {φ : (Fin (r + 1) → Positive) → ℝ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) :
    Integrable (quarterBesselFactorialTest φ) ν.toMeasure ∧
    Integrable (correlationTest (quarterBesselKernel a) φ)
      (Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) ∧
    (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure) =
      ∫ x, correlationTest (quarterBesselKernel a) φ x ∂(Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) := by
  have hTc : Continuous (φ ∘ quarterReciprocal (r + 1)) := hφ.comp (quarterReciprocal _).continuous
  have hTs : HasCompactSupport (φ ∘ quarterReciprocal (r + 1)) := hφs.comp_homeomorph _
  obtain ⟨hf, hρ, hE⟩ := hν.2 r _ hTc hTs
  obtain ⟨hI, hV⟩ := reciprocalPositivePi_changeVariables (c := 2) (by norm_num)
    (correlationTest (quarterBesselKernel a) φ)
  change (Integrable (correlationTest (quarterBesselKernel a) φ) _ ↔
    Integrable (fun x => (2 ^ (r + 1) * ∏ i, ((x i).val ^ 2)⁻¹) *
      correlationTest (quarterBesselKernel a) φ (quarterReciprocal (r + 1) x)) _) at hI
  change (∫ x, correlationTest (quarterBesselKernel a) φ x ∂_) =
    ∫ x, (2 ^ (r + 1) * ∏ i, ((x i).val ^ 2)⁻¹) *
      correlationTest (quarterBesselKernel a) φ (quarterReciprocal (r + 1) x) ∂_ at hV
  rw [← funext (inverseBesselCorrelation_eq_quarter a φ)] at hI hV
  exact ⟨hf, hI.mpr hρ, hE.trans hV.symm⟩

end SymplecticOrthogonal
