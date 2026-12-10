module

public import SymplecticOrthogonal.Ensembles

/-! Transport from the native inverse-Wishart row to the quarter-scale Bessel points. -/

open Filter MeasureTheory Set
open scoped ENNReal

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The Bessel kernel at the quarter-scale positions used in Proposition 2.5. -/
def quarterBesselKernel (a : ℝ) (x y : InverseWishart.Positive) : ℝ :=
  4 * InverseWishart.besselKernel a ⟨4 * x.val, mul_pos (by norm_num) x.property⟩
    ⟨4 * y.val, mul_pos (by norm_num) y.property⟩

theorem measurable_alphaPlus : Measurable InverseWishart.alphaPlus := by
  exact measurable_fst.comp (measurable_fst.comp measurable_subtype_coe)

theorem measurable_besselPoint : Measurable besselPoint := by
  exact Measurable.of_eval fun j => measurable_const.div
    ((measurable_pi_apply j).comp measurable_alphaPlus)

/-- Positivity of the native coordinates and simplicity of the point process give
strictly increasing quarter-scale points. -/
theorem ae_besselPoint_strictMono_pos {a : ℝ} {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) (hpos : ∀ᵐ ω ∂ν.toMeasure, ∀ j, 0 < InverseWishart.alphaPlus ω j) :
    ∀ᵐ ω ∂ν.toMeasure, StrictMono (besselPoint ω) ∧ ∀ j, 0 < besselPoint ω j := by
  filter_upwards [hpos, hν.1] with ω hp hsimple
  refine ⟨?_, fun j => div_pos (by norm_num) (hp j)⟩
  intro i j hij
  apply (div_lt_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 2) (hp i) (hp j)).2
  refine lt_of_le_of_ne (ω.property.1 hij.le) fun he => ?_
  exact hij.ne' (hsimple (hp j) (hp i) he)

/-- Uniqueness of the native row law transports through the reciprocal map. -/
theorem besselPoint_map_eq_of_alphaPlus_map_eq {μ ν : ProbabilityMeasure InverseWishart.Omega}
    (h : μ.toMeasure.map InverseWishart.alphaPlus = ν.toMeasure.map InverseWishart.alphaPlus) :
    μ.map besselPoint = ν.map besselPoint := by
  let reciprocal (x : ℕ → ℝ) (j : ℕ) : ℝ := 2 / x j
  have hmeas : Measurable reciprocal :=
    Measurable.of_eval fun j => measurable_const.div (measurable_pi_apply j)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [show besselPoint = reciprocal ∘ InverseWishart.alphaPlus from rfl]
  simpa only [Measure.map_map hmeas measurable_alphaPlus] using congrArg (Measure.map reciprocal) h

/-- The first inverse power sum at quarter scale is half of the native row sum. -/
theorem bessel_firstPowerSumENNReal_eq {ω : InverseWishart.Omega}
    (hsum : Summable (InverseWishart.alphaPlus ω)) :
    infinitePowerSumENNReal 1 (besselPoint ω) =
      ENNReal.ofReal ((∑' j, InverseWishart.alphaPlus ω j) / 2) := by
  have hrecip (j : ℕ) : (besselPoint ω j)⁻¹ = InverseWishart.alphaPlus ω j / 2 :=
    inv_div _ _
  have hsum' := hsum.div_const (2 : ℝ)
  have hnonneg (j : ℕ) : 0 ≤ InverseWishart.alphaPlus ω j / 2 :=
    div_nonneg (ω.property.2.2.1 j) (by norm_num)
  simp only [infinitePowerSumENNReal, pow_one, hrecip]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum', tsum_div_const]

theorem bessel_firstPowerSum_eq {ω : InverseWishart.Omega}
    (hsum : Summable (InverseWishart.alphaPlus ω)) :
    besselPowerSum 1 ω = (∑' j, InverseWishart.alphaPlus ω j) / 2 := by
  unfold besselPowerSum infinitePowerSum
  rw [bessel_firstPowerSumENNReal_eq hsum, ENNReal.toReal_ofReal]
  exact div_nonneg (tsum_nonneg ω.property.2.2.1) (by norm_num)

/-- A finite native first mean yields the extended first mean used by Proposition 2.1. -/
theorem lintegral_bessel_firstPowerSumENNReal_eq {ν : ProbabilityMeasure InverseWishart.Omega}
    (hsum : ∀ᵐ ω ∂ν.toMeasure, Summable (InverseWishart.alphaPlus ω))
    (hint : Integrable (fun ω => (∑' j, InverseWishart.alphaPlus ω j) / 2) ν.toMeasure) :
    (∫⁻ ω, infinitePowerSumENNReal 1 (besselPoint ω) ∂ν.toMeasure) =
      ENNReal.ofReal (∫ ω, (∑' j, InverseWishart.alphaPlus ω j) / 2 ∂ν.toMeasure) := by
  have hnn : ∀ᵐ ω ∂ν.toMeasure, 0 ≤ (∑' j, InverseWishart.alphaPlus ω j) / 2 :=
    ae_of_all _ fun ω => div_nonneg (tsum_nonneg ω.property.2.2.1) (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact lintegral_congr_ae (hsum.mono fun _ => bessel_firstPowerSumENNReal_eq)

end SymplecticOrthogonal
