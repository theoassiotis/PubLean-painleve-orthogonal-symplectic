import BaileyKeating.SymplecticConjugation
import BaileyKeating.PatternFourier

/-!
# The two sides of Proposition 4.1

`momentSp_eq_jointHaar` identifies the original Haar moment with the angular
integral of actual determinant products. `integral_patternGenerating_arrays`
identifies the angular integral of the finite pattern sum with the checked
array count. The character identity equating the two integrands remains a
separate proof obligation; no conditional stand-in is exported for it.
-/

noncomputable section

namespace BaileyKeating.Analytic

open MeasureTheory

def jointCharacteristicProduct {N k : ℕ} (β : ℕ) (g : Sp N) (θ : Fin k → Angle) : ℂ :=
  ∏ i, characteristic g (θ i) ^ β * characteristic g (-(θ i)) ^ β

theorem jointCharacteristicProduct_eq {N k : ℕ} (β : ℕ) (g : Sp N) (θ : Fin k → Angle) :
    jointCharacteristicProduct β g θ = (jointIntegrand β g θ : ℂ) := by
  unfold jointCharacteristicProduct jointIntegrand
  simp only [characteristic_pair_power, Complex.ofReal_prod]

def jointHaarGenerating (N k β : ℕ) (θ : Fin k → Angle) : ℂ :=
  ∫ g : Sp N, jointCharacteristicProduct β g θ ∂spHaar N

theorem continuous_jointCharacteristicProduct (N k β : ℕ) :
    Continuous (fun p : Sp N × (Fin k → Angle) => jointCharacteristicProduct β p.1 p.2) := by
  simp_rw [jointCharacteristicProduct_eq]
  exact Complex.continuous_ofReal.comp (continuous_jointIntegrand N k β)

theorem continuous_jointHaarGenerating (N k β : ℕ) :
    Continuous (jointHaarGenerating N k β) := by
  have hc : Continuous (fun p : (Fin k → Angle) × Sp N =>
      jointCharacteristicProduct β p.2 p.1) := by
    unfold jointCharacteristicProduct characteristic charDet
    fun_prop
  have hi := continuous_parametric_integral_of_continuous
    (μ := spHaar N)
    (f := fun θ : Fin k → Angle => fun g : Sp N => jointCharacteristicProduct β g θ)
    hc isCompact_univ
  change Continuous (fun θ : Fin k → Angle => ∫ g : Sp N, jointCharacteristicProduct β g θ ∂spHaar N)
  simpa only [Measure.restrict_univ] using hi

/-- The actual moment expressed as the normalized angular integral of determinant products. -/
theorem momentSp_eq_jointHaar (N k β : ℕ) :
    (momentSp N k β : ℂ) = ∫ θ, jointHaarGenerating N k β θ ∂torusHaar k := by
  simp only [jointHaarGenerating, jointCharacteristicProduct_eq, integral_complex_ofReal]
  rw [momentSp_fubini]

/-- The rectangular symplectic Schur Laurent polynomial, defined by actual pattern weights. -/
def rectangularSymplecticSchur (N M : ℕ) (x : Fin M → ℂˣ) : ℂ :=
  letI : Fintype {p : Grid // RectPattern M N p} := Fintype.ofFinite _
  ∑ p : {p : Grid // RectPattern M N p}, ∏ j : Fin M, (x j : ℂ) ^ weight p.val (j.val + 1)

/-- The average on the left of Proposition 2.1, for arbitrary complex parameters. -/
def averageCharacteristicProduct (N M : ℕ) (x : Fin M → ℂ) : ℂ :=
  ∫ g : Sp N, ∏ j, charDet g (x j) ∂spHaar N

theorem averageCharacteristicProduct_integrable (N M : ℕ) (x : Fin M → ℂ) :
    Integrable (fun g : Sp N => ∏ j, charDet g (x j)) (spHaar N) := by
  have hc : Continuous (fun g : Sp N => ∏ j, charDet g (x j)) := by
    apply continuous_finset_prod
    intro j _
    exact (continuous_charDet N).comp (continuous_id.prodMk continuous_const)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end BaileyKeating.Analytic
