import BaileyKeating.OrthogonalMoments

/-! # Determinant conjugation and the actual orthogonal joint Haar average -/
noncomputable section
namespace BaileyKeating.Analytic
open MeasureTheory Matrix
open scoped ComplexConjugate

theorem charDetSO_conj {N : ℕ} (g : SO N) (z : ℂ) : conj (charDetSO g z)=charDetSO g (conj z) := by
  rw [charDetSO,(starRingEnd ℂ).map_det]
  change ((1-z • soComplexMatrix g).map conj).det=_
  congr 1
  ext i j
  simp [soComplexMatrix,Matrix.one_apply]

theorem characteristicSO_conj {N : ℕ} (g : SO N) (θ : Angle) :
    conj (characteristicSO g θ)=characteristicSO g (-θ) := by
  unfold characteristicSO
  rw [charDetSO_conj]
  have he : phase (-θ)=conj (phase θ) := by
    simpa only [phase,fourier_apply,one_zsmul,neg_one_zsmul] using (fourier_neg (n := 1) (x := θ))
  rw [he]

theorem characteristicSO_pair {N : ℕ} (g : SO N) (θ : Angle) :
    characteristicSO g θ*characteristicSO g (-θ)=(‖characteristicSO g θ‖^2 : ℝ) := by
  rw [← characteristicSO_conj]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (characteristicSO g θ)

theorem characteristicSO_pair_power {N : ℕ} (β : ℕ) (g : SO N) (θ : Angle) :
    characteristicSO g θ^β*characteristicSO g (-θ)^β=(angularIntegrandSO β g θ : ℂ) := by
  rw [← mul_pow,characteristicSO_pair]
  simp only [angularIntegrandSO,← Complex.ofReal_pow,pow_mul]

def jointCharacteristicProductSO {N k : ℕ} (β : ℕ) (g : SO N) (θ : Fin k → Angle) : ℂ :=
  ∏ i, characteristicSO g (θ i)^β*characteristicSO g (-(θ i))^β

theorem jointCharacteristicProductSO_eq {N k : ℕ} (β : ℕ) (g : SO N) (θ : Fin k → Angle) :
    jointCharacteristicProductSO β g θ=(jointIntegrandSO β g θ : ℂ) := by
  unfold jointCharacteristicProductSO jointIntegrandSO
  simp only [characteristicSO_pair_power,Complex.ofReal_prod]

def jointHaarGeneratingSO (N k β : ℕ) (θ : Fin k → Angle) : ℂ :=
  ∫ g : SO N, jointCharacteristicProductSO β g θ ∂soHaar N

theorem continuous_jointCharacteristicProductSO (N k β : ℕ) :
    Continuous (fun p : SO N × (Fin k → Angle) => jointCharacteristicProductSO β p.1 p.2) := by
  simp_rw [jointCharacteristicProductSO_eq]
  exact Complex.continuous_ofReal.comp (continuous_jointIntegrandSO N k β)

theorem momentSO_eq_jointHaar (N k β : ℕ) :
    (momentSO N k β : ℂ)=∫ θ, jointHaarGeneratingSO N k β θ ∂torusHaar k := by
  simp only [jointHaarGeneratingSO,jointCharacteristicProductSO_eq,integral_complex_ofReal]
  rw [momentSO_fubini]

def averageCharacteristicProductSO (N M : ℕ) (x : Fin M → ℂ) : ℂ :=
  ∫ g : SO N, ∏ j, charDetSO g (x j) ∂soHaar N

theorem averageCharacteristicProductSO_integrable (N M : ℕ) (x : Fin M → ℂ) :
    Integrable (fun g : SO N => ∏ j, charDetSO g (x j)) (soHaar N) := by
  have hc : Continuous (fun g : SO N => ∏ j, charDetSO g (x j)) := by
    apply continuous_finset_prod
    intro j _
    exact (continuous_charDetSO N).comp (continuous_id.prodMk continuous_const)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end BaileyKeating.Analytic
