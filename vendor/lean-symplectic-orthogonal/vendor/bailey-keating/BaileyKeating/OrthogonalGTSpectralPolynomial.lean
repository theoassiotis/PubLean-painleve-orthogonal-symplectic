import BaileyKeating.OrthogonalGTWeylInvariance
import BaileyKeating.GTOrdinaryTracePolynomial
import BaileyKeating.OrthogonalSpectralOperator

/-! # Spectral and ordinary trace polynomials of the signed orthogonal GT sum -/
noncomputable section
namespace BaileyKeating.TypeD
open Matrix Finset Polynomial.Chebyshev
open TypeC (RectanglePartition)

/-- Averaging the already invariant GT sum over inversions removes all Laurent variables. -/
theorem gtOrthogonalSchur_chebyshev_sum {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → ℂˣ) :
    (2 : ℂ) ^ m * Orthogonal.gtOrthogonalSchur lam x =
      ∑ p : Orthogonal.TopPatterns lam, ∏ j : Fin m,
        (Polynomial.Chebyshev.C ℂ (Orthogonal.weight p.val (j.val + 1))).eval (TypeC.spectralCoordinate x j) := by
  calc
    _ = ∑ s : Fin m → Bool, Orthogonal.gtOrthogonalSchur lam (TypeC.invertParameters s x) := by
      simp only [Orthogonal.gtOrthogonalSchur_invertParameters, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = _ := by
      simp only [Orthogonal.gtOrthogonalSchur, Orthogonal.patternMonomial]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [TypeC.sum_inverted_monomial]
      apply Finset.prod_congr rfl
      intro j _
      exact (TypeC.C_eval_laurent _ _).symm

/-- An explicit finite polynomial; the coefficient `2^(-m)` comes from inversion averaging. -/
def gtSpectralPolynomial {m N : ℕ} (lam : RectanglePartition m N) :
    MvPolynomial (Fin m) ℂ :=
  MvPolynomial.C ((2 : ℂ) ^ m)⁻¹ *
    ∑ p : Orthogonal.TopPatterns lam, ∏ j : Fin m,
      Polynomial.aeval (MvPolynomial.X j) (Polynomial.Chebyshev.C ℂ (Orthogonal.weight p.val (j.val + 1)))

theorem eval_gtSpectralPolynomial {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → ℂˣ) :
    MvPolynomial.eval (TypeC.spectralCoordinate x) (gtSpectralPolynomial lam) =
      Orthogonal.gtOrthogonalSchur lam x := by
  simp only [gtSpectralPolynomial, map_mul, MvPolynomial.eval_C, map_sum, map_prod]
  have he (p : Orthogonal.TopPatterns lam) (j : Fin m) :
      MvPolynomial.eval (TypeC.spectralCoordinate x)
        (Polynomial.aeval (MvPolynomial.X j) (Polynomial.Chebyshev.C ℂ (Orthogonal.weight p.val (j.val + 1)))) =
      (Polynomial.Chebyshev.C ℂ (Orthogonal.weight p.val (j.val + 1))).eval (TypeC.spectralCoordinate x j) := by
    change (MvPolynomial.aeval (TypeC.spectralCoordinate x)) _ = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rfl
  simp only [he]
  rw [← gtOrthogonalSchur_chebyshev_sum]
  exact inv_mul_cancel_left₀ (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0)) _


/-- The explicit GT spectral polynomial is symmetric at every complex spectral tuple. -/
theorem gtSpectralPolynomial_isSymmetric {m N : ℕ} (lam : RectanglePartition m N) :
    (gtSpectralPolynomial lam).IsSymmetric := by
  intro σ
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := TypeC.spectralCoordinate_surjective m y
  rw [MvPolynomial.eval_rename]
  have he : TypeC.spectralCoordinate x ∘ σ = TypeC.spectralCoordinate (x ∘ σ) := rfl
  rw [he, eval_gtSpectralPolynomial, eval_gtSpectralPolynomial, Orthogonal.gtOrthogonalSchur_permute]


theorem gtSpectralPolynomial_alternant {m N : ℕ} (lam : RectanglePartition m N) :
    spectralDenominatorPolynomial m * gtSpectralPolynomial lam =
      (spectralCosineAlternant (characterDegree lam)).det := by
  apply MvPolynomial.funext
  intro y
  obtain ⟨x,rfl⟩ := TypeC.spectralCoordinate_surjective m y
  change MvPolynomial.aeval (TypeC.spectralCoordinate x) _ = _
  rw [map_mul]
  have hd : MvPolynomial.aeval (TypeC.spectralCoordinate x) (spectralDenominatorPolynomial m) =
      (normalizedDenominator x).det := by
    rw [spectralDenominatorPolynomial,eval_spectralCosineAlternant,normalizedDenominator_eq_spectral]
    rfl
  rw [hd,show MvPolynomial.aeval (TypeC.spectralCoordinate x) (gtSpectralPolynomial lam) =
    Orthogonal.gtOrthogonalSchur lam x from eval_gtSpectralPolynomial lam x]
  rw [Orthogonal.gtOrthogonalSchur_alternant]
  change _ = MvPolynomial.aeval (TypeC.spectralCoordinate x) _
  rw [eval_spectralCosineAlternant,characterAlternant_eq_spectral]
  rfl

def gtPowerSumPolynomial {m N : ℕ} (lam : RectanglePartition m N) : MvPolynomial ℕ ℂ :=
  Classical.choose (TypeC.symmetric_mem_powerSumAlgHom_range (gtSpectralPolynomial lam)
    (gtSpectralPolynomial_isSymmetric lam))

theorem gtPowerSumPolynomial_spec {m N : ℕ} (lam : RectanglePartition m N) :
    TypeC.powerSumAlgHom m (gtPowerSumPolynomial lam) = gtSpectralPolynomial lam :=
  Classical.choose_spec (TypeC.symmetric_mem_powerSumAlgHom_range (gtSpectralPolynomial lam)
    (gtSpectralPolynomial_isSymmetric lam))

def gtOrdinaryTracePolynomial {m N : ℕ} (lam : RectanglePartition m N) : MvPolynomial ℕ ℂ :=
  MvPolynomial.aeval TypeC.ordinaryTraceSubstitution (gtPowerSumPolynomial lam)

theorem gtOrdinaryTracePolynomial_spec {m N : ℕ} (lam : RectanglePartition m N) :
    MvPolynomial.aeval (TypeC.chebyshevTracePower m) (gtOrdinaryTracePolynomial lam) =
      gtSpectralPolynomial lam := by
  unfold gtOrdinaryTracePolynomial
  rw [MvPolynomial.comp_aeval_apply]
  simp only [TypeC.ordinaryTraceSubstitution_chebyshev_spec]
  exact gtPowerSumPolynomial_spec lam
end BaileyKeating.TypeD
