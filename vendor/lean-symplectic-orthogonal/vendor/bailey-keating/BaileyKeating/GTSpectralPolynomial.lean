import BaileyKeating.GTWeylInvariance
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-! # The literal GT sum as a polynomial in the inverse-pair spectral coordinates -/

noncomputable section
namespace BaileyKeating.TypeC
open Matrix Finset Polynomial.Chebyshev

theorem C_eval_laurent_nat (n : ℕ) (x : ℂˣ) :
    (Polynomial.Chebyshev.C ℂ (n : ℤ)).eval ((x : ℂ) + (x : ℂ)⁻¹) =
      (x : ℂ) ^ n + ((x : ℂ)⁻¹) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp
  | more n h₀ h₁ =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega, C_add_two]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, h₀, h₁, pow_succ]
    field_simp
    ring

theorem C_eval_laurent (n : ℤ) (x : ℂˣ) :
    (Polynomial.Chebyshev.C ℂ n).eval ((x : ℂ) + (x : ℂ)⁻¹) =
      (x : ℂ) ^ n + (x : ℂ) ^ (-n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, _root_.zpow_neg, inv_pow] using C_eval_laurent_nat n x
  | negSucc n =>
    rw [Int.negSucc_eq, C_neg, ← Int.natCast_succ]
    simpa only [neg_neg, _root_.zpow_neg, zpow_natCast, inv_pow, add_comm] using C_eval_laurent_nat (n + 1) x

theorem sum_inverted_monomial {m : ℕ} (w : Fin m → ℤ) (x : Fin m → ℂˣ) :
    (∑ s : Fin m → Bool, ∏ j, (invertParameters s x j : ℂ) ^ w j) =
      ∏ j, ((x j : ℂ) ^ w j + (x j : ℂ) ^ (-w j)) := by
  let f : Fin m → Bool → ℂ := fun j b => (((if b then (x j)⁻¹ else x j : ℂˣ) : ℂ) ^ w j)
  have he : (∑ s : Fin m → Bool, ∏ j, (invertParameters s x j : ℂ) ^ w j) =
      ∏ j, ∑ b : Bool, f j b := (Fintype.prod_sum f).symm
  rw [he]
  apply Finset.prod_congr rfl
  intro j _
  simp [f, _root_.zpow_neg, add_comm]

/-- Averaging the already invariant GT sum over inversions removes all Laurent variables. -/
theorem gtSymplecticSchur_chebyshev_sum {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → ℂˣ) :
    (2 : ℂ) ^ m * gtSymplecticSchur lam x =
      ∑ p : Pattern lam, ∏ j : Fin m,
        (Polynomial.Chebyshev.C ℂ (weight p.val (j.val + 1))).eval (spectralCoordinate x j) := by
  calc
    _ = ∑ s : Fin m → Bool, gtSymplecticSchur lam (invertParameters s x) := by
      simp only [gtSymplecticSchur_invertParameters, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = _ := by
      simp only [gtSymplecticSchur, patternMonomial]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [sum_inverted_monomial]
      apply Finset.prod_congr rfl
      intro j _
      exact (C_eval_laurent _ _).symm

/-- An explicit finite polynomial; the coefficient `2^(-m)` comes from inversion averaging. -/
def gtSpectralPolynomial {m N : ℕ} (lam : RectanglePartition m N) :
    MvPolynomial (Fin m) ℂ :=
  MvPolynomial.C ((2 : ℂ) ^ m)⁻¹ *
    ∑ p : Pattern lam, ∏ j : Fin m,
      Polynomial.aeval (MvPolynomial.X j) (Polynomial.Chebyshev.C ℂ (weight p.val (j.val + 1)))

theorem eval_gtSpectralPolynomial {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → ℂˣ) :
    MvPolynomial.eval (spectralCoordinate x) (gtSpectralPolynomial lam) =
      gtSymplecticSchur lam x := by
  simp only [gtSpectralPolynomial, map_mul, MvPolynomial.eval_C, map_sum, map_prod]
  have he (p : Pattern lam) (j : Fin m) :
      MvPolynomial.eval (spectralCoordinate x)
        (Polynomial.aeval (MvPolynomial.X j) (Polynomial.Chebyshev.C ℂ (weight p.val (j.val + 1)))) =
      (Polynomial.Chebyshev.C ℂ (weight p.val (j.val + 1))).eval (spectralCoordinate x j) := by
    change (MvPolynomial.aeval (spectralCoordinate x)) _ = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rfl
  simp only [he]
  rw [← gtSymplecticSchur_chebyshev_sum]
  exact inv_mul_cancel_left₀ (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0)) _


/-- Every complex number is an inverse-pair spectral coordinate. -/
theorem exists_unit_spectralCoordinate (y : ℂ) :
    ∃ x : ℂˣ, (x : ℂ) + (x : ℂ)⁻¹ = y := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y ^ 2 - 4) (by norm_num : 0 < (2 : ℕ))
  let a : ℂ := (y + s) / 2
  have hq : a ^ 2 - y * a + 1 = 0 := by
    dsimp [a]
    linear_combination (1 / 4 : ℂ) * hs
  have ha : a ≠ 0 := by
    intro h
    rw [h] at hq
    norm_num at hq
  refine ⟨Units.mk0 a ha, ?_⟩
  change a + a⁻¹ = y
  field_simp
  linear_combination hq

theorem spectralCoordinate_surjective (m : ℕ) :
    Function.Surjective (spectralCoordinate : (Fin m → ℂˣ) → (Fin m → ℂ)) := by
  intro y
  choose x hx using (fun i => exists_unit_spectralCoordinate (y i))
  exact ⟨x, funext hx⟩

/-- The explicit GT spectral polynomial is symmetric at every complex spectral tuple. -/
theorem gtSpectralPolynomial_isSymmetric {m N : ℕ} (lam : RectanglePartition m N) :
    (gtSpectralPolynomial lam).IsSymmetric := by
  intro σ
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := spectralCoordinate_surjective m y
  rw [MvPolynomial.eval_rename]
  have he : spectralCoordinate x ∘ σ = spectralCoordinate (x ∘ σ) := rfl
  rw [he, eval_gtSpectralPolynomial, eval_gtSpectralPolynomial, gtSymplecticSchur_permute]

/-- Coordinates of the explicit spectral polynomial in elementary symmetric generators. -/
def gtElementaryPolynomial {m N : ℕ} (lam : RectanglePartition m N) :
    MvPolynomial (Fin m) ℂ :=
  (MvPolynomial.esymmAlgEquiv (Fin m) ℂ (Fintype.card_fin m)).symm
    ⟨gtSpectralPolynomial lam, gtSpectralPolynomial_isSymmetric lam⟩

theorem gtElementaryPolynomial_spec {m N : ℕ} (lam : RectanglePartition m N) :
    (MvPolynomial.esymmAlgHom (Fin m) ℂ m (gtElementaryPolynomial lam)).val =
      gtSpectralPolynomial lam := by
  exact congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin m) ℂ
    (Fintype.card_fin m)).apply_symm_apply _)

end BaileyKeating.TypeC
