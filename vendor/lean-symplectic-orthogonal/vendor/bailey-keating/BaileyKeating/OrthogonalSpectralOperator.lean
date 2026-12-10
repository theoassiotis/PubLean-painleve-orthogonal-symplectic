import BaileyKeating.OrthogonalDualCauchy
import BaileyKeating.ChebyshevFirstKindDifferential
import BaileyKeating.SeparatedSpectralOperator
import BaileyKeating.SpectralVandermonde
import BaileyKeating.SchurNormalization

/-! # Type-D cosine alternant eigenfunctions

The independent-coordinate operator has drift `-y`, instead of the type-C
drift `-3y`. Its monic cosine alternants have eigenvalue minus the sum of the
squared degrees. Subtracting the denominator energy gives the positive type-D
energy `∑ λᵢ(λᵢ+2(m-1-i))`. These are polynomial identities, including all
collisions. No Haar/GT identity is assumed here.
-/

noncomputable section
namespace BaileyKeating.TypeD
open Matrix Finset Polynomial.Chebyshev

theorem cosinePolynomial_differential (n : ℕ) :
    (4-Polynomial.X^2)*(cosinePolynomial ℂ n).derivative.derivative -
      Polynomial.X*(cosinePolynomial ℂ n).derivative =
        -((n : ℂ)^2) • cosinePolynomial ℂ n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [cosinePolynomial, if_neg hn]
    have h := TypeC.C_differential_equation (n : ℤ)
    simp only [Int.cast_natCast, Algebra.smul_def, map_neg, map_pow, map_natCast] at h ⊢
    linear_combination h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralSeparatedOperator (ι : Type*) [Fintype ι] :
    MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i, (((4-MvPolynomial.X i^2) : MvPolynomial ι ℂ) •
      ((MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap) -
    (MvPolynomial.X i : MvPolynomial ι ℂ) • (MvPolynomial.pderiv i).toLinearMap)

omit [DecidableEq ι] in
@[simp] theorem spectralSeparatedOperator_apply (p : MvPolynomial ι ℂ) :
    spectralSeparatedOperator ι p = ∑ i,
      ((4-MvPolynomial.X i^2)*MvPolynomial.pderiv i (MvPolynomial.pderiv i p) -
        MvPolynomial.X i*MvPolynomial.pderiv i p) := by
  simp only [spectralSeparatedOperator, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, Derivation.coeFn_coe, smul_eq_mul]

theorem spectralSeparatedOperator_product (f : ι → Polynomial ℂ) :
    spectralSeparatedOperator ι (∏ i, TypeC.spectralUnivariate i (f i)) =
      ∑ i, TypeC.spectralUnivariate i ((4-Polynomial.X^2)*(f i).derivative.derivative -
        Polynomial.X*(f i).derivative) * ∏ j ∈ univ.erase i, TypeC.spectralUnivariate j (f j) := by
  have h (i j : ι) (hji : j ≠ i) :
      MvPolynomial.pderiv i (TypeC.spectralUnivariate j (f j)) = 0 := by
    rw [TypeC.pderiv_spectralUnivariate, if_neg (Ne.symm hji)]
  rw [spectralSeparatedOperator_apply]
  apply sum_congr rfl
  intro i _
  rw [derivation_prod_single_twice _ _ _ i (mem_univ i) (fun j _ => h i j),
    derivation_prod_single _ _ _ i (mem_univ i) (fun j _ => h i j)]
  simp only [TypeC.pderiv_spectralUnivariate, ite_true]
  simp only [TypeC.spectralUnivariate, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
  ring

theorem spectralSeparatedOperator_cosine_product (d : ι → ℕ) :
    spectralSeparatedOperator ι (∏ i, TypeC.spectralUnivariate i (cosinePolynomial ℂ (d i))) =
      -(∑ i, (d i : ℂ)^2) • ∏ i, TypeC.spectralUnivariate i (cosinePolynomial ℂ (d i)) := by
  rw [spectralSeparatedOperator_product]
  simp_rw [cosinePolynomial_differential]
  calc
    _ = ∑ i, (-((d i : ℂ)^2)) • ∏ j, TypeC.spectralUnivariate j (cosinePolynomial ℂ (d j)) := by
      apply sum_congr rfl
      intro i _
      simp only [TypeC.spectralUnivariate, map_smul, smul_mul_assoc]
      rw [Finset.mul_prod_erase _ (fun j => Polynomial.aeval (MvPolynomial.X j)
        (cosinePolynomial ℂ (d j))) (mem_univ i)]
    _ = _ := by rw [← Finset.sum_smul, Finset.sum_neg_distrib]

def spectralCosineAlternant (d : ι → ℕ) : Matrix ι ι (MvPolynomial ι ℂ) :=
  .of fun i j => TypeC.spectralUnivariate j (cosinePolynomial ℂ (d i))

theorem spectralSeparatedOperator_alternant (d : ι → ℕ) :
    spectralSeparatedOperator ι (spectralCosineAlternant d).det =
      -(∑ i, (d i : ℂ)^2) • (spectralCosineAlternant d).det := by
  have he (σ : Equiv.Perm ι) : (∑ i, (d (σ i) : ℂ)^2) = ∑ i, (d i : ℂ)^2 :=
    Equiv.sum_comp σ (fun i => (d i : ℂ)^2)
  simp only [Matrix.det_apply, spectralCosineAlternant, of_apply, map_sum,
    map_zsmul_unit, spectralSeparatedOperator_cosine_product, he, Finset.smul_sum]
  apply sum_congr rfl
  intro σ _
  exact smul_comm _ _ _

def spectralDenominatorPolynomial (m : ℕ) : MvPolynomial (Fin m) ℂ :=
  (spectralCosineAlternant (fun i : Fin m => m-1-i.val)).det

theorem eval_spectralCosineAlternant {m : ℕ} (d : Fin m → ℕ) (y : Fin m → ℂ) :
    MvPolynomial.aeval y (spectralCosineAlternant d).det =
      (Matrix.of fun i j => (cosinePolynomial ℂ (d i)).eval (y j)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.aeval y (TypeC.spectralUnivariate j (cosinePolynomial ℂ (d i))) = _
  simp only [TypeC.spectralUnivariate, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

theorem spectralDenominatorPolynomial_eq_vandermonde (m : ℕ) :
    spectralDenominatorPolynomial m = TypeC.descendingVandermondePolynomial m := by
  apply MvPolynomial.funext
  intro y
  change MvPolynomial.aeval y (spectralDenominatorPolynomial m) = _
  rw [spectralDenominatorPolynomial, eval_spectralCosineAlternant]
  exact (spectralDenominator_det y).trans (TypeC.eval_descendingVandermondePolynomial m y).symm

theorem spectralDenominatorPolynomial_ne_zero (m : ℕ) :
    spectralDenominatorPolynomial m ≠ 0 := by
  rw [spectralDenominatorPolynomial_eq_vandermonde, ← TypeC.spectralWeylAlternant_det_eq_vandermonde]
  exact TypeC.spectralWeylAlternant_det_ne_zero m

def casimirEigenvalue {m N : ℕ} (lam : TypeC.RectanglePartition m N) : ℕ :=
  ∑ i, (lam.val i).val * ((lam.val i).val + 2*(m-1-i.val))

theorem casimirEigenvalue_eq_zero_iff {m N : ℕ} (lam : TypeC.RectanglePartition m N) :
    casimirEigenvalue lam = 0 ↔ lam = TypeC.zeroSignature m N := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (lam.val i).val = 0
    have hi := Finset.single_le_sum (fun j (_ : j ∈ univ) =>
      Nat.zero_le ((lam.val j).val * ((lam.val j).val + 2*(m-1-j.val)))) (mem_univ i)
    change _ ≤ casimirEigenvalue lam at hi
    rw [h] at hi
    nlinarith [Nat.zero_le (2*(m-1-i.val))]
  · intro h
    subst lam
    simp [casimirEigenvalue, TypeC.zeroSignature]

theorem casimirEigenvalue_pos {m N : ℕ} (lam : TypeC.RectanglePartition m N)
    (h : lam ≠ TypeC.zeroSignature m N) : 0 < casimirEigenvalue lam :=
  Nat.pos_of_ne_zero (fun hz => h ((casimirEigenvalue_eq_zero_iff lam).mp hz))

theorem characterDegree_energy_difference {m N : ℕ} (lam : TypeC.RectanglePartition m N) :
    (∑ i, (characterDegree lam i : ℂ)^2) -
      (∑ i : Fin m, ((m-1-i.val : ℕ) : ℂ)^2) = (casimirEigenvalue lam : ℂ) := by
  have he (i : Fin m) : (characterDegree lam i : ℂ)^2 =
      ((m-1-i.val : ℕ) : ℂ)^2 +
        (((lam.val i).val * ((lam.val i).val + 2*(m-1-i.val)) : ℕ) : ℂ) := by
    have hd : characterDegree lam i = (lam.val i).val + (m-1-i.val) := by
      unfold characterDegree
      have := i.isLt
      omega
    rw [hd]
    push_cast
    ring
  rw [← sum_sub_distrib]
  simp only [he, add_sub_cancel_left, casimirEigenvalue, Nat.cast_sum]

end BaileyKeating.TypeD
