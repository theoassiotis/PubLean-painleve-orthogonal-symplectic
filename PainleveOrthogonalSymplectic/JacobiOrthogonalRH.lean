import PainleveOrthogonalSymplectic.TricomiHankel
import SymplecticOrthogonal.JacobiOrthogonality
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Ring.GeomSum

/-! Actual monic orthogonal polynomials for the inverse-deformed Jacobi weight.
The Gram–Schmidt closure follows the pinned deformed-Laguerre construction,
with compact Jacobi integrability and support proved for the present weight.
The Cauchy transform has a checked uniform complex large-argument normalization.
-/

open MeasureTheory Polynomial Set Filter Finset SymplecticOrthogonal
open scoped BigOperators Topology

namespace PainleveOrthogonalSymplectic

noncomputable section

def inverseJacobiWeight (a b t x : ℝ) : ℝ := jacobiWeight a b x * Real.exp (-t / x)

def inverseJacobiPairing (a b t : ℝ) (P Q : ℝ[X]) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, P.eval x * Q.eval x * inverseJacobiWeight a b t x

theorem inverseJacobiWeight_pos (a b t : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < inverseJacobiWeight a b t x := mul_pos (jacobiWeight_pos hx) (Real.exp_pos _)

theorem integrableOn_inverseJacobiPairing {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) (P Q : ℝ[X]) :
    IntegrableOn (fun x => P.eval x * Q.eval x * inverseJacobiWeight a b t x) (Ioo 0 1) := by
  have hi := integrableOn_jacobiWeight_mul_polynomial ha hb (P * Q)
  have hm : Measurable (fun x : ℝ => Real.exp (-t / x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.div measurable_id)
  have hbound : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖Real.exp (-t / x)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx.1.le
  refine (hi.mul_bdd hm.aestronglyMeasurable hbound).congr ?_
  filter_upwards [] with x
  simp only [Polynomial.eval_mul, inverseJacobiWeight]
  ring

private theorem inverseJacobiPairing_self_nonneg (a b t : ℝ) (P : ℝ[X]) :
    0 ≤ inverseJacobiPairing a b t P P := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact mul_nonneg (mul_self_nonneg _) (inverseJacobiWeight_pos a b t hx).le

private theorem inverseJacobiPairing_self_pos {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) {P : ℝ[X]} (hP : P ≠ 0) : 0 < inverseJacobiPairing a b t P P := by
  let f (x : ℝ) := P.eval x * P.eval x * inverseJacobiWeight a b t x
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact mul_nonneg (mul_self_nonneg _) (inverseJacobiWeight_pos a b t hx).le
  change 0 < ∫ x in Ioo (0 : ℝ) 1, f x
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn (integrableOn_inverseJacobiPairing ha hb ht P P)]
  let U := {x : ℝ | P.eval x ≠ 0} ∩ Ioo 0 1
  have hU : IsOpen U := (isOpen_ne_fun P.continuous continuous_const).inter isOpen_Ioo
  have hUn : U.Nonempty := by
    by_contra h
    apply (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).not_finite
    refine (Polynomial.finite_setOfPred_isRoot hP).subset ?_
    intro x hx
    by_contra hroot
    exact h ⟨x, hroot, hx⟩
  have hsub : U ⊆ Function.support f ∩ Ioo 0 1 := by
    intro x hx
    exact ⟨mul_ne_zero (mul_ne_zero hx.1 hx.1) (inverseJacobiWeight_pos a b t hx.2).ne', hx.2⟩
  exact (hU.measure_pos volume hUn).trans_le (measure_mono hsub)

@[instance_reducible]
private def jacobiPolynomialCore {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) :
    InnerProductSpace.Core ℝ ℝ[X] where
  inner := inverseJacobiPairing a b t
  conj_inner_symm P Q := by
    change inverseJacobiPairing a b t Q P = inverseJacobiPairing a b t P Q
    simp only [inverseJacobiPairing, mul_comm (Q.eval _) (P.eval _)]
  re_inner_nonneg P := inverseJacobiPairing_self_nonneg a b t P
  add_left P Q R := by
    simp only [inverseJacobiPairing, Polynomial.eval_add, add_mul]
    exact integral_add (integrableOn_inverseJacobiPairing ha hb ht P R)
      (integrableOn_inverseJacobiPairing ha hb ht Q R)
  smul_left P Q c := by
    change inverseJacobiPairing a b t (c • P) Q = c * inverseJacobiPairing a b t P Q
    simp only [inverseJacobiPairing, Polynomial.eval_smul, smul_eq_mul, mul_assoc, integral_const_mul]
  definite P hP := by
    by_contra hp
    exact (inverseJacobiPairing_self_pos ha hb ht hp).ne' hP

/-- The actual monic polynomial family for the inverse-deformed Jacobi weight. -/
def jacobiOrthogonalPolynomial {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) : ℝ[X] := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := jacobiPolynomialCore ha hb ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  exact InnerProductSpace.gramSchmidt ℝ (fun i : ℕ => X ^ i) n

set_option maxHeartbeats 600000 in
theorem jacobiOrthogonalPolynomial_monic_natDegree {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    (jacobiOrthogonalPolynomial ha hb ht n).Monic ∧
      (jacobiOrthogonalPolynomial ha hb ht n).natDegree = n := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := jacobiPolynomialCore ha hb ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  let f (j : ℕ) : ℝ[X] := X ^ j
  let P := InnerProductSpace.gramSchmidt ℝ f
  change (P n).Monic ∧ (P n).natDegree = n
  have hle (i : ℕ) : (P i).natDegree ≤ i := by
    have hspan : Submodule.span ℝ (f '' Set.Iic i) ≤ Polynomial.degreeLE ℝ i := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change f j ∈ Polynomial.degreeLE ℝ i
      apply Polynomial.mem_degreeLE.mpr
      rw [show f j = X ^ j from rfl, Polynomial.degree_X_pow]
      exact_mod_cast (show j ≤ i from hj)
    have hmem : P i ∈ Submodule.span ℝ (f '' Set.Iic i) :=
      InnerProductSpace.gramSchmidt_mem_span ℝ f (show i ≤ i from le_rfl)
    exact natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (hspan hmem))
  have hc : (P n).coeff n = 1 := by
    have he := congrArg (fun p : ℝ[X] => p.coeff n) (InnerProductSpace.gramSchmidt_def'' ℝ f n)
    change (X ^ n : ℝ[X]).coeff n =
      (P n + ∑ j ∈ Finset.Iio n, (inner ℝ (P j) (f n) / ‖P j‖ ^ 2) • P j).coeff n at he
    rw [coeff_X_pow_self, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero (fun j hj => by
        rw [Polynomial.coeff_smul, coeff_eq_zero_of_natDegree_lt
          ((hle j).trans_lt (Finset.mem_Iio.mp hj)), smul_zero]), add_zero] at he
    exact he.symm
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n (hle n) hc,
    natDegree_eq_of_le_of_coeff_ne_zero (hle n) (hc ▸ one_ne_zero)⟩

theorem jacobiOrthogonalPolynomial_orthogonal {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) {i j : ℕ} (hij : i ≠ j) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht i)
      (jacobiOrthogonalPolynomial ha hb ht j) = 0 := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := jacobiPolynomialCore ha hb ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  exact InnerProductSpace.gramSchmidt_orthogonal ℝ (fun k : ℕ => (X : ℝ[X]) ^ k) hij

theorem jacobiOrthogonalPolynomial_monomial_orthogonal {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n m : ℕ) (hm : m < n) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht n) (X ^ m) = 0 := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := jacobiPolynomialCore ha hb ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  exact InnerProductSpace.gramSchmidt_inv_triangular ℝ (fun k : ℕ => (X : ℝ[X]) ^ k) hm

def jacobiOrthogonalNorm {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) : ℝ :=
  let P := jacobiOrthogonalPolynomial ha hb ht n
  inverseJacobiPairing a b t P P

theorem jacobiOrthogonalNorm_pos {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    0 < jacobiOrthogonalNorm ha hb ht n :=
  inverseJacobiPairing_self_pos ha hb ht (jacobiOrthogonalPolynomial_monic_natDegree ha hb ht n).1.ne_zero

/-- The first nonzero monomial moment is exactly the positive squared norm. -/
theorem jacobiOrthogonalPolynomial_leading_moment {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht n) (X ^ n) =
      jacobiOrthogonalNorm ha hb ht n := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := jacobiPolynomialCore ha hb ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  let f (j : ℕ) : ℝ[X] := X ^ j
  let P := InnerProductSpace.gramSchmidt ℝ f
  have he := congrArg (fun Q : ℝ[X] => inner ℝ (P n) Q) (InnerProductSpace.gramSchmidt_def'' ℝ f n)
  rw [inner_add_right, inner_sum] at he
  have hz : (∑ j ∈ Finset.Iio n, inner ℝ (P n) ((inner ℝ (P j) (f n) / ‖P j‖ ^ 2) • P j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ f
      (Nat.ne_of_gt (Finset.mem_Iio.mp hj)), mul_zero]
  change inner ℝ (P n) (f n) = inner ℝ (P n) (P n) +
    ∑ j ∈ Finset.Iio n, inner ℝ (P n) ((inner ℝ (P j) (f n) / ‖P j‖ ^ 2) • P j) at he
  rw [hz, add_zero] at he
  exact he

/-- Polynomial-weight moments, viewed in the complex plane. -/
def jacobiMomentDensity (a b t : ℝ) (P : ℝ[X]) (k : ℕ) (x : ℝ) : ℂ :=
  (P.eval x * x ^ k * inverseJacobiWeight a b t x : ℝ)

private theorem jacobiMomentDensity_pow (a b t : ℝ) (P : ℝ[X]) (k : ℕ) (x : ℝ) :
    jacobiMomentDensity a b t P k x = (x : ℂ) ^ k * jacobiMomentDensity a b t P 0 x := by
  simp only [jacobiMomentDensity, pow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem integrableOn_jacobiMomentDensity {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) (P : ℝ[X]) (k : ℕ) :
    IntegrableOn (jacobiMomentDensity a b t P k) (Ioo (0 : ℝ) 1) := by
  have h := (integrableOn_inverseJacobiPairing ha hb ht P (X ^ k)).ofReal (𝕜 := ℂ)
  refine h.congr ?_
  filter_upwards [] with x
  simp only [jacobiMomentDensity, Polynomial.eval_pow, Polynomial.eval_X] <;> rfl

private theorem integral_jacobiMomentDensity_eq_pairing (a b t : ℝ) (P : ℝ[X]) (k : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, jacobiMomentDensity a b t P k x) =
      (inverseJacobiPairing a b t P (X ^ k) : ℂ) := by
  simp only [jacobiMomentDensity, integral_complex_ofReal, inverseJacobiPairing,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- The resolvent with denominator `z-x`; its negative is the usual Cauchy integral. -/
def inverseJacobiResolvent (a b t : ℝ) (P : ℝ[X]) (z : ℂ) : ℂ :=
  ∫ x in Ioo (0 : ℝ) 1, jacobiMomentDensity a b t P 0 x / (z - (x : ℂ))

/-- The standard normalized Cauchy transform `(2πi)⁻¹ ∫ P(x)w(x)/(x-z) dx`. -/
def inverseJacobiCauchyTransform (a b t : ℝ) (P : ℝ[X]) (z : ℂ) : ℂ :=
  -inverseJacobiResolvent a b t P z / (2 * (Real.pi : ℂ) * Complex.I)

private theorem resolvent_denominator_bound {z : ℂ} (hz : 1 < ‖z‖) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : ‖z‖ - 1 ≤ ‖z - (x : ℂ)‖ := by
  have hnorm : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2.le
  have h := norm_sub_norm_le z (x : ℂ)
  linarith

private theorem resolvent_factor_bound {z : ℂ} (hz : 1 < ‖z‖) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : ‖(z - (x : ℂ))⁻¹‖ ≤ 1 / (‖z‖ - 1) := by
  rw [norm_inv, one_div]
  exact inv_anti₀ (by linarith) (resolvent_denominator_bound hz hx)

theorem integrableOn_jacobiMomentResolvent {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) (P : ℝ[X]) (k : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    IntegrableOn (fun x => jacobiMomentDensity a b t P k x / (z - (x : ℂ))) (Ioo (0 : ℝ) 1) := by
  have hm : Measurable (fun x : ℝ => (z - (x : ℂ))⁻¹) :=
    (measurable_const.sub Complex.continuous_ofReal.measurable).inv
  have hi := (integrableOn_jacobiMomentDensity ha hb ht P k).mul_bdd hm.aestronglyMeasurable
    ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun x hx => resolvent_factor_bound hz hx)
  refine hi.congr ?_
  filter_upwards [] with x
  rw [div_eq_mul_inv]

private theorem finite_resolvent_expansion (n : ℕ) (x z : ℂ) (hz : z - x ≠ 0) :
    z ^ (n + 1) / (z - x) =
      (∑ k ∈ range (n + 1), x ^ k * z ^ (n - k)) + x ^ (n + 1) / (z - x) := by
  have h := geom_sum₂_mul x z (n + 1)
  simp only [Nat.add_sub_cancel_right] at h
  apply (div_eq_iff hz).mpr
  rw [add_mul, div_mul_cancel₀ _ hz]
  linear_combination h

/-- Exact moment cancellation in the Cauchy transform: the first nonzero coefficient
is the positive monic squared norm, and the remainder is one ordinary resolvent. -/
theorem jacobiOrthogonalResolvent_expansion {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    z ^ (n + 1) * inverseJacobiResolvent a b t (jacobiOrthogonalPolynomial ha hb ht n) z =
      (jacobiOrthogonalNorm ha hb ht n : ℂ) +
        ∫ x in Ioo (0 : ℝ) 1,
          jacobiMomentDensity a b t (jacobiOrthogonalPolynomial ha hb ht n) (n + 1) x / (z - (x : ℂ)) := by
  let P := jacobiOrthogonalPolynomial ha hb ht n
  have hI (k : ℕ) := integrableOn_jacobiMomentDensity ha hb ht P k
  have hR := integrableOn_jacobiMomentResolvent ha hb ht P (n + 1) hz
  have hS : IntegrableOn (fun x => ∑ k ∈ range (n + 1),
      z ^ (n - k) * jacobiMomentDensity a b t P k x) (Ioo (0 : ℝ) 1) :=
    integrable_finsetSum _ fun k _ => (hI k).const_mul _
  have hm (k : ℕ) (hk : k < n) : (∫ x in Ioo (0 : ℝ) 1, jacobiMomentDensity a b t P k x) = 0 := by
    rw [integral_jacobiMomentDensity_eq_pairing, jacobiOrthogonalPolynomial_monomial_orthogonal ha hb ht n k hk, Complex.ofReal_zero]
  have hn : (∫ x in Ioo (0 : ℝ) 1, jacobiMomentDensity a b t P n x) = (jacobiOrthogonalNorm ha hb ht n : ℂ) := by
    rw [integral_jacobiMomentDensity_eq_pairing, jacobiOrthogonalPolynomial_leading_moment ha hb ht n]
  have hsum : (∑ k ∈ range (n + 1), z ^ (n - k) *
      ∫ x in Ioo (0 : ℝ) 1, jacobiMomentDensity a b t P k x) = (jacobiOrthogonalNorm ha hb ht n : ℂ) := by
    rw [Finset.sum_eq_single n]
    · rw [hn, Nat.sub_self, pow_zero, one_mul]
    · intro k hk hkn
      rw [hm k (by have := mem_range.mp hk; omega), mul_zero]
    · simp
  unfold inverseJacobiResolvent
  rw [← integral_const_mul]
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1,
        (∑ k ∈ range (n + 1), z ^ (n - k) * jacobiMomentDensity a b t P k x) +
        jacobiMomentDensity a b t P (n + 1) x / (z - (x : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have hden : z - (x : ℂ) ≠ 0 := norm_pos_iff.mp ((by linarith : 0 < ‖z‖ - 1).trans_le (resolvent_denominator_bound hz hx))
      have he := finite_resolvent_expansion n (x : ℂ) z hden
      calc
        _ = jacobiMomentDensity a b t P 0 x * (z ^ (n + 1) / (z - (x : ℂ))) := by ring
        _ = _ := by
          dsimp only
          rw [he, mul_add, Finset.mul_sum]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro k _
            rw [jacobiMomentDensity_pow a b t P k x]
            ring
          · rw [jacobiMomentDensity_pow a b t P (n + 1) x]
            ring
    _ = _ := by
      rw [integral_add hS hR, integral_finsetSum _ (fun k _ => (hI k).const_mul _)]
      simp only [integral_const_mul]
      rw [hsum]

/-- A quantitative large-`z` normalization, uniform over every complex direction.
It is the precise leading Cauchy-column coefficient in the finite-rank RH matrix. -/
theorem jacobiOrthogonalCauchy_normalization {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 1 < ‖z‖ →
      ‖z ^ (n + 1) * inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht n) z +
        (jacobiOrthogonalNorm ha hb ht n : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ ≤ K / (‖z‖ - 1) := by
  let P := jacobiOrthogonalPolynomial ha hb ht n
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let K : ℝ := ∫ x in Ioo (0 : ℝ) 1, ‖jacobiMomentDensity a b t P (n + 1) x‖
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  refine ⟨K / ‖c‖, div_nonneg hK (norm_nonneg _), fun z hz => ?_⟩
  let R : ℂ := ∫ x in Ioo (0 : ℝ) 1, jacobiMomentDensity a b t P (n + 1) x / (z - (x : ℂ))
  have hR : ‖R‖ ≤ K / (‖z‖ - 1) := by
    calc
      _ ≤ ∫ x in Ioo (0 : ℝ) 1, ‖jacobiMomentDensity a b t P (n + 1) x‖ / (‖z‖ - 1) := by
        apply norm_integral_le_of_norm_le ((integrableOn_jacobiMomentDensity ha hb ht P (n + 1)).norm.div_const _)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (resolvent_denominator_bound hz hx)
      _ = _ := integral_div _ _
  have he := jacobiOrthogonalResolvent_expansion ha hb ht n hz
  have herr : z ^ (n + 1) * inverseJacobiCauchyTransform a b t P z +
      (jacobiOrthogonalNorm ha hb ht n : ℂ) / c = -R / c := by
    unfold inverseJacobiCauchyTransform
    linear_combination -(c⁻¹) * he
  rw [herr, norm_div, norm_neg]
  calc
    _ ≤ (K / (‖z‖ - 1)) / ‖c‖ := div_le_div_of_nonneg_right hR (norm_nonneg _)
    _ = _ := by ring

/-- The transform is literally the standard weighted Cauchy integral. -/
theorem inverseJacobiCauchyTransform_eq_integral (a b t : ℝ) (P : ℝ[X]) (z : ℂ) :
    inverseJacobiCauchyTransform a b t P z =
      (∫ x in Ioo (0 : ℝ) 1,
        ((P.eval x * inverseJacobiWeight a b t x : ℝ) : ℂ) / ((x : ℂ) - z)) /
          (2 * (Real.pi : ℂ) * Complex.I) := by
  unfold inverseJacobiCauchyTransform inverseJacobiResolvent
  rw [← integral_neg]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only
  rw [show (x : ℂ) - z = -(z - (x : ℂ)) by ring, div_neg]
  simp only [jacobiMomentDensity, pow_zero, mul_one, neg_div]

/-- The exact large-`z` Cauchy normalization, along the full complex cocompact filter. -/
theorem jacobiOrthogonalCauchy_tendsto {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun z : ℂ => z ^ (n + 1) *
      inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht n) z)
      (cocompact ℂ) (𝓝 (-(jacobiOrthogonalNorm ha hb ht n : ℂ) /
        (2 * (Real.pi : ℂ) * Complex.I))) := by
  obtain ⟨K, hK, hbound⟩ := jacobiOrthogonalCauchy_normalization ha hb ht n
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  have hd : Tendsto (fun z : ℂ => ‖z‖ - 1) (cocompact ℂ) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right (cocompact ℂ) (-1 : ℝ) hn
  have hmajor : Tendsto (fun z : ℂ => K / (‖z‖ - 1)) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hz := squeeze_zero_norm' ((hn.eventually_gt_atTop 1).mono fun z hz => hbound z hz) hmajor
  have h := hz.sub_const ((jacobiOrthogonalNorm ha hb ht n : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))
  simpa only [add_sub_cancel_right, zero_sub, neg_div] using h

end
end PainleveOrthogonalSymplectic
