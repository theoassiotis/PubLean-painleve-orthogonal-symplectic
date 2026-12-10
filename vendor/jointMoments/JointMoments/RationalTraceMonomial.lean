import JointMoments.FiniteNormalizer
import Mathlib.MeasureTheory.Integral.Pi

/-! Scalar monomial ratios for the rationality assertion in Proposition 1.4.
The positive parameter is t = s - h + 1/2, and the reused generalized
Cauchy rank is N+h, so its scalar weight is exactly (1+x²)^(-s-N). -/

open CauchyMoments MeasureTheory Polynomial
open scoped BigOperators

namespace JointMoments
noncomputable section

/-- The scalar exponent after moving the admissible half-line to t>0. -/
def traceMonomialExponent (N h : ℕ) (t : PositiveParameter) : ℝ :=
  t.val + (h : ℝ) - 1 / 2 + (N : ℝ)

/-- The scalar integral ratio appearing after the finite polynomial expansion. -/
def traceScalarMonomialRatio (N h d : ℕ) (t : PositiveParameter) : ℝ :=
  (∫ x : ℝ, x ^ d * cauchyWeight (traceMonomialExponent N h t) x) /
    (∫ x : ℝ, cauchyWeight (traceMonomialExponent N h t) x)

private theorem traceMonomialExponent_eq (N h : ℕ) (t : PositiveParameter) :
    traceMonomialExponent N h t = t.val - 1 / 2 + ((N + h : ℕ) : ℝ) := by
  unfold traceMonomialExponent
  push_cast
  ring

/-- The scalar weight is integrable throughout the complete admissible half-line. -/
theorem integrable_traceMonomial_weight (N h : ℕ) (hN : 0 < N) (t : PositiveParameter) :
    Integrable (cauchyWeight (traceMonomialExponent N h t)) := by
  apply integrable_cauchyWeight
  unfold traceMonomialExponent
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith [t.property, Nat.cast_nonneg (α := ℝ) h]

/-- Its scalar mass is strictly positive, with exactly the reference norm
at rank N+h used by the imported monomial recurrence. -/
theorem traceMonomial_weight_integral_eq_referenceNorm (N h : ℕ) (hN : 0 < N)
    (t : PositiveParameter) :
    (∫ x : ℝ, cauchyWeight (traceMonomialExponent N h t) x) =
      generalizedCauchyReferenceNorm (t.val - 1 / 2) (N + h)
        (by linarith [t.property]) (by omega) := by
  rw [traceMonomialExponent_eq]
  exact integral_cauchyWeight_eq_referenceNorm _ _ _ _

theorem traceMonomial_weight_integral_pos (N h : ℕ) (hN : 0 < N) (t : PositiveParameter) :
    0 < ∫ x : ℝ, cauchyWeight (traceMonomialExponent N h t) x := by
  rw [traceMonomial_weight_integral_eq_referenceNorm N h hN]
  exact generalizedCauchyReferenceNorm_pos _ _ _ _

/-- The coordinate degree bound from the Vandermonde square and trace
power lies strictly below the scalar integrability threshold. -/
theorem integrable_traceMonomial (N h d : ℕ) (hN : 0 < N)
    (hd : d ≤ 2 * (N + h - 1)) (t : PositiveParameter) :
    Integrable (fun x : ℝ => x ^ d * cauchyWeight (traceMonomialExponent N h t) x) := by
  apply integrable_cauchyMonomial
  have hM : 0 < N + h := by omega
  have hc : ((2 * (N + h - 1) : ℕ) : ℝ) = 2 * (((N + h : ℕ) : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hM]
    norm_num
  have hd' : (d : ℝ) ≤ 2 * (((N + h : ℕ) : ℝ) - 1) := by
    have hb : (d : ℝ) ≤ ((2 * (N + h - 1) : ℕ) : ℝ) := by exact_mod_cast hd
    rwa [hc] at hb
  rw [traceMonomialExponent_eq]
  linarith [t.property]

/-- Exact reuse of generalized-Cauchy scalar rationality at rank N+h.
The denominator is the actual scalar weight mass, not a printed normalizer. -/
theorem rationalOnPositive_traceScalarMonomialRatio (N h d : ℕ) (hN : 0 < N)
    (hd : d ≤ 2 * (N + h - 1)) :
    RationalOnPositive (traceScalarMonomialRatio N h d) := by
  have hr := rationalOnPositive_generalizedCauchyMonomialRatio (N + h) (by omega) d hd
  convert hr using 1
  funext t
  unfold traceScalarMonomialRatio
  rw [traceMonomial_weight_integral_eq_referenceNorm N h hN, traceMonomialExponent_eq]

/-- Fubini for the precise coordinate monomials in the expanded numerator. -/
theorem integral_traceMonomial_product (N h : ℕ) (d : Fin N → ℕ) (t : PositiveParameter) :
    (∫ x : Row N, (∏ i, x i ^ d i) * ∏ i, cauchyWeight (traceMonomialExponent N h t) (x i)) =
      ∏ i : Fin N, ∫ y : ℝ, y ^ d i * cauchyWeight (traceMonomialExponent N h t) y := by
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod
    (fun i : Fin N => fun y : ℝ => y ^ d i * cauchyWeight (traceMonomialExponent N h t) y)

/-- Every monomial numerator from the coordinatewise degree bound is integrable. -/
theorem integrable_traceMonomial_product (N h : ℕ) (hN : 0 < N)
    (d : Fin N → ℕ) (hd : ∀ i, d i ≤ 2 * (N + h - 1)) (t : PositiveParameter) :
    Integrable (fun x : Row N => (∏ i, x i ^ d i) *
      ∏ i, cauchyWeight (traceMonomialExponent N h t) (x i)) := by
  simp_rw [← Finset.prod_mul_distrib]
  have hi : Integrable (fun x : Row N => ∏ i,
      x i ^ d i * cauchyWeight (traceMonomialExponent N h t) (x i))
      (Measure.pi fun _ : Fin N => volume) :=
    Integrable.fintype_prod (fun i => integrable_traceMonomial N h (d i) hN (hd i) t)
  simpa only [volume_pi] using hi

/-- Normalizing a monomial product by the scalar mass to power N leaves
exactly the product of the scalar monomial ratios. -/
theorem traceMonomial_product_ratio_eq (N h : ℕ) (d : Fin N → ℕ) (t : PositiveParameter) :
    (∫ x : Row N, (∏ i, x i ^ d i) * ∏ i, cauchyWeight (traceMonomialExponent N h t) (x i)) /
      (∫ y : ℝ, cauchyWeight (traceMonomialExponent N h t) y) ^ N =
        ∏ i : Fin N, traceScalarMonomialRatio N h (d i) t := by
  rw [integral_traceMonomial_product]
  simp only [traceScalarMonomialRatio, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The normalized multivariate monomial integral is rational in the
positive parameter on its full domain. -/
theorem rationalOnPositive_traceMonomial_product_ratio (N h : ℕ) (hN : 0 < N)
    (d : Fin N → ℕ) (hd : ∀ i, d i ≤ 2 * (N + h - 1)) :
    RationalOnPositive (fun t : PositiveParameter =>
      (∫ x : Row N, (∏ i, x i ^ d i) * ∏ i, cauchyWeight (traceMonomialExponent N h t) (x i)) /
        (∫ y : ℝ, cauchyWeight (traceMonomialExponent N h t) y) ^ N) := by
  simp_rw [traceMonomial_product_ratio_eq]
  exact RationalOnPositive.finset_prod Finset.univ _ (fun i _ =>
    rationalOnPositive_traceScalarMonomialRatio N h (d i) hN (hd i))

/-- Moving a positive parameter back to its original real half-line
preserves an explicit polynomial quotient with no poles on that half-line. -/
theorem exists_polynomials_of_rationalOnPositive_shift (f : ℝ → ℝ) (c : ℝ)
    (hr : RationalOnPositive (fun t : PositiveParameter => f (t.val + c))) :
    ∃ P Q : Polynomial ℝ, ∀ s : ℝ, c < s →
      Q.eval s ≠ 0 ∧ f s = P.eval s / Q.eval s := by
  obtain ⟨p, q, hq, he⟩ := hr
  refine ⟨p.comp (X - C c), q.comp (X - C c), fun s hs => ?_⟩
  let t : PositiveParameter := ⟨s - c, sub_pos.mpr hs⟩
  have hte : t.val + c = s := by dsimp [t]; ring
  constructor
  · simpa only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] using hq t
  · simpa only [hte, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] using he t

/-- The normalized coordinate monomial integral in the original s parameter. -/
def normalizedTraceMonomial (N : ℕ) (d : Fin N → ℕ) (s : ℝ) : ℝ :=
  (∫ x : Row N, (∏ i, x i ^ d i) * ∏ i, cauchyWeight (s + (N : ℝ)) (x i)) /
    (∫ y : ℝ, cauchyWeight (s + (N : ℝ)) y) ^ N

/-- Exact scalar-product rationality on s>h-1/2, with a denominator that
has no zeros anywhere in that whole admissible half-line. -/
theorem exists_polynomials_normalizedTraceMonomial (N h : ℕ) (hN : 0 < N)
    (d : Fin N → ℕ) (hd : ∀ i, d i ≤ 2 * (N + h - 1)) :
    ∃ P Q : Polynomial ℝ, ∀ s : ℝ, (h : ℝ) - 1 / 2 < s →
      Q.eval s ≠ 0 ∧ normalizedTraceMonomial N d s = P.eval s / Q.eval s := by
  apply exists_polynomials_of_rationalOnPositive_shift _ ((h : ℝ) - 1 / 2)
  have hr := rationalOnPositive_traceMonomial_product_ratio N h hN d hd
  convert hr using 1
  funext t
  unfold normalizedTraceMonomial
  have he : t.val + ((h : ℝ) - 1 / 2) + (N : ℝ) = traceMonomialExponent N h t := by
    unfold traceMonomialExponent
    ring
  rw [he]

/-- The actual multivariate monomial numerator is integrable on precisely
the parameter half-line used for Proposition 1.4. -/
theorem integrable_traceMonomial_product_of_halfLine (N h : ℕ) (hN : 0 < N)
    (d : Fin N → ℕ) (hd : ∀ i, d i ≤ 2 * (N + h - 1))
    (s : ℝ) (hs : (h : ℝ) - 1 / 2 < s) :
    Integrable (fun x : Row N => (∏ i, x i ^ d i) *
      ∏ i, cauchyWeight (s + (N : ℝ)) (x i)) := by
  let t : PositiveParameter := ⟨s - (h : ℝ) + 1 / 2, by linarith⟩
  have he : traceMonomialExponent N h t = s + (N : ℝ) := by
    unfold traceMonomialExponent t
    ring
  simpa only [he] using integrable_traceMonomial_product N h hN d hd t

/-- The scalar mass used to normalize these multivariate monomials is
strictly positive throughout the original admissible half-line. -/
theorem traceMonomial_weight_mass_pos_of_halfLine (N h : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : (h : ℝ) - 1 / 2 < s) :
    0 < ∫ y : ℝ, cauchyWeight (s + (N : ℝ)) y := by
  let t : PositiveParameter := ⟨s - (h : ℝ) + 1 / 2, by linarith⟩
  have he : traceMonomialExponent N h t = s + (N : ℝ) := by
    unfold traceMonomialExponent t
    ring
  simpa only [he] using traceMonomial_weight_integral_pos N h hN t

end
end JointMoments
