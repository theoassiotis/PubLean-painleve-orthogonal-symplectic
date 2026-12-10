import JointMoments.PaperProposition1_4
import JointMoments.RationalTraceMonomial
import JointMoments.TraceVandermondeExpansion

/-! The rationality assertion in Proposition 1.4, p. 26 of
arXiv:2005.13961v2. Expand the labeled integrand and use the scalar Gamma
ratios before dividing by the corresponding expanded mass. -/

open CauchyMoments MeasureTheory
open scoped BigOperators

namespace JointMoments

noncomputable section

private theorem traceEvenMoment_eq_labeled_ratio {N : ℕ} (hN : 0 < N) (s : ℝ) (h : ℕ)
    (hs : -(1 / 2 : ℝ) < s) (hhs : (h : ℝ) < s + 1 / 2) :
    traceEvenMoment N s h = (∫ x : Row N, traceSum x ^ (2 * h) * huaPickrellWeight s x) /
      (∫ x : Row N, huaPickrellWeight s x) := by
  have hp (x : Row N) : |traceSum x| ^ (2 * (h : ℝ)) = traceSum x ^ (2 * h) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast,
      Even.pow_abs ⟨h, two_mul h⟩]
  have hh : -(1 / 2 : ℝ) < (h : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hI : Integrable (traceWeightedDensity (N := N) s h) :=
    (proposition2_5_huaPickrell_range N s h hN hs hh hhs).1
  have hLabel := integral_traceWeightedDensity_eq_factorial_mul_descending s h hI
  have hOrdered := traceRpowMoment_eq_ordered_integral (N := N) s h hs
  simp only [traceRpowMoment, hp] at hOrdered
  change traceEvenMoment N s h = _ at hOrdered
  have hWeight (x : Row N) : traceSum x ^ (2 * h) * huaPickrellWeight s x = traceWeightedDensity s h x := by
    unfold traceWeightedDensity
    rw [hp]
    exact mul_comm _ _
  simp_rw [hWeight]
  rw [integral_huaPickrellWeight s hN hs, hLabel, hOrdered]
  exact (mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero N)).symm

private def scaledRawMoment (N h k : ℕ) (t : PositiveParameter) : ℝ :=
  (∫ x : Row N, traceSum x ^ (2 * k) * huaPickrellWeight (t.val + ((h : ℝ) - 1 / 2)) x) /
    (∫ y : ℝ, cauchyWeight (traceMonomialExponent N h t) y) ^ N

private theorem rationalOnPositive_scaledRawMoment (N h k : ℕ) (hN : 0 < N) (hk : k ≤ h) :
    RationalOnPositive (scaledRawMoment N h k) := by
  classical
  obtain ⟨S, c, hDegree, hExpand⟩ := trace_huaPickrellWeight_finite_expansion N k hN
  have hd (d : Fin N →₀ ℕ) (hds : d ∈ S) (i : Fin N) : d i ≤ 2 * (N + h - 1) := by
    have hi := hDegree d hds i
    omega
  let F := fun (d : Fin N →₀ ℕ) (t : PositiveParameter) (x : Row N) =>
    (∏ i : Fin N, x i ^ d i) * ∏ i : Fin N, cauchyWeight (traceMonomialExponent N h t) (x i)
  have hRat := RationalOnPositive.finset_sum S
    (fun d t => (c d : ℝ) * ((∫ x, F d t x) / (∫ y : ℝ, cauchyWeight (traceMonomialExponent N h t) y) ^ N))
    (fun d hds => RationalOnPositive.const_mul _
      (rationalOnPositive_traceMonomial_product_ratio N h hN d (hd d hds)))
  convert hRat using 1
  funext t
  have hPoint (x : Row N) : traceSum x ^ (2 * k) * huaPickrellWeight (t.val + ((h : ℝ) - 1 / 2)) x =
      ∑ d ∈ S, (c d : ℝ) * F d t x := by
    rw [hExpand]
    apply Finset.sum_congr rfl
    intro d hds
    congr 1
    unfold F
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [cauchyWeight, traceMonomialExponent]
    congr 2
    ring
  unfold scaledRawMoment
  simp_rw [hPoint]
  have hFI (d : Fin N →₀ ℕ) (hds : d ∈ S) : Integrable (fun x => (c d : ℝ) * F d t x) :=
    (integrable_traceMonomial_product N h hN d (hd d hds) t).const_mul _
  rw [integral_finsetSum S hFI, Finset.sum_div]
  simp only [integral_const_mul, mul_div_assoc]

private theorem rationalOnPositive_traceEvenMoment (N h : ℕ) (hN : 0 < N) :
    RationalOnPositive (fun t : PositiveParameter => traceEvenMoment N (t.val + ((h : ℝ) - 1 / 2)) h) := by
  let s := fun t : PositiveParameter => t.val + ((h : ℝ) - 1 / 2)
  have hs (t : PositiveParameter) : -(1 / 2 : ℝ) < s t := by
    dsimp [s]
    linarith [t.property, Nat.cast_nonneg (α := ℝ) h]
  have hDen (t : PositiveParameter) : scaledRawMoment N h 0 t ≠ 0 := by
    unfold scaledRawMoment
    simp only [Nat.mul_zero, pow_zero, one_mul]
    rw [integral_huaPickrellWeight (s t) hN (hs t)]
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero N)
      (huaPickrellNormalizer_pos N (s t) (hs t)).ne')
      (pow_ne_zero _ (traceMonomial_weight_integral_pos N h hN t).ne')
  have hRat := (rationalOnPositive_scaledRawMoment N h h hN le_rfl).div
    (rationalOnPositive_scaledRawMoment N h 0 hN (Nat.zero_le h)) hDen
  convert hRat using 1
  funext t
  have hhs : (h : ℝ) < s t + 1 / 2 := by dsimp [s]; linarith [t.property]
  rw [traceEvenMoment_eq_labeled_ratio hN (s t) h (hs t) hhs]
  unfold scaledRawMoment
  simp only [Nat.mul_zero, pow_zero, one_mul]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ (traceMonomial_weight_integral_pos N h hN t).ne')]

/-- The exact rationality clause of Proposition 1.4, on its full real half-line. -/
theorem traceEvenMoment_rational (N h : ℕ) (hN : 0 < N) (_hh : 0 < h) :
    ∃ P Q : Polynomial ℝ, ∀ s : ℝ, (h : ℝ) - 1 / 2 < s →
      Integrable (fun x => traceSum x ^ (2 * h)) (huaPickrell N s) ∧
      Q.eval s ≠ 0 ∧ traceEvenMoment N s h = P.eval s / Q.eval s := by
  obtain ⟨P, Q, hPQ⟩ := exists_polynomials_of_rationalOnPositive_shift
    (fun s => traceEvenMoment N s h) ((h : ℝ) - 1 / 2) (rationalOnPositive_traceEvenMoment N h hN)
  refine ⟨P, Q, fun s hs => ⟨?_, hPQ s hs⟩⟩
  exact integrable_evenTrace hN s h (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by linarith)

/-- Proposition 1.4, including rational dependence and the moment formula. -/
theorem proposition1_4 : Proposition1_4 :=
  ⟨huaPickrellPointLawExists, fun s h μ => proposition1_4_moment_formula s h μ, traceEvenMoment_rational⟩

end
end JointMoments
