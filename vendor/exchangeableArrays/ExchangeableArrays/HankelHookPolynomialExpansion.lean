import ExchangeableArrays.HankelHookAnalyticJets
import ExchangeableArrays.HankelHookInduction

/-! The unnormalized polynomial expansions of Definition 4.16 and (62). -/

noncomputable section

open Filter Finset Polynomial
open scoped BigOperators Topology

namespace ExchangeableArrays.HankelHookInduction

open HankelPolynomialInduction

private theorem representsFromRight_of_continuous {f g : ℝ → ℂ} (hf : Continuous f)
    (he : ∀ t : ℝ, 0 < t → g t = f t) : Proposal.RepresentsFromRight f g := by
  refine ⟨he, (hf.continuousAt.continuousWithinAt :
    Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (f 0))).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  exact (he t ht).symm

private theorem coeff_rank_mul_zero (P : Coefficients) (a b : ℕ) :
    coeff (monomial 0 0 1 1 * P) a b 0 = 0 := by
  change (((Polynomial.C (Polynomial.C (Polynomial.X : Polynomial ℂ)) * P).coeff a).coeff b).coeff 0 = 0
  simp [Polynomial.coeff_C_mul]

private theorem coeff_rank_mul_succ (P : Coefficients) (a b c : ℕ) :
    coeff (monomial 0 0 1 1 * P) a b (c+1) = coeff P a b c := by
  change (((Polynomial.C (Polynomial.C (Polynomial.X : Polynomial ℂ)) * P).coeff a).coeff b).coeff (c+1) = _
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, HankelPolynomialInduction.coeff]

/-- The unnormalized positive-hook expansion of Definition 4.16.
For positive derivative order `m`, the time factor `t^(m-1)` is displayed
outside `P m`. At order zero `P 0` denotes the regular coefficient that
already absorbs the paper's `t⁻¹`. The quotient has the value at zero
given by the actual hook jet's right limit. -/
theorem sourceHookJet_polynomialExpansion {d : ℕ} (α : Times d) (l : ℕ) (i : Fin l) :
    let x : Index d := ⟨l, α⟩
    ∃ P : Fin (x.rank+1) → Proposal.FiniteCoefficients,
      (∀ m, (P m).natDegree ≤ x.weight - max 1 m.val) ∧
      (∀ m a, ((P m).coeff a).natDegree ≤ x.rank-1) ∧
      (∀ m a b, (((P m).coeff a).coeff b).natDegree ≤ x.rank) ∧
      ∀ N S : ℕ, 0 < N → Proposal.RepresentsFromRight (sourceHookJet (d+1) N S α l i)
        (Proposal.differentialQuotient x.weight x.rank
          (fun m t => (t : ℂ)^(m.val-1) * Proposal.evalFiniteCoefficients (P m) N (S : ℂ) t)
          (sourceEmptyJet (d+1) N S 0)) := by
  let x : Index d := ⟨l, α⟩
  have hl : 0 < l := Nat.zero_lt_of_lt i.isLt
  have hx : x.coefficientDegree = x.rank-1 := Index.coefficientDegree_hook l α hl
  obtain ⟨C, hC, hEq⟩ := (sourceExpanded d x).2 i
  choose Q hQ using fun m => (hC m).2
  let P (m : Fin (x.rank+1)) := monomial 0 0 1 1 * Q m
  have hBound (m : Fin (x.rank+1)) (a b c : ℕ) (hn : coeff (P m) a b c ≠ 0) :
      a ≤ x.weight - max 1 m.val ∧ b ≤ x.rank-1 ∧ c ≤ x.rank := by
    cases c with
    | zero => exact (hn (coeff_rank_mul_zero _ _ _)).elim
    | succ c =>
      have hc : coeff (C m) (a+(m.val-1)) b c ≠ 0 := by
        rw [hQ m]
        unfold HankelPolynomialInduction.coeff
        rw [Polynomial.coeff_X_pow_mul]
        exact fun h => hn ((coeff_rank_mul_succ (Q m) a b c).trans h)
      obtain ⟨ha, hb, hN, _⟩ := (hC m).1 _ _ _ hc
      rw [hx] at hb hN
      have hR : 0 < x.rank := by change 0 < l + markedRank α; omega
      have hW : 0 < x.weight := by change 0 < x.rank + α.degree; omega
      refine ⟨?_, hb, by omega⟩
      omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro m
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro a ha
    ext b c
    simp only [Polynomial.coeff_zero]
    exact not_not.mp fun hn => not_le_of_gt ha (hBound m a b c hn).1
  · intro m a
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro b hb
    ext c
    simp only [Polynomial.coeff_zero]
    exact not_not.mp fun hn => not_le_of_gt hb (hBound m a b c hn).2.1
  · intro m a b
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro c hc
    exact not_not.mp fun hn => not_le_of_gt hc (hBound m a b c hn).2.2
  · intro N S hN
    apply representsFromRight_of_continuous (continuous_sourceHookJet (d+1) N S hN α l i)
    intro t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hX : evaluation N S t X = (t : ℂ) := by simp [evaluation]
    have hEval (m : Fin (x.rank+1)) :
        (t : ℂ)^(m.val-1) * evaluation N S t (P m) = (N : ℂ) * evaluation N S t (C m) := by
      rw [hQ m, map_mul (evaluation N S t) ((X : Coefficients)^(m.val-1)) (Q m),
        map_pow (evaluation N S t) (X : Coefficients), hX]
      simp only [P, map_mul, evaluation_monomial, pow_zero, pow_one, one_mul, mul_one]
      ring
    apply (div_eq_iff (pow_ne_zero _ htC)).mpr
    change (∑ m : Fin (x.rank+1), (t : ℂ)^(m.val-1) * evaluation N S t (P m) *
      sourceFirstTimeJet (d+1) N S m.val t) = sourceHookJet (d+1) N S α l i t * (t : ℂ)^(x.weight-1)
    simp only [hEval, mul_assoc (N : ℂ), ← Finset.mul_sum]
    rw [← hEq N S hN trivial t ht]
    change (N : ℂ) * ((t : ℂ)^(x.weight-1) * (sourceHookJet (d+1) N S α l i t / (N : ℂ))) = _
    field_simp

/-- Equation (62) for the unshifted determinant, with the same numerator
bounds used in Theorems 1.9 and 1.11. The value at zero is the right limit. -/
theorem sourceEmptyJet_polynomialExpansion {d : ℕ} (α : Times d) :
    let x : Index d := ⟨0, α⟩
    ∃ P : Fin (x.rank+1) → Proposal.FiniteCoefficients,
      (∀ m, Bounds (x.weight-1) x.rank (x.rank-1) (P m)) ∧
      ∀ N S : ℕ, 0 < N → Proposal.RepresentsFromRight (sourceEmptyJet (d+1) N S α)
        (Proposal.differentialQuotient x.weight x.rank
          (fun m t => Proposal.evalFiniteCoefficients (P m) N (S : ℂ) t) (sourceEmptyJet (d+1) N S 0)) := by
  let x : Index d := ⟨0, α⟩
  obtain ⟨P, hP, hEq⟩ := (sourceExpanded d x).1 rfl
  refine ⟨P, fun m => (hP m).1, ?_⟩
  intro N S hN
  apply representsFromRight_of_continuous (continuous_sourceEmptyJet (d+1) N S hN α)
  intro t ht
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  apply (div_eq_iff (pow_ne_zero _ htC)).mpr
  change (∑ m : Fin (x.rank+1), evaluation N S t (P m) * sourceFirstTimeJet (d+1) N S m.val t) =
    sourceEmptyJet (d+1) N S α t * (t : ℂ)^(x.weight-1)
  rw [← hEq N S hN trivial t ht, mul_comm]

end ExchangeableArrays.HankelHookInduction
