import ExchangeableArrays.HankelHookInductionLocal
import ExchangeableArrays.HankelAppendixCoefficientPolynomials
import ExchangeableArrays.HankelAppendixB

/-!
# Lower matrix terms in the shifted-hook induction

The direct term in (54) uses the padded hook vector and its first-time
derivative. The (Q_1,Q_0,Q_2) terms use the lowered second-time exponent and
the literal affine expansions of the appendix matrices.
-/

open Finset Matrix
open scoped BigOperators

namespace ExchangeableArrays.HankelHookInduction

open HankelAppendix HankelPolynomialInduction

noncomputable section

variable {d : ℕ}

/-- A single monomial times a normalized hook at an earlier index. -/
theorem sourceExpansion_hookTerm {child target : Index d} {pole v a n s : ℕ}
    (ih : ∀ x, Earlier x target → SourceExpanded x) (he : Earlier child target)
    (hb : TermBudget child target pole v a n s) (j : Fin child.size) (c : ℂ) :
    SourceExpansion target
      (fun N S t => (t : ℂ)^(target.weight-1) *
        ((c * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a *
          iteratedDeriv v (normalizedSourceHookJet (d+1) N S child.times child.size j) t) /
          (t : ℂ)^pole)) := by
  have hc : 0 < child.weight := by
    have hj := j.isLt
    unfold Index.weight Index.rank
    omega
  exact hb.expansion hc c (fun _ _ _ => trivial)
    (fun N S _ _ t _ m _ => hasDerivAt_sourceFirstTimeJet (d+1) N S m t)
    ((ih child he).2 j)

/-- A constant rectangular matrix acting on an earlier hook vector, with the
same monomial and differentiation order on every coordinate. -/
theorem sourceExpansion_hookMatrixTerm {rows : ℕ} {child target : Index d} {pole v a n s : ℕ}
    (ih : ∀ x, Earlier x target → SourceExpanded x) (he : Earlier child target)
    (hb : TermBudget child target pole v a n s)
    (M : Matrix (Fin rows) (Fin child.size) ℂ) (i : Fin rows) (c : ℂ) :
    SourceExpansion target
      (fun N S t => (t : ℂ)^(target.weight-1) *
        ((c * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a * M.mulVec (fun j =>
          iteratedDeriv v (normalizedSourceHookJet (d+1) N S child.times child.size j) t) i) /
          (t : ℂ)^pole)) := by
  let F (j : Fin child.size) (N S : ℕ) (t : ℝ) :=
    iteratedDeriv v (normalizedSourceHookJet (d+1) N S child.times child.size j) t
  let term (j : Fin child.size) (N S : ℕ) (t : ℝ) :=
    (t : ℂ)^(target.weight-1) *
      ((c * M i j * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a * F j N S t) / (t : ℂ)^pole)
  have hsum : SourceExpansion target (fun N S t => ∑ j, term j N S t) := by
    apply HasExpansion.sum
    intro j _
    exact sourceExpansion_hookTerm ih he hb j (c * M i j)
  refine hsum.congr ?_
  intro N S _ _ t _
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [F, term]
  ring

/-- The same matrix action on a padded hook vector, where the final coordinate
is zero and the other indices are offset by `r`. -/
theorem sourceExpansion_paddedHookMatrixTerm {l r : ℕ} {target : Index d} {pole v a n s : ℕ}
    (β : Times d) (ih : ∀ x, Earlier x target → SourceExpanded x)
    (he : Earlier ⟨l-1+r, β⟩ target) (hb : TermBudget ⟨l-1+r, β⟩ target pole v a n s)
    (M : Matrix (Fin l) (Fin l) ℂ) (i : Fin l) (c : ℂ) :
    SourceExpansion target
      (fun N S t => (t : ℂ)^(target.weight-1) *
        ((c * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a * M.mulVec (fun j =>
          if hj : j.val+1 < l then
            iteratedDeriv v
              (normalizedSourceHookJet (d+1) N S β (l-1+r) ⟨j.val+r, by omega⟩) t
          else 0) i) / (t : ℂ)^pole)) := by
  let term (j : Fin l) (N S : ℕ) (t : ℝ) :=
    if hj : j.val+1 < l then
      (t : ℂ)^(target.weight-1) *
        ((c * M i j * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a *
          iteratedDeriv v
            (normalizedSourceHookJet (d+1) N S β (l-1+r) ⟨j.val+r, by omega⟩) t) /
          (t : ℂ)^pole)
    else 0
  have hsum : SourceExpansion target (fun N S t => ∑ j, term j N S t) := by
    apply HasExpansion.sum
    intro j _
    by_cases hj : j.val+1 < l
    · let p : Fin (l-1+r) := ⟨j.val+r, by omega⟩
      simpa only [term, dite_eq_left hj, p] using
        sourceExpansion_hookTerm ih he hb p (c * M i j)
    · simpa only [term, dite_eq_right hj] using
        (HasExpansion.zero : SourceExpansion target (fun _ _ _ => 0))
  refine hsum.congr ?_
  intro N S _ _ t _
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val+1 < l
  · simp only [term, dite_eq_left hj]
    ring
  · simp [term, hj]

/-- The direct term in (54) with either zero or one first-time derivative. -/
theorem sourceExpansion_lower54_direct_monomial (α : Times d) (l : ℕ) (hl : 3 ≤ l)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x)
    (i : Fin l) (c : ℂ) (v : ℕ) (hv : v ≤ 1) :
    SourceExpansion ⟨l, α⟩
      (fun N S t => (t : ℂ)^((Index.mk l α).weight-1) *
        ((c * (N : ℂ)) * (B l).mulVec (fun j =>
          if hj : j.val+1 < l then
            iteratedDeriv v (normalizedSourceHookJet (d+1) N S α (l-1) ⟨j.val, by omega⟩) t
          else 0) i)) := by
  obtain ⟨he, hb⟩ := lower54_direct α l v hl hv
  simpa only [Nat.add_zero, pow_zero, pow_one, mul_one, div_one] using
    sourceExpansion_paddedHookMatrixTerm (r := 0) α ih he hb (B l) i c

/-- The complete direct term of (54), with the two summands of its time operator. -/
theorem sourceExpansion_lower54_direct (α : Times d) (l : ℕ) (hl : 3 ≤ l)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x)
    (i : Fin l) (c : ℂ) :
    SourceExpansion ⟨l, α⟩
      (fun N S t => (t : ℂ)^((Index.mk l α).weight-1) *
        (c * (B l).mulVec (fun j =>
          if hj : j.val+1 < l then
            let H := normalizedSourceHookJet (d+1) N S α (l-1) ⟨j.val, by omega⟩
            (N : ℂ)/2 * deriv H t - (N : ℂ)/2 * H t
          else 0) i)) := by
  have h₁ := sourceExpansion_lower54_direct_monomial α l hl ih i (c/2) 1 (by decide)
  have h₀ := sourceExpansion_lower54_direct_monomial α l hl ih i (-c/2) 0 (by decide)
  refine (h₁.add h₀).congr ?_
  intro N S _ _ t _
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, iteratedDeriv_one, iteratedDeriv_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val+1 < l
  · simp only [dite_eq_left hj]
    ring
  · simp [hj]

/-- A lower matrix with constant entries multiplied by a single monomial.
It is used for the (Q) matrices after expanding their parameter entries. -/
theorem sourceExpansion_lower54_matrix_monomial (α : Times d) (a l b : ℕ)
    (ha : a ≤ α 0) (hl : 3 ≤ l) (hb₁ : 0 < b) (hb₂ : b ≤ 2)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x)
    (M : Matrix (Fin l) (Fin (l-b)) ℂ) (i : Fin l) (c : ℂ) (u n s : ℕ)
    (hu : u ≤ 1) (hn : n ≤ b) (hs : s ≤ b) :
    SourceExpansion ⟨l, α⟩
      (fun N S t => (t : ℂ)^((Index.mk l α).weight-1) *
        ((c * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^u *
          M.mulVec (fun j => normalizedSourceHookJet (d+1) N S (lowerSecond α a) (l-b) j t) i) /
          (t : ℂ)^(α 0-a+1))) := by
  obtain ⟨he, hb⟩ := lower54_coefficient α a l b u n s ha hl hb₁ hb₂ hu hn hs
  simpa only [iteratedDeriv_zero] using sourceExpansion_hookMatrixTerm ih he hb M i c

/-- The (2tQ_1) term in (54). -/
theorem sourceExpansion_lower54_Q1 (α : Times d) (a l : ℕ) (ha : a ≤ α 0) (hl : 3 ≤ l)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x) (i : Fin l) (c : ℂ) :
    SourceExpansion ⟨l, α⟩
      (fun N S t => (t : ℂ)^((Index.mk l α).weight-1) *
        ((c * ((2*t) * (Q1 l).mulVec
          (fun j => normalizedSourceHookJet (d+1) N S (lowerSecond α a) (l-1) j t) i)) /
          (t : ℂ)^(α 0-a+1))) := by
  have h := sourceExpansion_lower54_matrix_monomial α a l 1 ha hl (by decide) (by decide)
    ih (Q1 l) i (2*c) 1 0 0 (by decide) (by decide) (by decide)
  refine h.congr ?_
  intro N S _ _ t _
  simp only [pow_zero, pow_one, mul_one]
  ring

/-- The (NQ_0) term in (54), including its shape-linear entry. -/
theorem sourceExpansion_lower54_Q0 (α : Times d) (a l : ℕ) (ha : a ≤ α 0) (hl : 3 ≤ l)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x) (i : Fin l) (c : ℂ) :
    SourceExpansion ⟨l, α⟩
      (fun N S t => (t : ℂ)^((Index.mk l α).weight-1) *
        ((c * ((N : ℂ) * (Q0 l (S : ℂ)).mulVec
          (fun j => normalizedSourceHookJet (d+1) N S (lowerSecond α a) (l-1) j t) i)) /
          (t : ℂ)^(α 0-a+1))) := by
  have h := sourceExpansion_lower54_matrix_monomial α a l 1 ha hl (by decide) (by decide) ih
  have h₀ := h (Q0 l 0) i c 0 1 0 (by decide) (by decide) (by decide)
  have h₁ := h (Q0 l 1 - Q0 l 0) i c 0 1 1 (by decide) (by decide) (by decide)
  refine (h₀.add h₁).congr ?_
  intro N S _ _ t _
  simp only [Q0_eq_shape_affine l (S : ℂ), Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one]
  ring

/-- The (NQ_2) term in (54), including all four rank and shape coefficients. -/
theorem sourceExpansion_lower54_Q2 (α : Times d) (a l : ℕ) (ha : a ≤ α 0) (hl : 3 ≤ l)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x) (i : Fin l) (c : ℂ) :
    SourceExpansion ⟨l, α⟩
      (fun N S t => (t : ℂ)^((Index.mk l α).weight-1) *
        ((c * ((N : ℂ) * (Q2 l (N : ℂ) (S : ℂ)).mulVec
          (fun j => normalizedSourceHookJet (d+1) N S (lowerSecond α a) (l-2) j t) i)) /
          (t : ℂ)^(α 0-a+1))) := by
  have h := sourceExpansion_lower54_matrix_monomial α a l 2 ha hl (by decide) (by decide) ih
  have h₀ := h (Q2 l 0 0) i c 0 1 0 (by decide) (by decide) (by decide)
  have hN := h (Q2 l 1 0 - Q2 l 0 0) i c 0 2 0 (by decide) (by decide) (by decide)
  have hS := h (Q2 l 0 1 - Q2 l 0 0) i c 0 1 1 (by decide) (by decide) (by decide)
  have hNS := h (Q2 l 1 1 - Q2 l 1 0 - Q2 l 0 1 + Q2 l 0 0) i c 0 2 1
    (by decide) (by decide) (by decide)
  refine (((h₀.add hN).add hS).add hNS).congr ?_
  intro N S _ _ t _
  simp only [Q2_eq_rank_shape_bilinear l (N : ℂ) (S : ℂ), Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one]
  ring

/-- All three lower matrices in the numerator of (54). -/
theorem sourceExpansion_lower54_matrices (α : Times d) (a l : ℕ) (ha : a ≤ α 0) (hl : 3 ≤ l)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x) (i : Fin l) (c : ℂ) :
    SourceExpansion ⟨l, α⟩
      (fun N S t =>
        let H (r : ℕ) (j : Fin r) := normalizedSourceHookJet (d+1) N S (lowerSecond α a) r j t
        (t : ℂ)^((Index.mk l α).weight-1) *
          ((c * ((2*t) * (Q1 l).mulVec (H (l-1)) i +
            (N : ℂ) * (Q0 l (S : ℂ)).mulVec (H (l-1)) i +
            (N : ℂ) * (Q2 l (N : ℂ) (S : ℂ)).mulVec (H (l-2)) i)) /
            (t : ℂ)^(α 0-a+1))) := by
  have h₁ := sourceExpansion_lower54_Q1 α a l ha hl ih i c
  have h₀ := sourceExpansion_lower54_Q0 α a l ha hl ih i c
  have h₂ := sourceExpansion_lower54_Q2 α a l ha hl ih i c
  refine ((h₁.add h₀).add h₂).congr ?_
  intro N S _ _ t _
  dsimp only
  ring

end

end ExchangeableArrays.HankelHookInduction
