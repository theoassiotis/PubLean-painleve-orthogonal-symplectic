import ExchangeableArrays.HankelHookExplicitJetRecurrence
import ExchangeableArrays.HankelHookInductionLowerMatrices

/-! Earlier-index expansions for the starred and higher matrix terms of (54). -/

noncomputable section

open Finset Matrix
open scoped BigOperators

namespace ExchangeableArrays.HankelHookInduction

open HankelPolynomialInduction HankelAppendix

variable {d : ℕ}

private abbrev ExpansionAtPole (x : Index d) (p : ℕ) (f : ℕ → ℕ → ℝ → ℂ) : Prop :=
  SourceExpansion x (fun N S t => (t : ℂ)^(x.weight-1)*(f N S t/(t : ℂ)^p))

private theorem ExpansionAtPole.add {x : Index d} {p : ℕ} {f g : ℕ → ℕ → ℝ → ℂ}
    (hf : ExpansionAtPole x p f) (hg : ExpansionAtPole x p g) :
    ExpansionAtPole x p (fun N S t => f N S t+g N S t) := by
  exact (HasExpansion.add hf hg).congr fun N S _ _ t _ => by rw [add_div, mul_add]

private theorem ExpansionAtPole.sum {x : Index d} {p : ℕ} {J : Type*} {s : Finset J}
    {f : J → ℕ → ℕ → ℝ → ℂ} (hf : ∀ j ∈ s, ExpansionAtPole x p (f j)) :
    ExpansionAtPole x p (fun N S t => ∑ j ∈ s, f j N S t) := by
  exact (HasExpansion.sum hf).congr fun N S _ _ t _ => by rw [Finset.sum_div, Finset.mul_sum]

private theorem paddedHookJet_iterated (l r N S v : ℕ) (β : Times d) (t : ℝ) :
    (fun j : Fin l => iteratedDeriv v (fun u => sourcePaddedHookJet (d+1) N S l r β u j) t) =
      fun j => if hj : j.val+1 < l then
        iteratedDeriv v (normalizedSourceHookJet (d+1) N S β (l-1+r) ⟨j.val+r, by omega⟩) t
      else 0 := by
  funext j
  by_cases hj : j.val+1 < l
  · simp only [sourcePaddedHookJet, dite_eq_left hj]
  · simp only [sourcePaddedHookJet, dite_eq_right hj]
    cases v <;> simp

private theorem sourceExpansion_padded {l r : ℕ} {target : Index d} {pole v n : ℕ}
    (β : Times d) (ih : ∀ x, Earlier x target → SourceExpanded x)
    (he : Earlier ⟨l-1+r, β⟩ target) (hb : TermBudget ⟨l-1+r, β⟩ target pole v 0 n 0)
    (M : Matrix (Fin l) (Fin l) ℂ) (i : Fin l) (c : ℂ) :
    ExpansionAtPole target pole (fun N S t => (c*(N : ℂ)^n) * M.mulVec (fun j =>
      iteratedDeriv v (fun u => sourcePaddedHookJet (d+1) N S l r β u j) t) i) := by
  have h := sourceExpansion_paddedHookMatrixTerm β ih he hb M i c
  simpa only [paddedHookJet_iterated, pow_zero, mul_one] using h

private theorem sourceExpansion_higherTrace (α : Times d) (a l r h : ℕ)
    (ha : a ≤ α 0) (hl : 3 ≤ l) (hh : 2 ≤ h) (hhr : h ≤ r+1)
    (j : Fin (d+1)) (hrj : r ≤ j.val+1) (hj : 0 < lowerSecond α a j)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x) (i : Fin l) (c : ℂ) :
    ExpansionAtPole ⟨l, α⟩ (α 0-a+1) (fun N S t =>
      c*(B l).mulVec (sourcePaddedHigherTraceJet (d+1) N S l (r+1-h) h
        (lowerSecond α a-Finsupp.single j 1) t) i) := by
  let u : Fin (d+1) := ⟨h-2, by have := j.isLt; omega⟩
  let β := lowerSecond α a
  let γ := β-Finsupp.single j 1+Finsupp.single u 1
  have hlegal : 2 ≤ h ∧ h ≤ d+1+1 := by have := j.isLt; omega
  have hpad : ∀ (N S : ℕ) (t : ℝ),
      sourcePaddedHigherTraceJet (d+1) N S l (r+1-h) h (β-Finsupp.single j 1) t =
        (N : ℂ) • sourcePaddedHookJet (d+1) N S l (r+1-h) γ t := by
    intro N S t
    funext v
    simp only [sourcePaddedHigherTraceJet, dite_eq_left hlegal, Pi.smul_apply, smul_eq_mul, γ, u]
  have hbudget : Earlier ⟨l-1+(r+1-h), γ⟩ ⟨l, α⟩ ∧
      TermBudget ⟨l-1+(r+1-h), γ⟩ ⟨l, α⟩ (α 0-a+1) 0 0 1 0 := by
    by_cases heq : u = j
    · have hv := congrArg Fin.val heq
      have hz : r+1-h = 0 := by dsimp [u] at hv; omega
      have hγ : γ = β := by
        dsimp only [γ]
        rw [heq, subtractMark_add_single β j hj]
      simpa only [hz, Nat.add_zero, hγ, β] using
        lower54_coefficient α a l 1 0 1 0 ha hl (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hlt : u < j := lt_of_le_of_ne (by change h-2 ≤ j.val; omega) heq
      exact lower54_reassign α a l (l-1+(r+1-h)) j u ha hl
        (by omega) hlt hj (by dsimp [u]; omega)
  have hs := sourceExpansion_padded γ ih hbudget.1 hbudget.2 (B l) i c
  refine hs.congr ?_
  intro N S _ _ t _
  change _ * (c * (B l).mulVec
    (sourcePaddedHigherTraceJet (d+1) N S l (r+1-h) h (β-Finsupp.single j 1) t) i / _) = _
  rw [hpad N S t, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, iteratedDeriv_zero, pow_one]
  ring

private theorem sourceExpansion_star54 (α : Times d) (a l r : ℕ)
    (ha : a ≤ α 0) (hl : 3 ≤ l) (hr : 0 < r) (j : Fin (d+1))
    (hrj : r ≤ j.val+1) (hj : 0 < lowerSecond α a j)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x) (i : Fin l) (c : ℂ) :
    ExpansionAtPole ⟨l, α⟩ (α 0-a+1) (fun N S t =>
      c*(B l).mulVec (sourceRStarJet (d+1) N S l r (lowerSecond α a-Finsupp.single j 1) t) i) := by
  let β := lowerSecond α a-Finsupp.single j 1
  let x : Index d := ⟨l, α⟩
  let p := α 0-a+1
  have hs (v : ℕ) (hv : v ≤ 1) (b : ℂ) :
      ExpansionAtPole x p (fun N S t => b*(N : ℂ)*(B l).mulVec (fun s =>
        iteratedDeriv v (fun u => sourcePaddedHookJet (d+1) N S l r β u s) t) i) := by
    obtain ⟨he, hb⟩ := lower54_delete α a l (r-1) v 1 j ha hl hj (by omega) (by omega)
    have hsize : l+(r-1)=l-1+r := by omega
    rw [hsize] at he hb
    simpa only [x, p, pow_one] using sourceExpansion_padded β ih he hb (B l) i b
  have hU₁ := hs 1 (by decide) (-(c*(-1 : ℂ)^r)/2)
  have hU₀ := hs 0 (by decide) (c*(-1 : ℂ)^r/2)
  have hlast := sourceExpansion_higherTrace α a l r (r+1) ha hl (by omega) le_rfl j hrj hj ih i c
  have hmid : ExpansionAtPole x p (fun N S t =>
      ∑ h ∈ Icc 2 r, (c*(-1 : ℂ)^(h+r+1))*(B l).mulVec
        (sourcePaddedHigherTraceJet (d+1) N S l (r+1-h) h β t) i) := by
    apply ExpansionAtPole.sum
    intro h hh
    have hh' := mem_Icc.mp hh
    exact sourceExpansion_higherTrace α a l r h ha hl hh'.1 (by omega) j hrj hj ih i (c*(-1 : ℂ)^(h+r+1))
  refine (((hU₁.add hU₀).add hlast).add hmid).congr ?_
  intro N S _ _ t _
  have h₀ : sourcePaddedFirstTraceJet (d+1) N S l r β t =
      (-(N : ℂ)/2) • (fun s => deriv (fun u => sourcePaddedHookJet (d+1) N S l r β u s) t) +
        ((N : ℂ)/2) • sourcePaddedHookJet (d+1) N S l r β t := rfl
  have hR : sourceRStarJet (d+1) N S l r β t =
      (-1 : ℂ)^r • sourcePaddedFirstTraceJet (d+1) N S l r β t +
        sourcePaddedHigherTraceJet (d+1) N S l 0 (r+1) β t +
        ∑ h ∈ Icc 2 r, (-1 : ℂ)^(h+r+1) •
          sourcePaddedHigherTraceJet (d+1) N S l (r+1-h) h β t := by
    funext s
    simp only [sourceRStarJet, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  change (t : ℂ)^(x.weight-1)*(c*(B l).mulVec (sourceRStarJet (d+1) N S l r β t) i/(t : ℂ)^p) = _
  rw [hR,h₀]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, iteratedDeriv_one, iteratedDeriv_zero,
    Nat.sub_self]
  have hm : c * (∑ h ∈ Icc 2 r, (-1 : ℂ)^(h+r+1) *
      (B l).mulVec (sourcePaddedHigherTraceJet (d+1) N S l (r+1-h) h β t) i) =
      ∑ h ∈ Icc 2 r, (c*(-1 : ℂ)^(h+r+1))*(B l).mulVec
        (sourcePaddedHigherTraceJet (d+1) N S l (r+1-h) h β t) i := by simp only [Finset.mul_sum, mul_assoc]
  rw [mul_add _ (_+_), hm]
  ring

/-- The terms of (54) from one time in an adjacent difference, or from the
final time. The case of zero multiplicity contributes zero. -/
theorem sourceExpansion_higher54_step (α : Times d) (a l r : ℕ) (ha : a ≤ α 0)
    (hl : 3 ≤ l) (hr : 0 < r) (j : Fin (d+1)) (hrj : r ≤ j.val+1)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x) (i : Fin l) (c : ℂ) :
    SourceExpansion ⟨l, α⟩ (fun N S t => (t : ℂ)^((Index.mk l α).weight-1)*
      ((c*((j.val+2 : ℕ) : ℂ)*(lowerSecond α a j : ℂ) *
        sourceHookNumeratorStep (d+1) N S l r (lowerSecond α a-Finsupp.single j 1) t i) /
        (t : ℂ)^(α 0-a+1))) := by
  by_cases hj : 0 < lowerSecond α a j
  · let b : ℂ := c*((j.val+2 : ℕ) : ℂ)*(lowerSecond α a j : ℂ)
    obtain ⟨he, hb⟩ := lower54_delete α a l r 0 0 j ha hl hj (by omega) (by omega)
    have hQ := sourceExpansion_hookMatrixTerm ih he hb (higherQ l r) i (b*(-1 : ℂ)^r)
    have hB := sourceExpansion_star54 α a l r ha hl hr j hrj hj ih i b
    refine (HasExpansion.add hQ hB).congr ?_
    intro N S _ _ t _
    simp only [sourceHookNumeratorStep, iteratedDeriv_zero, pow_zero, mul_one, b]
    ring
  · have hzero : lowerSecond α a j = 0 := by omega
    exact (HasExpansion.zero : SourceExpansion ⟨l, α⟩ (fun _ _ _ => 0)).congr
      fun N S _ _ t _ => by simp [hzero]

/-- The full numerator in (54) at one residual second-time multiplicity. -/
private theorem sourceExpansion_hookNumerator54 (α : Times d) (a l : ℕ) (ha : a ≤ α 0)
    (hl : 3 ≤ l) (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x) (i : Fin l) (c : ℂ) :
    ExpansionAtPole ⟨l, α⟩ (α 0-a+1) (fun N S t =>
      c * sourceHookNumerator d N S l (lowerSecond α a) t i) := by
  let β := lowerSecond α a
  let x : Index d := ⟨l, α⟩
  let p := α 0-a+1
  let term (r : ℕ) (j : Fin (d+1)) (N S : ℕ) (t : ℝ) :=
    ((j.val+2 : ℕ) : ℂ) * (β j : ℂ) *
      sourceHookNumeratorStep (d+1) N S l r (β-Finsupp.single j 1) t i
  have hterm (r : ℕ) (j : Fin (d+1)) (hr : 0 < r) (hrj : r ≤ j.val+1) (b : ℂ) :
      ExpansionAtPole x p (fun N S t => b * term r j N S t) := by
    refine (sourceExpansion_higher54_step α a l r ha hl hr j hrj ih i b).congr ?_
    intro N S _ _ t _
    simp only [term, β, x, p, mul_assoc]
  have hadj : ExpansionAtPole x p (fun N S t => ∑ j : Fin d,
      (c * term (j.val+1) j.castSucc N S t + (-c) * term (j.val+1) j.succ N S t)) := by
    apply ExpansionAtPole.sum
    intro j _
    exact (hterm (j.val+1) j.castSucc (by omega) (by simp) c).add
      (hterm (j.val+1) j.succ (by omega) (by simp) (-c))
  have hlast := hterm (d+1) (Fin.last d) (by omega) (by simp) c
  have hlower := sourceExpansion_lower54_matrices α a l ha hl ih i c
  refine (ExpansionAtPole.add hlower (hadj.add hlast)).congr ?_
  intro N S _ _ t _
  change (t : ℂ)^(x.weight-1) * (c * sourceHookNumerator d N S l β t i / (t : ℂ)^p) = _
  have hsum : c * (∑ j : Fin d, (term (j.val+1) j.castSucc N S t -
      term (j.val+1) j.succ N S t)) = ∑ j : Fin d,
      (c * term (j.val+1) j.castSucc N S t + (-c) * term (j.val+1) j.succ N S t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have heq : sourceHookNumerator d N S l β t i =
      ((2*(t : ℂ)) * (Q1 l).mulVec (fun j => normalizedSourceHookJet (d+1) N S β (l-1) j t) i +
        (N : ℂ) * (Q0 l (S : ℂ)).mulVec (fun j => normalizedSourceHookJet (d+1) N S β (l-1) j t) i +
        (N : ℂ) * (Q2 l (N : ℂ) (S : ℂ)).mulVec
          (fun j => normalizedSourceHookJet (d+1) N S β (l-2) j t) i) +
        ((∑ j : Fin d, (term (j.val+1) j.castSucc N S t - term (j.val+1) j.succ N S t)) +
          term (d+1) (Fin.last d) N S t) := rfl
  rw [heq, mul_add c, mul_add c (∑ j : Fin d,
    (term (j.val+1) j.castSucc N S t - term (j.val+1) j.succ N S t)), hsum]

/-- The hook induction step for every size at which (54) applies. -/
theorem sourceExpanded_large_of_earlier (α : Times d) (l : ℕ) (hl : 3 ≤ l)
    (ih : ∀ x, Earlier x ⟨l, α⟩ → SourceExpanded x) : SourceExpanded ⟨l, α⟩ := by
  constructor
  · intro h
    change l = 0 at h
    omega
  intro i
  let x : Index d := ⟨l, α⟩
  let scalar (a : ℕ) : ℂ :=
    (-1 : ℂ)^(α 0-a) * ((α 0).choose (α 0-a) : ℂ) * ((α 0-a).factorial : ℂ) / 2
  have hsum : SourceExpansion x (fun N S t => ∑ a ∈ range (α 0+1),
      (t : ℂ)^(x.weight-1) *
        ((scalar a * sourceHookNumerator d N S l (lowerSecond α a) t i) / (t : ℂ)^(α 0-a+1))) := by
    apply HasExpansion.sum
    intro a ha
    exact sourceExpansion_hookNumerator54 α a l (by have := mem_range.mp ha; omega) hl ih i (scalar a)
  have hdirect := sourceExpansion_lower54_direct α l hl ih i 1
  refine (hdirect.add hsum).congr ?_
  intro N S hN _ t ht
  change (t : ℂ)^(x.weight-1) * normalizedSourceHookJet (d+1) N S α l i t = _
  rw [normalizedSourceHookJet_eq_recurrence d N S l hN hl α t ht i, mul_add, Finset.mul_sum]
  congr 1
  · simp only [one_mul]
    have hv : -sourcePaddedFirstTraceJet (d+1) N S l 0 α t = fun j =>
        if hj : j.val+1 < l then
          let H := normalizedSourceHookJet (d+1) N S α (l-1) ⟨j.val, by omega⟩
          (N : ℂ)/2 * deriv H t - (N : ℂ)/2 * H t
        else 0 := by
      have hd := paddedHookJet_iterated l 0 N S 1 α t
      simp only [iteratedDeriv_one, Nat.add_zero] at hd
      funext j
      simp only [sourcePaddedFirstTraceJet, Pi.neg_apply]
      rw [show deriv (fun u => sourcePaddedHookJet (d+1) N S l 0 α u j) t = _ from congrFun hd j]
      by_cases hj : j.val+1 < l
      · simp only [sourcePaddedHookJet, dite_eq_left hj, Nat.add_zero]
        ring
      · simp [sourcePaddedHookJet, hj]
    rw [← hv, Matrix.mulVec_neg, Pi.neg_apply]
  · apply Finset.sum_congr rfl
    intro a _
    simp only [scalar, lowerSecond, div_mul_eq_mul_div, div_div]

end ExchangeableArrays.HankelHookInduction
