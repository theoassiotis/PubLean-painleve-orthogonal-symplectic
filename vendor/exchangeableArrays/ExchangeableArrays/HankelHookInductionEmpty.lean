import ExchangeableArrays.HankelHookInductionLocal
import ExchangeableArrays.HankelMixedTimeCoefficients

/-! The empty-partition step of the native induction in Lemma 4.17. -/

noncomputable section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays.HankelHookInduction

open HankelPolynomialInduction

variable {d : ℕ}

private theorem markedEmpty_weight_pos (α : Times d) (q : Fin (d + 1)) :
    0 < (Index.mk 0 (α + Finsupp.single q 1)).weight := by
  apply Nat.pos_of_ne_zero
  intro h
  have hzero := (Index.weight_eq_zero _).mp h
  have hq := congrArg (fun p : Times d => p q) hzero.2
  simp at hq

private theorem expandEmptyChildMonomial {γ : Times d} {target : Index d}
    {pole v a n s : ℕ} (h : TermBudget ⟨0, γ⟩ target pole v a n s)
    (hW : 0 < target.weight) (hpole : pole ≤ target.weight - 1) (c : ℂ)
    (hF : SourceExpansion ⟨0, γ⟩ (fun N S t => (t : ℂ)^((Index.mk 0 γ).weight - 1) *
      sourceEmptyJet (d+1) N S γ t)) :
    SourceExpansion target (fun N S t => (t : ℂ)^(target.weight - 1) *
      ((c * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a *
        iteratedDeriv v (sourceEmptyJet (d+1) N S γ) t) / (t : ℂ)^pole)) := by
  refine h.expansion_with_base (G := fun N S => sourceEmptyJet (d+1) N S 0)
    hW c (fun _ _ _ => trivial) ?_ hF ?_ (fun _ => hpole)
  · intro N S _ _ t _ j _
    exact hasDerivAt_sourceFirstTimeJet (d+1) N S j t
  · intro hzero
    have hγ := ((Index.weight_eq_zero _).mp hzero).2
    change γ = 0 at hγ
    rw [hγ]

private theorem expandHookChildMonomial {γ : Times d} {target : Index d}
    {l pole a n s : ℕ} (hl : 0 < l) (i : Fin l)
    (h : TermBudget ⟨l, γ⟩ target pole 0 a n s) (c : ℂ)
    (hF : SourceExpansion ⟨l, γ⟩ (fun N S t => (t : ℂ)^((Index.mk l γ).weight - 1) *
      normalizedSourceHookJet (d+1) N S γ l i t)) :
    SourceExpansion target (fun N S t => (t : ℂ)^(target.weight - 1) *
      ((c * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a *
        normalizedSourceHookJet (d+1) N S γ l i t) / (t : ℂ)^pole)) := by
  have hw : 0 < (Index.mk l γ).weight := by
    simp only [Index.weight, Index.rank]
    omega
  simpa only [iteratedDeriv_zero] using h.expansion hw c (fun _ _ _ => trivial)
    (fun N S _ _ t _ j _ => hasDerivAt_sourceFirstTimeJet (d+1) N S j t) hF

private theorem expandZeroForcing (α : Times d) (e : ℕ) (he : e ≤ α 0) (c : ℂ)
    (ih : ∀ child, Earlier child ⟨0, α + Finsupp.single 0 1⟩ → SourceExpanded child) :
    SourceExpansion ⟨0, α + Finsupp.single 0 1⟩
      (fun N S t => (t : ℂ)^((Index.mk 0 (α + Finsupp.single 0 1)).weight - 1) *
        ((c * normalizedSourceForcingJet (d+1) N S (α - Finsupp.single 0 e) 0 t) /
          (t : ℂ)^(1+e))) := by
  have hb₁ := mixed61_zero α e 1 0 1 1 he (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hb₂ := mixed61_zero α e 1 1 0 0 he (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hb₃ := mixed61_zero α e 0 1 0 0 he (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hf := (ih _ hb₁.1).1 rfl
  have hw := markedEmpty_weight_pos α 0
  have hp := mixed61_zero_pole_le α e he
  have h₁ := expandEmptyChildMonomial hb₁.2 hw hp c hf
  have h₂ := expandEmptyChildMonomial hb₂.2 hw hp (-c) hf
  have h₃ := expandEmptyChildMonomial hb₃.2 hw hp c hf
  refine ((h₁.add h₂).add h₃).congr ?_
  intro N S hN _ t _
  rw [normalizedSourceForcingJet_zero (d+1) N S hN]
  simp only [iteratedDeriv_zero, iteratedDeriv_one]
  ring

private theorem expandPositiveForcing (α β : Times d) (q : Fin (d+1)) (e L : ℕ)
    (hβ : β ≤ α) (he : e ≤ (α-β) 0) (hL : L ≤ q.val + markedRank β)
    (hpos : 0 < L) (hne : q ≠ 0 ∨ 0 < β.degree) (c : ℂ)
    (ih : ∀ child, Earlier child ⟨0, α + Finsupp.single q 1⟩ → SourceExpanded child) :
    SourceExpansion ⟨0, α + Finsupp.single q 1⟩
      (fun N S t => (t : ℂ)^((Index.mk 0 (α + Finsupp.single q 1)).weight - 1) *
        ((c * normalizedSourceForcingJet (d+1) N S (α - β - Finsupp.single 0 e) L t) /
          (t : ℂ)^(β.degree+1+e))) := by
  let target : Index d := ⟨0, α + Finsupp.single q 1⟩
  let γ := α - β - Finsupp.single 0 e
  let pole := β.degree+1+e
  have expand (l : ℕ) (i : Fin l) (a n s : ℕ) (hl₁ : 0 < l) (hl₂ : l ≤ L+1)
      (ha : a ≤ 1) (hn : l+n ≤ L+2) (hs : l+s ≤ L+2) (han : 0 < a → l+n ≤ L+1)
      (v : ℂ) :
      SourceExpansion target (fun N S t => (t : ℂ)^(target.weight-1) *
        ((v * (N : ℂ)^n * (S : ℂ)^s * (t : ℂ)^a *
          normalizedSourceHookJet (d+1) N S γ l i t) / (t : ℂ)^pole)) := by
    obtain ⟨hearlier, hb⟩ := mixed61_hook α β q e L l a n s hβ he hL hl₁ hl₂ hne ha hn hs han
    exact expandHookChildMonomial hl₁ i hb v ((ih _ hearlier).2 i)
  have large : SourceExpansion target (fun N S t =>
      ∑ i : Fin (L+1), (t : ℂ)^(target.weight-1) *
        ((c * (((2 - 2*(S : ℂ) + (L : ℂ) - 2*((i.val+1 : ℕ) : ℂ)) *
            (N : ℂ) + 2*(t : ℂ)) * (-1 : ℂ)^i.val *
          normalizedSourceHookJet (d+1) N S γ (L+1) i t)) / (t : ℂ)^pole)) := by
    refine HasExpansion.sum fun i _ => ?_
    have h₁ := expand (L+1) i 0 1 0 (by omega) (by omega) (by decide) (by omega)
      (by omega) (by omega) (c * (-1 : ℂ)^i.val * (2 + (L : ℂ) - 2*((i.val+1 : ℕ) : ℂ)))
    have h₂ := expand (L+1) i 0 1 1 (by omega) (by omega) (by decide) (by omega)
      (by omega) (by omega) (-2 * c * (-1 : ℂ)^i.val)
    have h₃ := expand (L+1) i 1 0 0 (by omega) (by omega) (by decide) (by omega)
      (by omega) (by omega) (2 * c * (-1 : ℂ)^i.val)
    refine ((h₁.add h₂).add h₃).congr ?_
    intro N S _ _ t _
    ring
  have small : SourceExpansion target (fun N S t =>
      ∑ i : Fin L, (t : ℂ)^(target.weight-1) *
        ((c * (((-(N : ℂ) + (S : ℂ) + 2*((i.val+1 : ℕ) : ℂ) - (L : ℂ) - 1) *
            (N : ℂ)) * (-1 : ℂ)^i.val *
          normalizedSourceHookJet (d+1) N S γ L i t)) / (t : ℂ)^pole)) := by
    refine HasExpansion.sum fun i _ => ?_
    have h₁ := expand L i 0 2 0 hpos (by omega) (by decide) (by omega)
      (by omega) (by omega) (-(c * (-1 : ℂ)^i.val))
    have h₂ := expand L i 0 1 1 hpos (by omega) (by decide) (by omega)
      (by omega) (by omega) (c * (-1 : ℂ)^i.val)
    have h₃ := expand L i 0 1 0 hpos (by omega) (by decide) (by omega)
      (by omega) (by omega) (c * (-1 : ℂ)^i.val * (2*((i.val+1 : ℕ) : ℂ) - (L : ℂ) - 1))
    refine ((h₁.add h₂).add h₃).congr ?_
    intro N S _ _ t _
    ring
  refine (large.add small).congr ?_
  intro N S _ _ t _
  change (t : ℂ)^(target.weight-1) *
    ((c * normalizedSourceForcingJet (d+1) N S γ L t) / (t : ℂ)^pole) = _
  rw [normalizedSourceForcingJet_succ_eq_hook_sums (d+1) N S γ L hpos]
  simp only [mul_add, add_div, Finset.mul_sum, Finset.sum_div]

private theorem sourceExpansion_markedEmpty (α : Times d) (q : Fin (d+1))
    (ih : ∀ child, Earlier child ⟨0, α + Finsupp.single q 1⟩ → SourceExpanded child) :
    SourceExpansion ⟨0, α + Finsupp.single q 1⟩
      (fun N S t => (t : ℂ)^((Index.mk 0 (α + Finsupp.single q 1)).weight-1) *
        sourceEmptyJet (d+1) N S (α + Finsupp.single q 1) t) := by
  let target : Index d := ⟨0, α + Finsupp.single q 1⟩
  let B (j : ℕ) (a : HankelAdjacentLetter (d+2) → ℕ) : Times d :=
    hankelCountedExponent d (hankelAdjacentTimeCount (d+2) a) j
  let L (j : ℕ) (a : HankelAdjacentLetter (d+2) → ℕ) : ℕ :=
    q.val+j*(d+1)+∑ p : HankelAdjacentLetter (d+2), (p.1.val-2)*a p
  let c (i j : ℕ) (a : HankelAdjacentLetter (d+2) → ℕ) (e : ℕ) : ℂ :=
    (i.choose j : ℂ) * hankelAdjacentSignedFactor (d+2) (i-j) a *
      hankelCountedWeight d (hankelAdjacentTimeCount (d+2) a) j *
      ((2 : ℂ)⁻¹^(i+1)) * (∏ x, ((α x).descFactorial (B j a x) : ℂ)) *
      (((α-B j a) 0).descFactorial e : ℂ) * ((i+e).choose i : ℂ) * (-1 : ℂ)^e
  let F (i j : ℕ) (a : HankelAdjacentLetter (d+2) → ℕ) (e N S : ℕ) (t : ℝ) : ℂ :=
    (t : ℂ)^(target.weight-1) * ((c i j a e * normalizedSourceForcingJet
      (d+1) N S (α-B j a-Finsupp.single 0 e) (L j a) t) / (t : ℂ)^(i+1+e))
  let E (N S : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ range (α.degree+1), ∑ j ∈ range (i+1),
      ∑ a ∈ (univ : Finset (HankelAdjacentLetter (d+2))).piAntidiag (i-j),
        if B j a ≤ α then ∑ e ∈ range ((α-B j a) 0+1), F i j a e N S t else 0
  have hE : SourceExpansion target E := by
    unfold E
    refine HasExpansion.sum fun i _ => HasExpansion.sum fun j hj =>
      HasExpansion.sum fun a ha => ?_
    by_cases hβ : B j a ≤ α
    · simp only [ite_eq_left hβ]
      refine HasExpansion.sum fun e he => ?_
      have he' : e ≤ (α-B j a) 0 := Nat.le_of_lt_succ (mem_range.mp he)
      have hdeg : (B j a).degree = i := (mixed61_counted_shift d i j hj a ha).1
      have hg := mixed61_counted_forcing d i j hj a ha q
      change L j a ≤ q.val + markedRank (B j a) ∧
        (L j a = 0 ↔ q = 0 ∧ i = 0) ∧ (0 < L j a → q ≠ 0 ∨ 0 < (B j a).degree) at hg
      obtain ⟨hL, hz, hne⟩ := hg
      by_cases hzero : L j a = 0
      · obtain ⟨hq0, hi0⟩ := hz.mp hzero
        have hB0 : B j a = 0 := (Finsupp.degree_eq_zero_iff _).mp (hdeg.trans hi0)
        have he0 : e ≤ α 0 := by simpa only [hB0, tsub_zero] using he'
        have ih0 : ∀ child, Earlier child ⟨0, α + Finsupp.single 0 1⟩ →
            SourceExpanded child := by simpa only [hq0] using ih
        simpa only [F, target, hzero, hq0, hi0, hB0, tsub_zero, zero_add] using
          expandZeroForcing α e he0 (c i j a e) ih0
      · have hpos := Nat.pos_of_ne_zero hzero
        simpa only [F, target, hdeg] using
          expandPositiveForcing α (B j a) q e (L j a) hβ he' hL hpos (hne hpos) (c i j a e) ih
    · simp only [ite_eq_right hβ]
      exact HasExpansion.zero
  refine hE.congr ?_
  intro N S hN _ t ht
  let D := hankelTraceForcing (sourceLaguerreJetEntries (d+1) N S t)
    N emptyHankelPartition (C (S : ℂ)) (C (t : ℂ))
  have hD (γ : Times d) (r : ℕ) :
      hankelFactorialCoefficient γ (D r) = sourceForcingJet (d+1) N S γ r t := rfl
  have h := integerLaguerreFormalDet_eq_mixedTimeExpansion d N (N+S-1) hN
    emptyHankelPartition (t : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) q α
  dsimp only at h
  rw [sourceLaguerreShape_parameter N S hN] at h
  change sourceEmptyJet (d+1) N S (α + Finsupp.single q 1) t =
    (N : ℂ)⁻¹ * hankelMixedTraceExpansion d q.val (t : ℂ) α D at h
  change (t : ℂ)^(target.weight-1) * sourceEmptyJet (d+1) N S (α + Finsupp.single q 1) t =
    E N S t
  rw [h]
  simp only [E, hankelMixedTraceExpansion, hankelMixedTraceDepth, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  by_cases hβ : B j a ≤ α
  · have hB : hankelCountedExponent d (hankelAdjacentTimeCount (d+2) a) j ≤ α := hβ
    simp only [hankelMixedForcingJet, ite_eq_left hB, ite_eq_left hβ, Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    rw [hD]
    simp only [F, c, B, L, normalizedSourceForcingJet]
    ring
  · have hB : ¬hankelCountedExponent d (hankelAdjacentTimeCount (d+2) a) j ≤ α := hβ
    simp only [hankelMixedForcingJet, ite_eq_right hB, ite_eq_right hβ, mul_zero]

/-- The native expansion at an empty partition follows from expansions at earlier indices. -/
theorem sourceExpanded_empty_of_earlier (d : ℕ) (α : Times d)
    (ih : ∀ child, Earlier child ⟨0, α⟩ → SourceExpanded child) :
    SourceExpanded ⟨0, α⟩ := by
  constructor
  · intro _
    by_cases hα : α = 0
    · subst α
      simpa [SourceExpansion, Index.weight, Index.rank, Index.coefficientDegree] using
        HasExpansion.baseJet (fun _ _ => True) (sourceFirstTimeJet (d+1))
    · obtain ⟨q, hq⟩ : ∃ q : Fin (d+1), 0 < α q := by
        by_contra! h
        apply hα
        ext q
        exact Nat.le_zero.mp (h q)
      have he := subtractMark_add_single α q hq
      have ih' : ∀ child, Earlier child ⟨0, α-Finsupp.single q 1+Finsupp.single q 1⟩ →
          SourceExpanded child := by
        rw [he]
        exact ih
      simpa only [he] using sourceExpansion_markedEmpty (α-Finsupp.single q 1) q ih'
  · intro i
    exact Fin.elim0 i

end ExchangeableArrays.HankelHookInduction
