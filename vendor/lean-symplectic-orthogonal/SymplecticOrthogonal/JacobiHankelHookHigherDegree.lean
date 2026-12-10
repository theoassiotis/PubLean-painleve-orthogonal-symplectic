import SymplecticOrthogonal.JacobiHankelHookDegreeCore
import SymplecticOrthogonal.JacobiHankelScaledHookNumerator

/-! The higher matrix and padded trace terms in the Jacobi hook induction. -/

open Finset Matrix ExchangeableArrays.HankelHookInduction
open SymplecticOrthogonal.JacobiHankelAppendix

namespace SymplecticOrthogonal.JacobiHankelDegree

noncomputable section

private theorem paddedTerm {k : ℕ} {J : JacobiMomentJets} {x : Index k}
    (hJ : Cleared.SuccessorJets J) (β : Times k) (l r : ℕ) {p d n : ℕ}
    (hl : 2 ≤ l) (he : Earlier ⟨l-1+r, β⟩ x)
    (hB : TermBudget ⟨l-1+r, β⟩ x p d 0 n 0) (c : ℝ) (i : Fin l)
    (ih : ∀ y, Earlier y x → HookExpanded J y) :
    Cleared x.weight x.coefficientDegree x.rank J (fun N a b t =>
      c * (N:ℝ)^(2*n) * ((BAlgebra ℝ l).mulVec (fun j => iteratedDeriv d
        (fun u => jacobiScaledPaddedHookJet N l r a b β u j) t)) i / t^p) := by
  let T (j : Fin l) : Moment := fun N a b t =>
    c * (BAlgebra ℝ l i j) * (N:ℝ)^(2*n) * iteratedDeriv d
      (fun u => jacobiScaledPaddedHookJet N l r a b β u j) t / t^p
  have hterms (j : Fin l) : Cleared x.weight x.coefficientDegree x.rank J (T j) := by
    by_cases hj : j.val+1 < l
    · let jj : Fin (l-1+r) := ⟨j.val+r, by omega⟩
      have hE := (ih _ he).2 jj
      have hw : 0 < (Index.mk (l-1+r) β).weight := by
        change 0 < l-1+r + markedRank β + β.degree
        omega
      refine (Cleared.termBudget hE hJ (c * BAlgebra ℝ l i j) hB
        (np:=2*n) (a:=0) (b:=0) le_rfl le_rfl (Or.inl hw) (Or.inl rfl)).congr ?_
      intro N a b t _ _ _ _
      have hf : (fun u => jacobiScaledPaddedHookJet N l r a b β u j) =
          jacobiScaledHookJet N a b β (l-1+r) jj := by
        funext u
        simp [jacobiScaledPaddedHookJet_eq, hj, jj]
      simp [T, hf]
    · refine Cleared.zero.congr ?_
      intro N a b t _ _ _ _
      have hf : (fun u => jacobiScaledPaddedHookJet N l r a b β u j) = fun _ => 0 := by
        funext u
        simp [jacobiScaledPaddedHookJet_eq, hj]
      unfold T
      rw [hf]
      cases d <;> simp
  refine (Cleared.sum (s := univ) (fun j _ => hterms j)).congr ?_
  intro N a b t _ _ _ _
  simp only [Matrix.mulVec, dotProduct, mul_sum, Finset.sum_div, T]
  apply sum_congr rfl
  intro j _
  ring

private theorem higherTranslatedPadded {k : ℕ} {J : JacobiMomentJets} (hJ : Cleared.SuccessorJets J)
    (α : Times k) (a l d h : ℕ) (j : Fin (k+1)) (ha : a ≤ α 0) (hl : 3 ≤ l)
    (hd : d ≤ j.val+1) (hh : 2 ≤ h) (hhd : h ≤ d+1) (hj : 0 < lowerSecond α a j)
    (ih : ∀ y, Earlier y ⟨l,α⟩ → HookExpanded J y) (i : Fin l) (c : ℝ) :
    Cleared (Index.mk l α).weight (Index.mk l α).coefficientDegree (Index.mk l α).rank J
      (fun N A B t => c * ((BAlgebra ℝ l).mulVec
        (jacobiScaledPaddedHookTrace N l (d+1-h) h A B ((lowerSecond α a - Finsupp.single j 1 : Times k)) t)) i /
          t^(α 0-a+1)) := by
  let β := lowerSecond α a
  let ρ : Fin (k+1) := ⟨h-2, by have := j.isLt; omega⟩
  let γ := β-Finsupp.single j 1 + Finsupp.single ρ 1
  have hρ : ρ.val + 2 = h := by dsimp [ρ]; omega
  have hex : Earlier ⟨l-1+(d+1-h), γ⟩ ⟨l, α⟩ ∧
      TermBudget ⟨l-1+(d+1-h), γ⟩ ⟨l, α⟩ (α 0-a+1) 0 0 1 0 := by
    by_cases he : ρ = j
    · have he' := congrArg Fin.val he
      have hoff : d+1-h=0 := by dsimp [ρ] at he'; omega
      have hγ : γ=β := by
        dsimp only [γ]
        rw [he, subtractMark_add_single (lowerSecond α a) j hj]
      simpa only [hoff, Nat.add_zero, hγ, β] using
        lower54_coefficient α a l 1 0 1 0 ha hl (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hlt : ρ < j := lt_of_le_of_ne (by change h-2 ≤ j.val; omega) he
      exact lower54_reassign α a l _ j ρ ha hl (by omega) hlt hj (by dsimp [ρ]; omega)
  refine (paddedTerm hJ γ l (d+1-h) (by omega) hex.1 hex.2 c i ih).congr ?_
  intro N A B t hN _ _ _
  have heq : (jacobiScaledPaddedHookTrace N l (d+1-h) h A B ((β-Finsupp.single j 1 : Times k)) t) =
      (N:ℝ)^2 • jacobiScaledPaddedHookJet N l (d+1-h) A B γ t := by
    funext u
    have hf : (fun j' => ((β-Finsupp.single j 1 : Times k) j') + if j' = ρ then 1 else 0) =
        (fun j' => γ j') := by
      ext q
      simp [γ, Finsupp.single_apply, eq_comm]
    have htr := jacobiScaledPaddedHookTrace_higher hN l (d+1-h) A B t
      (β-Finsupp.single j 1 : Times k) ρ u
    rw [hρ, hf] at htr
    exact htr
  rw [heq, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, iteratedDeriv_zero, Nat.mul_one, mul_assoc]

/-- A higher hook block consumes one higher mark. Its ordinary matrix
and all its differentiated padded terms lie at earlier indices. -/
theorem hookExpanded_higherBlock {k : ℕ} {J : JacobiMomentJets} (hJ : Cleared.SuccessorJets J)
    (α : Times k) (a l d : ℕ) (j : Fin (k+1)) (ha : a ≤ α 0) (hl : 3 ≤ l)
    (hd₀ : 0 < d) (hd : d ≤ j.val+1) (hj : 0 < lowerSecond α a j)
    (ih : ∀ y, Earlier y ⟨l,α⟩ → HookExpanded J y) (i : Fin l) (c : ℝ) :
    Cleared (Index.mk l α).weight (Index.mk l α).coefficientDegree (Index.mk l α).rank J
      (fun N A B t => c * jacobiScaledHigherHookJet N l d A B
        ((lowerSecond α a - Finsupp.single j 1 : Times k)) t i / t^(α 0-a+1)) := by
  let x : Index k := ⟨l,α⟩
  let γ := lowerSecond α a - Finsupp.single j 1
  let p := α 0-a+1
  have hG := lower54_delete α a l d 0 0 j ha hl hj (by omega) (by omega)
  have hw : 0 < (Index.mk (l+d) γ).weight := by
    change 0 < l+d + markedRank γ + γ.degree
    omega
  have hM : Cleared x.weight x.coefficientDegree x.rank J (fun N A B t =>
      (c*(-1:ℝ)^d) * (higherQAlgebra ℝ l d).mulVec (fun u => jacobiScaledHookJet N A B γ (l+d) u t) i /
        t^p) := by
    let T (u : Fin (l+d)) : Moment := fun N A B t =>
      (c*(-1:ℝ)^d * higherQAlgebra ℝ l d i u) * jacobiScaledHookJet N A B γ (l+d) u t / t^p
    have haT (u : Fin (l+d)) : Cleared x.weight x.coefficientDegree x.rank J (T u) := by
      have hE := (ih _ hG.1).2 u
      refine (Cleared.termBudget hE hJ (c*(-1:ℝ)^d*higherQAlgebra ℝ l d i u) hG.2
        (np:=0) (a:=0) (b:=0) le_rfl le_rfl (Or.inl hw) (Or.inl rfl)).congr ?_
      intro N A B t _ _ _ _
      simp [T, p, γ]
    refine (Cleared.sum (s := univ) (fun u _ => haT u)).congr ?_
    intro N A B t _ _ _ _
    simp only [Matrix.mulVec, dotProduct, mul_sum, Finset.sum_div, T]
    apply sum_congr rfl
    intro u _
    ring
  have hD := lower54_delete α a l (d-1) 1 1 j ha hl hj (by omega) (by omega)
  have heq : l+(d-1)=l-1+d := by omega
  rw [heq] at hD
  have hF := paddedTerm hJ γ l d (by omega) hD.1 hD.2 (-(c*(-1:ℝ)^d)) i ih
  have hlast := higherTranslatedPadded hJ α a l d (d+1) j ha hl hd (by omega) le_rfl hj ih i c
  have hmid : Cleared x.weight x.coefficientDegree x.rank J (fun N A B t =>
      ∑ h ∈ Icc 2 d, (c*(-1:ℝ)^(h+d+1)) * ((BAlgebra ℝ l).mulVec
        (jacobiScaledPaddedHookTrace N l (d+1-h) h A B γ t)) i / t^p) := by
    apply Cleared.sum
    intro h hh
    exact higherTranslatedPadded hJ α a l d h j ha hl hd (mem_Icc.mp hh).1
      (by have := (mem_Icc.mp hh).2; omega) hj ih i _
  refine (((hM.add hF).add hlast).add hmid).congr ?_
  intro N A B t hN hb _ ht
  have hfirst : jacobiScaledPaddedHookTrace N l d 1 A B γ t =
      (-(N:ℝ)^2) • (fun u => deriv (fun z => jacobiScaledPaddedHookJet N l d A B γ z u) t) := by
    funext u
    rw [jacobiScaledPaddedHookTrace_one hN l d A γ u hb ht, Pi.smul_apply, smul_eq_mul]
  rw [jacobiScaledHigherHookJet_eq _ _ _ hd₀, hfirst, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, iteratedDeriv_one, Nat.mul_one,
    Nat.sub_self, p, γ, mul_add, add_div, mul_sum, Finset.sum_div, add_assoc]
  congr 1
  · ring
  · ring

end
end SymplecticOrthogonal.JacobiHankelDegree
