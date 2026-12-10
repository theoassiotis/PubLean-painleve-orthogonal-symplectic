import ExchangeableArrays.HankelHookInductionLocal

/-! The size-one and size-two steps of the hook induction, from (55). -/

noncomputable section

namespace ExchangeableArrays.HankelHookInduction

open HankelPolynomialInduction

private theorem initial55_empty_term {d : ℕ} {target : Index d} {β : Times d} {v n : ℕ}
    (hW : 0 < target.weight) (h : TermBudget ⟨0, β⟩ target 0 v 0 n 0)
    (hβ : SourceExpanded (⟨0, β⟩ : Index d)) (c : ℂ) :
    SourceExpansion target (fun N S t => (t : ℂ) ^ (target.weight - 1) *
      (c * (N : ℂ) ^ n * iteratedDeriv v (sourceEmptyJet (d + 1) N S β) t)) := by
  by_cases hzero : β = 0
  · subst β
    have he := h.expansion_empty (A := fun _ _ => True) (G := sourceFirstTimeJet (d + 1))
      (Nat.zero_le _) hW c
    simpa only [sourceFirstTimeJet, pow_zero, mul_one, div_one] using he
  · have hw : 0 < (⟨0, β⟩ : Index d).weight := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hzero ((Index.weight_eq_zero _).mp hz).2
    have he := h.expansion (A := fun _ _ => True) (G := sourceFirstTimeJet (d + 1))
      (F := fun N S => sourceEmptyJet (d + 1) N S β) hw c
      (fun {_ _} _ _ _ => trivial)
      (fun N S _ _ t _ j _ => hasDerivAt_sourceFirstTimeJet (d + 1) N S j t)
      (hβ.1 rfl)
    simpa only [pow_zero, mul_one, div_one] using he

private theorem initial55_derivative_term {d : ℕ} (α : Times d) (l v : ℕ)
    (hl : 0 < l) (hl₂ : l ≤ 2) (hv : v ≤ l)
    (ih : ∀ child, Earlier child ⟨l, α⟩ → SourceExpanded child) (c : ℂ) :
    SourceExpansion (⟨l, α⟩ : Index d) (fun N S t =>
      (t : ℂ) ^ ((⟨l, α⟩ : Index d).weight - 1) *
        (c * (N : ℂ) ^ (l - 1) * iteratedDeriv v (sourceEmptyJet (d + 1) N S α) t)) := by
  obtain ⟨he, hb⟩ := initial55_derivative α l v hl hl₂ hv
  have hw : 0 < (⟨l, α⟩ : Index d).weight := by
    simp only [Index.weight, Index.rank]
    omega
  exact initial55_empty_term hw hb (ih _ he) c

/-- The normalized size-one condition gives a hook expansion from the earlier
empty coefficient at the same exponents. -/
theorem sourceExpanded_one_of_earlier {d : ℕ} (α : Times d)
    (ih : ∀ child, Earlier child ⟨1, α⟩ → SourceExpanded child) :
    SourceExpanded (⟨1, α⟩ : Index d) := by
  constructor
  · intro h
    cases h
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    have hd := initial55_derivative_term α 1 1 (by decide) (by decide) (by decide) ih (-(1 / 2))
    have h0 := initial55_derivative_term α 1 0 (by decide) (by decide) (by decide) ih (1 / 2)
    refine (hd.add h0).congr ?_
    intro N S hN _ t _
    simp only [Nat.reduceSub, pow_zero, mul_one, iteratedDeriv_one, iteratedDeriv_zero]
    rw [normalizedSourceHookJet_size_one_initialCondition (d + 1) N S hN α t]
    ring

/-- Both normalized size-two conditions in (55) use earlier empty coefficients.
The second-time derivative has opposite signs in the two hook coordinates. -/
theorem sourceExpanded_two_of_earlier {d : ℕ} (α : Times d)
    (ih : ∀ child, Earlier child ⟨2, α⟩ → SourceExpanded child) :
    SourceExpanded (⟨2, α⟩ : Index d) := by
  constructor
  · intro h
    cases h
  · intro i
    have h2 := initial55_derivative_term α 2 2 (by decide) (by decide) (by decide) ih (1 / 8)
    have h1 := initial55_derivative_term α 2 1 (by decide) (by decide) (by decide) ih (-(1 / 4))
    have h0 := initial55_derivative_term α 2 0 (by decide) (by decide) (by decide) ih (1 / 8)
    obtain ⟨he, hb⟩ := initial55_next α
    have hw : 0 < (⟨2, α⟩ : Index d).weight := by
      simp only [Index.weight, Index.rank]
      omega
    let c : ℂ := if i = 0 then 1 / 2 else -(1 / 2)
    have hn := initial55_empty_term hw hb (ih _ he) c
    refine (((h2.add h1).add h0).add hn).congr ?_
    intro N S hN _ t _
    simp only [Nat.reduceSub, pow_one, pow_zero, mul_one, iteratedDeriv_one, iteratedDeriv_zero]
    have hinit := normalizedSourceHookJet_size_two_initialConditions d N S hN α t
    by_cases hi : i = (0 : Fin 2)
    · simp only [c, ite_eq_left hi]
      rw [hi, hinit.1]
      ring
    · have hv : i.val ≠ 0 := fun hz => hi (Fin.ext hz)
      have hi' : i = (1 : Fin 2) := Fin.ext (by
        change i.val = 1
        have hlt : i.val < 2 := i.isLt
        omega)
      simp only [c, ite_eq_right hi]
      rw [hi', hinit.2]
      ring

end ExchangeableArrays.HankelHookInduction
