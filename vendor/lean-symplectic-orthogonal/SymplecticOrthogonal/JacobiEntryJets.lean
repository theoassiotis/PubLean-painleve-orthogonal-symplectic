module

public import SymplecticOrthogonal.JacobiHankelEntry

/-! The higher-time derivatives at zero of the polynomial entry
deformation in §4.2. The scalar recurrence is recorded with its time
denominator cleared, before applying determinant identities. -/

open Finset
open scoped BigOperators

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

/-- The literal derivative indexed by the higher-time multiplicities.
All time variables in this module use the unscaled entry integral. -/
def jacobiHankelEntryJet {k : ℕ} (N : ℕ) (a b t : ℝ) (j : ℕ)
    (n : Fin k → ℕ) : ℝ :=
  jacobiHankelEntry N a b (j + insertionWeight n) t

private theorem insertionWeight_lower {k : ℕ} (n : Fin k → ℕ)
    (i : Fin k) (hi : n i ≠ 0) :
    insertionWeight (Function.update n i (n i - 1)) + (i.val + 2) =
      insertionWeight n := by
  classical
  unfold insertionWeight
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
  have he :
      ∑ j ∈ (univ : Finset (Fin k)).erase i, (j.val + 2) * Function.update n i (n i - 1) j =
        ∑ j ∈ (univ : Finset (Fin k)).erase i, (j.val + 2) * n j := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he, Function.update_self, add_assoc, ← Nat.mul_succ,
    show (n i - 1).succ = n i by omega]

/-- Proposition 4.4 after taking the higher-time derivative at zero, with
the term containing the second time on the right. The factor
`(q * n_q)` is the derivative of the linear higher-time coefficient. -/
theorem jacobiHankelEntryJet_recurrence {k : ℕ} (N : ℕ) (a : ℝ) {b t : ℝ}
    (j : ℕ) (n : Fin k → ℕ) (hb : -1 < b) (ht : 0 < t) :
    let E := jacobiHankelEntryJet N a b t
    t * E (j + 2) n =
      (a + 2 * (N : ℝ) + b - 1 - j) * E j n +
      (t - a - 2 * (N : ℝ) + 2 + j) * E (j + 1) n +
      ∑ i, ((i.val + 2 : ℕ) : ℝ) * (n i : ℝ) *
        (E (j + i.val + 3) (Function.update n i (n i - 1)) -
          E (j + i.val + 2) (Function.update n i (n i - 1))) := by
  classical
  intro E
  let W := insertionWeight n
  have hsum :
      (∑ i, ((i.val + 2 : ℕ) : ℝ) * (n i : ℝ) *
        (E (j + i.val + 3) (Function.update n i (n i - 1)) -
          E (j + i.val + 2) (Function.update n i (n i - 1)))) =
        (W : ℝ) * (E (j + 1) n - E j n) := by
    have hW : (W : ℝ) = ∑ i, ((i.val + 2 : ℕ) : ℝ) * (n i : ℝ) := by
      simp [W, insertionWeight]
    rw [hW, sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases hi : n i = 0
    · simp [hi]
    · have hweight := insertionWeight_lower n i hi
      have hlow :
          j + i.val + 2 + insertionWeight (Function.update n i (n i - 1)) = j + W := by
        dsimp [W]
        omega
      have hhigh :
          j + i.val + 3 + insertionWeight (Function.update n i (n i - 1)) = j + 1 + W := by
        dsimp [W]
        omega
      simp only [E, jacobiHankelEntryJet, hlow, hhigh, W]
  rw [hsum]
  have h := jacobiHankelEntry_recurrence N a (j + W) hb ht
  rw [show j + W + 2 = j + 2 + W by omega, show j + W + 1 = j + 1 + W by omega] at h
  simp only [Nat.cast_add] at h
  change t * jacobiHankelEntry N a b (j + 2 + W) t =
    (a + 2 * (N : ℝ) + b - 1 - j) * jacobiHankelEntry N a b (j + W) t +
    (t - a - 2 * (N : ℝ) + 2 + j) * jacobiHankelEntry N a b (j + 1 + W) t +
      (W : ℝ) * (jacobiHankelEntry N a b (j + 1 + W) t - jacobiHankelEntry N a b (j + W) t)
  linear_combination h

end

end SymplecticOrthogonal
