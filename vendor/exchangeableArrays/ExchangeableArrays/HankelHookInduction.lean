import ExchangeableArrays.HankelHookInductionEmpty
import ExchangeableArrays.HankelHookInductionHigherTerms
import ExchangeableArrays.HankelHookInductionInitial

/-! Lemma 4.17 by the hook and mixed-time recurrences of the paper. -/

namespace ExchangeableArrays.HankelHookInduction

/-- The polynomial expansions in Lemma 4.17 for the integer Laguerre jets.
Use (61) for the empty partition, (55) for the first two hook sizes, and
the expanded recurrence (54) thereafter. `SourceExpanded` records the
separate time, shape, rank and leading-rank bounds. -/
theorem sourceExpanded (d : ℕ) (x : Index d) : SourceExpanded x := by
  refine (earlier_wellFounded d).induction x ?_
  intro ⟨l, α⟩ ih
  rcases l with _ | _ | _ | l
  · exact sourceExpanded_empty_of_earlier d α ih
  · exact sourceExpanded_one_of_earlier α ih
  · exact sourceExpanded_two_of_earlier α ih
  · exact sourceExpanded_large_of_earlier α (l+3) (by omega) ih

end ExchangeableArrays.HankelHookInduction
