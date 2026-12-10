import ExchangeableArrays.HankelHookInductionJets
import ExchangeableArrays.HankelHookInductionBase

/-! Target declarations for the hook-wise induction in Lemma 4.17. -/

noncomputable section

namespace ExchangeableArrays.HankelHookInduction

open HankelPolynomialInduction

/-- A polynomial expansion with the grades of a paper hook index. -/
abbrev SourceExpansion {d : ℕ} (x : Index d) (f : ℕ → ℕ → ℝ → ℂ) : Prop :=
  HasFactoredExpansion (fun _ _ => True) (sourceFirstTimeJet (d+1))
    x.weight x.coefficientDegree x.rank f

/-- The expansion property at one unshifted or positive-size hook index. -/
def SourceExpanded {d : ℕ} (x : Index d) : Prop :=
  (x.size = 0 → SourceExpansion x (fun N S t =>
    (t : ℂ)^(x.weight-1) * sourceEmptyJet (d+1) N S x.times t)) ∧
  ∀ i : Fin x.size, SourceExpansion x (fun N S t =>
    (t : ℂ)^(x.weight-1) * normalizedSourceHookJet (d+1) N S x.times x.size i t)

end ExchangeableArrays.HankelHookInduction
