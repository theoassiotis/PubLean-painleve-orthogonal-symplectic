import ExchangeableArrays.BoundaryPowerContinuity
import ExchangeableArrays.NewtonLimits
import ISDE.Intertwiners.SignedOrbitalEmbedding

/-! Positive power sums of the finite-size O–V embedding. -/

open Finset
open OrbitalBeta.Draft OrbitalBeta.Foundations

namespace ExchangeableArrays

noncomputable section

theorem boundaryPowerSum_embedOrbitalRow (n : ℕ) (b : OrbitalBeta.Draft.Row (n + 1))
    (p : ℕ) (hp : 0 < p) :
    boundaryPowerSum (ISDE.embedOrbitalRow n b) p = normalizedRowPowerSum b.val p := by
  by_cases h1 : p = 1
  · subst p
    simp only [boundaryPowerSum_one, ISDE.embedOrbitalRow_gamma1, normalizedRowPowerSum,
      rowPowerSum, pow_one, Finset.sum_div]
  by_cases h2 : p = 2
  · subst p
    simp only [boundaryPowerSum_two, ISDE.embedOrbitalRow_delta, normalizedRowPowerSum, rowPowerSum]
  let a : OrbitalBeta.Draft.Array :=
    fun m => if h : n = m then h ▸ b else ⟨0, fun _ _ _ => le_rfl⟩
  have ha : a n = b := by simp [a]
  have he : ISDE.embedOrbitalRow n b = rowBoundary a n := by
    rw [ISDE.rowBoundary_eq_embedOrbitalRow, ha]
  have hr : normalizedPowerSum a n p = normalizedRowPowerSum b.val p := by
    simp only [normalizedPowerSum, normalizedRowPowerSum, rowPowerSum, ha]
  have hp' : (fun k => (rowBoundary a n).alphaPlus k) = alphaPlusAt a n := by
    exact congrArg Prod.fst (rowBoundary_coordinates a n)
  have hm' : (fun k => (rowBoundary a n).alphaMinus k) = alphaMinusAt a n := by
    exact congrArg (fun x => x.2.1) (rowBoundary_coordinates a n)
  rw [he, ← hr, boundaryPowerSum, ite_eq_right h1, ite_eq_right h2,
    normalizedPowerSum_eq_alphaAt a n hp]
  simp only [hp', hm']
  congr 1
  · apply tsum_eq_sum
    intro k hk
    simp only [alphaPlusAt, dite_eq_right (fun h : k < n + 1 => hk (mem_range.mpr h)), zero_pow hp.ne']
  · apply tsum_eq_sum
    intro k hk
    simp only [alphaMinusAt, dite_eq_right (fun h : k < n + 1 => hk (mem_range.mpr h)), neg_zero, zero_pow hp.ne']

end

end ExchangeableArrays
