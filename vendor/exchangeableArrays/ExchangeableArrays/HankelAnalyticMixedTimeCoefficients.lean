module

public import ExchangeableArrays.HankelMixedTimeCoefficients
public import ExchangeableArrays.LaguerreAnalyticCoefficientBridge

/-! Proposition 4.15 for the derivatives of the summed Laguerre determinants. -/

@[expose] public section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays

noncomputable section

/-- The factorial coefficient of the formal determinant is the corresponding
mixed derivative of the summed determinant at zero higher times. -/
theorem hankelFactorialCoefficient_shiftedHankelDet_eq_derivative
    (l N d : ℕ) (hN : 0 < N) (lam : HankelPartition) (t : ℂ) (α : Fin l →₀ ℕ) :
    hankelFactorialCoefficient α
      (shiftedHankelDet (fun m => integerLaguerreJet l N d m t) N lam) =
    laguerreCoordinateDerivs (laguerreCoordinateMarks α)
      (integerLaguerreAnalyticHankel l N d lam t) 0 := by
  rw [hankelFactorialCoefficient_apply,
    laguerreCoordinateDerivs_integerLaguerreAnalyticHankel_multiIndex l N d hN lam t α]

/-- The factorial coefficient of the recurrence forcing is the analytic
forcing derivative of the same multidegree. -/
theorem hankelFactorialCoefficient_hankelTraceForcing_eq_derivative
    (l N d : ℕ) (hN : 0 < N) (lam : HankelPartition) (s t : ℂ) (r : ℕ)
    (α : Fin l →₀ ℕ) :
    hankelFactorialCoefficient α
      (hankelTraceForcing (fun m => integerLaguerreJet l N d m t) N lam (C s) (C t) r) =
    laguerreCoordinateDerivs (laguerreCoordinateMarks α)
      (integerLaguerreAnalyticForcing l N d lam s t r) 0 := by
  rw [hankelFactorialCoefficient_apply,
    laguerreCoordinateDerivs_integerLaguerreAnalyticForcing_at_zero l N d hN lam s t r]
  simp only [laguerreCoordinateMarks_count, laguerreCoordinateOrder_marks]

/-- Equation (61) for actual coordinate derivatives. The second-time order
on the left is α(0)+1 and every D on the right is a forcing derivative at zero. -/
theorem integerLaguerreAnalyticHankel_eq_secondTimeMixedExpansion
    (l N d : ℕ) (hl : 0 < l) (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) (α : Fin (l+1) →₀ ℕ) :
    let D (r : ℕ) (γ : Fin (l+1) →₀ ℕ) :=
      laguerreCoordinateDerivs (laguerreCoordinateMarks γ)
        (integerLaguerreAnalyticForcing (l+1) N d emptyHankelPartition ((d : ℂ)+1-N) t r) 0
    laguerreCoordinateDerivs (laguerreCoordinateMarks (α+Finsupp.single 0 1))
      (integerLaguerreAnalyticHankel (l+1) N d emptyHankelPartition t) 0 =
      (1/(2*(N : ℂ)))* (∑ u ∈ range (α 0+1),
        (-1 : ℂ)^(α 0-u)*((α 0).factorial : ℂ)/(u.factorial : ℂ) *
          D 0 (α-Finsupp.single 0 (α 0-u))/t^(α 0+1-u)) +
      (N : ℂ)⁻¹ * ∑ i ∈ Icc 1 α.degree, hankelNestedDepthSum l 0 i
        (fun β r =>
          let z := (α-β) 0
          if β ≤ α then
            (∏ x, ((α x).choose (β x) : ℂ)*((β x).factorial : ℂ))/(2 : ℂ)^(i+1) *
              ∑ u ∈ range (z+1),
                (z.choose u : ℂ) *
                  (((i+(z-u)).factorial : ℂ)*(-1 : ℂ)^(z-u) /
                    (t^(i+1+(z-u))*(i.factorial : ℂ))) *
                  D r (α-β-Finsupp.single 0 (z-u))
          else 0) := by
  simpa only [hankelMixedPrintedForcingJet,
    hankelFactorialCoefficient_shiftedHankelDet_eq_derivative (l+1) N d hN,
    hankelFactorialCoefficient_hankelTraceForcing_eq_derivative (l+1) N d hN] using
    integerLaguerreFormalDet_eq_secondTimeMixedExpansion l N d hl hN t ht α

/-- The middle-time formula in Proposition 4.15 for actual derivatives.
All higher times before q have derivative order zero, so the sum uses
only the count indices at q and later times. -/
theorem integerLaguerreAnalyticHankel_eq_middleTimeExpansion
    (l N d : ℕ) (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) (q : Fin (l+1)) (hq : 0 < q.val)
    (α : Fin (l+1) →₀ ℕ) (hα : ∀ x : Fin (l+1), x.val < q.val → α x = 0) :
    let D (r : ℕ) (γ : Fin (l+1) →₀ ℕ) :=
      laguerreCoordinateDerivs (laguerreCoordinateMarks γ)
        (integerLaguerreAnalyticForcing (l+1) N d emptyHankelPartition ((d : ℂ)+1-N) t r) 0
    laguerreCoordinateDerivs (laguerreCoordinateMarks (α+Finsupp.single q 1))
      (integerLaguerreAnalyticHankel (l+1) N d emptyHankelPartition t) 0 =
      D q.val α/(2*(N : ℂ)*t) +
      (N : ℂ)⁻¹ * ∑ i ∈ Icc 1 α.degree,
        hankelRestrictedDepthSum l q.val i q (fun β r =>
          if β ≤ α then
            (∏ x, ((α x).choose (β x) : ℂ)*((β x).factorial : ℂ)) * D r (α-β)
          else 0) /
          (2*t)^(i+1) := by
  simpa only [hankelLaterTimeForcing,
    hankelFactorialCoefficient_shiftedHankelDet_eq_derivative (l+1) N d hN,
    hankelFactorialCoefficient_hankelTraceForcing_eq_derivative (l+1) N d hN] using
    integerLaguerreFormalDet_eq_middleTimeExpansion l N d hN t ht q hq α hα

private theorem hankelFactorialCoefficient_single {l : ℕ} (j : Fin l) (n : ℕ)
    (F : MvPowerSeries (Fin l) ℂ) :
    hankelFactorialCoefficient (Finsupp.single j n) F =
      (n.factorial : ℂ)*coeff (Finsupp.single j n) F := by
  rw [hankelFactorialCoefficient_apply]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro x _ hx
    rw [Finsupp.single_eq_of_ne hx, Nat.factorial_zero, Nat.cast_one]
  · simp

/-- The final-time formula in Proposition 4.15 as an iterated derivative
along the last higher-time coordinate with all others held at zero. -/
theorem integerLaguerreAnalyticHankel_eq_finalTimeExpansion
    (l N d n : ℕ) (hl : 0 < l) (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) :
    let D (r : ℕ) (u : ℂ) :=
      integerLaguerreAnalyticForcing (l+1) N d emptyHankelPartition ((d : ℂ)+1-N) t r
        (Function.update 0 (Fin.last l) u)
    iteratedDeriv (n+1) (fun u =>
      integerLaguerreAnalyticHankel (l+1) N d emptyHankelPartition t
        (Function.update 0 (Fin.last l) u)) 0 =
      iteratedDeriv n (D l) 0/(2*(N : ℂ)*t) +
      (N : ℂ)⁻¹ * ∑ i ∈ Icc 1 n, ((l+2 : ℕ) : ℂ)^i *
        ((n.factorial : ℂ)/((n-i).factorial : ℂ)) /
        (2*t)^(i+1) * ∑ j ∈ range (i+1), (i.choose j : ℂ) * (-1 : ℂ)^(i-j) *
          iteratedDeriv (n-i) (D (l+(l+1)*i-(i-j))) 0 := by
  have hH := (iteratedDeriv_integerLaguerreAnalyticHankel_at_zero (l+1) N d hN
    emptyHankelPartition t (Fin.last l) (n+1)).symm
  have hD (r a : ℕ) := (iteratedDeriv_integerLaguerreAnalyticForcing_at_zero (l+1) N d hN
    emptyHankelPartition ((d : ℂ)+1-N) t r (Fin.last l) a).symm
  simpa only [hankelFactorialCoefficient_single, hH, hD] using
    integerLaguerreFormalDet_eq_finalTimeExpansion l N d n hl hN t ht

end

end ExchangeableArrays
