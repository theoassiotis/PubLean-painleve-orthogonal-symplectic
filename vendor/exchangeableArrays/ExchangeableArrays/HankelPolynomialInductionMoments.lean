import ExchangeableArrays.HankelPolynomialFunctional
import ExchangeableArrays.HankelPolynomialShifts

/-! Shifted Laguerre functionals with arbitrary lists of power-sum insertions. -/

noncomputable section

namespace ExchangeableArrays

/-- The raw shifted Laguerre functional with its marked power sums. -/
def integerLaguerreMixedFunctional (N S : ℕ) (q : List ℕ) (t : ℝ) : ℂ :=
  hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N + S - 1) m (t : ℂ))
    (hankelMarkedPolynomial N q * hankelVandermonde N ^ 2)

/-- The mixed functional normalized by its unmarked zero-time value. -/
def integerLaguerreMixedMoment (N S : ℕ) (q : List ℕ) (t : ℝ) : ℂ :=
  integerLaguerreMixedFunctional N S q t / integerLaguerreMixedFunctional N S [] 0

/-- Ordinary time derivatives of the raw unmarked shifted Laguerre functional. -/
def integerLaguerreMixedJet (N S j : ℕ) (t : ℝ) : ℂ :=
  iteratedDeriv j (integerLaguerreMixedFunctional N S []) t

theorem integerLaguerreMixedFunctional_perm (N S : ℕ) {q r : List ℕ} (h : q.Perm r) :
    integerLaguerreMixedFunctional N S q = integerLaguerreMixedFunctional N S r := by
  funext t
  rw [integerLaguerreMixedFunctional, integerLaguerreMixedFunctional,
    hankelMarkedPolynomial_perm N h]

@[simp] theorem integerLaguerreMixedFunctional_nil (N S : ℕ) (t : ℝ) :
    integerLaguerreMixedFunctional N S [] t =
      hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N + S - 1) m (t : ℂ))
        (hankelVandermonde N ^ 2) := by
  simp [integerLaguerreMixedFunctional]

theorem integerLaguerreMixedJet_eq (N S j : ℕ) (hN : 0 < N) (t : ℝ) :
    integerLaguerreMixedJet N S j t =
      hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N + S - 1) m (t : ℂ))
        (hankelFirstTimeMultiplier N ^ j * hankelVandermonde N ^ 2) := by
  rw [integerLaguerreMixedJet, funext (integerLaguerreMixedFunctional_nil N S),
    iteratedDeriv_hankelPolynomialFunctional_integerLaguerre hN]

end ExchangeableArrays
