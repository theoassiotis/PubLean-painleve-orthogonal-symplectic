import ExchangeableArrays.HankelHookVectorRecurrence

/-! The padded hook vectors in Definition 4.10 and the derivative terms
in Proposition 4.11, evaluated on the summed Laguerre series. -/

noncomputable section

open Finset
open scoped BigOperators

namespace ExchangeableArrays.HankelAppendix

/-- The analytic vector `Ψ^[1][l-1+offset;1+offset]`, with one final zero. -/
def analyticPaddedHookVector (k N d l offset : ℕ)
    (t : ℂ) (z : Fin (k - 1) → ℂ) (i : Fin l) : ℂ :=
  if hi : i.val + 1 < l then
    integerLaguerreAnalyticHankel (k - 1) N d
      (hookHankelPartition (l - 1 + offset) (i.val + offset + 1) (by omega) (by omega)) t z
  else 0

/-- The componentwise derivative of the padded hook vector in the first time. -/
def analyticPaddedHookFirstPartial (k N d l offset : ℕ)
    (t : ℂ) (z : Fin (k - 1) → ℂ) : Fin l → ℂ :=
  fun i => deriv (fun u => analyticPaddedHookVector k N d l offset u z i) t

/-- The componentwise derivative in higher time `h`, indexed by the paper's
time number. It is zero outside the higher time coordinates. -/
def analyticPaddedHookHigherPartial (k N d l offset h : ℕ)
    (t : ℂ) (z : Fin (k - 1) → ℂ) : Fin l → ℂ :=
  if hh : 2 ≤ h ∧ h ≤ k then
    let j : Fin (k - 1) := ⟨h - 2, by omega⟩
    fun i => deriv (fun u =>
      analyticPaddedHookVector k N d l offset t (Function.update z j u) i) (z j)
  else 0

/-- The first-time trace identity (51) on the analytic padded vector. -/
theorem paddedHookTrace_one_eq_analyticPartial (k N d l offset : ℕ)
    (hN : 0 < N) (t : ℂ) (z : Fin (k - 1) → ℂ) :
    let ψ := fun m => integerLaguerreSeries (k - 1) N d m t z
    paddedHookTrace ψ N l offset 1 =
      (-(N : ℂ) / 2) • analyticPaddedHookFirstPartial k N d l offset t z +
        ((N : ℂ) / 2) • analyticPaddedHookVector k N d l offset t z := by
  dsimp only
  funext i
  by_cases hi : i.val + 1 < l
  · let lam := hookHankelPartition (l - 1 + offset) (i.val + offset + 1) (by omega) (by omega)
    simpa only [paddedHookTrace, dite_eq_left hi, hankelHookTrace, Fin.val_mk, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, analyticPaddedHookFirstPartial, analyticPaddedHookVector, lam] using
      integerLaguerreAnalyticHankelTrace_one_eq_deriv (k - 1) N d hN lam t z
  · simp [paddedHookTrace, analyticPaddedHookFirstPartial, analyticPaddedHookVector, hi]

/-- The higher-time trace identity on the analytic padded vector. -/
theorem paddedHookTrace_higher_eq_analyticPartial (k N d l offset h : ℕ)
    (hN : 0 < N) (hlo : 2 ≤ h) (hhi : h ≤ k) (t : ℂ) (z : Fin (k - 1) → ℂ) :
    let ψ := fun m => integerLaguerreSeries (k - 1) N d m t z
    paddedHookTrace ψ N l offset h =
      (N : ℂ) • analyticPaddedHookHigherPartial k N d l offset h t z := by
  dsimp only
  funext i
  have hh : 2 ≤ h ∧ h ≤ k := ⟨hlo, hhi⟩
  by_cases hi : i.val + 1 < l
  · let lam := hookHankelPartition (l - 1 + offset) (i.val + offset + 1) (by omega) (by omega)
    let j : Fin (k - 1) := ⟨h - 2, by omega⟩
    have he : j.val + 2 = h := Nat.sub_add_cancel hlo
    have htrace := integerLaguerreAnalyticHankelTrace_higher_eq_deriv (k - 1) N d hN lam t z j
    rw [he] at htrace
    simpa only [paddedHookTrace, dite_eq_left hi, hankelHookTrace, Fin.val_mk,
      Pi.smul_apply, smul_eq_mul, analyticPaddedHookHigherPartial, dite_eq_left hh,
      analyticPaddedHookVector, lam, j] using htrace
  · simp [paddedHookTrace, analyticPaddedHookHigherPartial, analyticPaddedHookVector, hi, hh]

/-- The source split of the starred vector into the first, terminal, and
intermediate time derivatives. The delay `r` is `m-2` in Proposition 4.11. -/
theorem RStar_eq_analyticPartials (k N d l r : ℕ) (hN : 0 < N)
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (t : ℂ) (z : Fin (k - 1) → ℂ) :
    let ψ := fun m => integerLaguerreSeries (k - 1) N d m t z
    RStar ψ N l r =
      (-1 : ℂ)^r •
        ((-(N : ℂ) / 2) • analyticPaddedHookFirstPartial k N d l r t z +
          ((N : ℂ) / 2) • analyticPaddedHookVector k N d l r t z) +
      (N : ℂ) • analyticPaddedHookHigherPartial k N d l 0 (r + 1) t z +
      (N : ℂ) • ∑ h ∈ Icc 2 r, (-1 : ℂ)^(h + r + 1) •
        analyticPaddedHookHigherPartial k N d l (r + 1 - h) h t z := by
  dsimp only
  rw [RStar_eq_three_terms _ _ _ _ hr,
    paddedHookTrace_one_eq_analyticPartial k N d l r hN t z,
    paddedHookTrace_higher_eq_analyticPartial k N d l 0 (r + 1) hN
      (by omega) (by omega) t z]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh
  rw [paddedHookTrace_higher_eq_analyticPartial k N d l (r + 1 - h) h hN hlo (by omega) t z,
    smul_comm]

end ExchangeableArrays.HankelAppendix
