import DistinguishedPainleve.Section3BesselLaw
import OrbitalBeta.Foundations.CoherentDiagonalExchangeability
import ISDE.Finite.NativeInverseLaguerreBoundary
import Batteries.Tactic.OpenPrivate

/-! The common infinite trace-increment sequence in Proposition 3.4,
equation (95). Its marginal density (94) is a separate scalar computation. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations
open private fullRowFamily fullArrayExtension backward_fullRowFamily
  from ISDE.Intertwiners.PositiveBoundary

/-- One coherent inverse-Laguerre array supplies all trace increments. -/
def inverseLaguerreArrayLaw (ν : ℝ) (hν : -1 < ν) : ProbabilityMeasure OrbitalBeta.Draft.Array :=
  fullArrayExtension (ISDE.nativeInverseLaguerrePositiveFamily ⟨ν, hν⟩)

/-- The actual infinite sequence of consecutive row-trace differences. -/
def inverseLaguerreDiagonalLaw (ν : ℝ) (hν : -1 < ν) : ProbabilityMeasure (ℕ → ℝ) :=
  (inverseLaguerreArrayLaw ν hν).map OrbitalBeta.Draft.diagonal

theorem inverseLaguerreArrayLaw_coherent (ν : ℝ) (hν : -1 < ν) :
    Coherent (dixonAnderson (.finite ISDE.Approximation.thetaOne)) (inverseLaguerreArrayLaw ν hν) :=
  orbitalBetaExtension_coherent (.finite ISDE.Approximation.thetaOne) _
    (backward_fullRowFamily (ISDE.nativeInverseLaguerrePositiveFamily ⟨ν, hν⟩))

/-- Every finite row has the prescribed native inverse-Laguerre law. -/
theorem inverseLaguerreArrayLaw_row (ν : ℝ) (hν : -1 < ν) (n : ℕ) :
    (inverseLaguerreArrayLaw ν hν).toMeasure.map (fun a => a n) =
      (ISDE.nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ (n + 1)).toMeasure.map ISDE.orbitalRow := by
  simpa only [inverseLaguerreArrayLaw, fullArrayExtension, fullRowFamily,
    ISDE.nativeInverseLaguerrePositiveFamily, ProbabilityMeasure.toMeasure_map] using
      orbitalBetaExtension_row (.finite ISDE.Approximation.thetaOne)
        (fullRowFamily (ISDE.nativeInverseLaguerrePositiveFamily ⟨ν, hν⟩))
        (backward_fullRowFamily (ISDE.nativeInverseLaguerrePositiveFamily ⟨ν, hν⟩)) n

/-- Exchangeability in the explicit infinite-coordinate swap formulation. -/
theorem inverseLaguerreDiagonalLaw_map_swap (ν : ℝ) (hν : -1 < ν) (i j : ℕ) :
    (inverseLaguerreDiagonalLaw ν hν).toMeasure.map
      (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) = (inverseLaguerreDiagonalLaw ν hν).toMeasure := by
  simpa only [inverseLaguerreDiagonalLaw, ProbabilityMeasure.toMeasure_map, diagonalLaw] using
    OrbitalBeta.coherent_diagonalLaw_map_swap ISDE.Approximation.thetaOne (inverseLaguerreArrayLaw ν hν)
      (inverseLaguerreArrayLaw_coherent ν hν) i j

private theorem measurable_rowSum (N : ℕ) : Measurable (@OrbitalBeta.Draft.rowSum N) := by
  unfold OrbitalBeta.Draft.rowSum
  fun_prop

private theorem sum_diagonal_eq_rowSum (a : OrbitalBeta.Draft.Array) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), OrbitalBeta.Draft.diagonal a i) =
      OrbitalBeta.Draft.rowSum (a n) := by
  induction n with
  | zero => simp [OrbitalBeta.Draft.diagonal]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, OrbitalBeta.Draft.diagonal]
    ring

/-- The sum of the first `n+1` increments has the rank-`n+1` native trace
law. This is a measure identity, independent of moment integrability. -/
theorem inverseLaguerreDiagonalLaw_map_sum (ν : ℝ) (hν : -1 < ν) (n : ℕ) :
    (inverseLaguerreDiagonalLaw ν hν).toMeasure.map
      (fun e => ∑ i ∈ Finset.range (n + 1), e i) =
      (ISDE.nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ (n + 1)).toMeasure.map
        (fun x => ∑ i : Fin (n + 1), x.val i) := by
  have hsum : Measurable (fun e : ℕ → ℝ => ∑ i ∈ Finset.range (n + 1), e i) := by fun_prop
  rw [inverseLaguerreDiagonalLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hsum measurable_diagonalSequence]
  have heq : ((fun e : ℕ → ℝ => ∑ i ∈ Finset.range (n + 1), e i) ∘
      OrbitalBeta.Draft.diagonal) = fun a => OrbitalBeta.Draft.rowSum (a n) := by
    funext a
    exact sum_diagonal_eq_rowSum a n
  rw [heq]
  change (inverseLaguerreArrayLaw ν hν).toMeasure.map
    (@OrbitalBeta.Draft.rowSum (n + 1) ∘ (fun a : OrbitalBeta.Draft.Array => a n)) = _
  rw [← Measure.map_map (measurable_rowSum (n + 1)) (measurable_pi_apply n),
    inverseLaguerreArrayLaw_row, Measure.map_map (measurable_rowSum (n + 1))
      ISDE.continuous_orbitalRow.measurable]
  rfl

/-- Every increment has exactly the actual native rank-one coordinate
law, to which the scalar inverse-Gamma calculation can be applied. -/
theorem inverseLaguerreDiagonalLaw_map_eval (ν : ℝ) (hν : -1 < ν) (i : ℕ) :
    (inverseLaguerreDiagonalLaw ν hν).toMeasure.map (fun e => e i) =
      (ISDE.nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ 1).toMeasure.map (fun x => x.val 0) := by
  have hswap := congrArg (Measure.map (fun e : ℕ → ℝ => e 0))
    (inverseLaguerreDiagonalLaw_map_swap ν hν i 0)
  rw [Measure.map_map (measurable_pi_apply 0) (by fun_prop)] at hswap
  have hi : (inverseLaguerreDiagonalLaw ν hν).toMeasure.map (fun e => e i) =
      (inverseLaguerreDiagonalLaw ν hν).toMeasure.map (fun e => e 0) := by
    simpa only [Function.comp_def, Equiv.swap_apply_right] using hswap
  rw [hi]
  simpa using inverseLaguerreDiagonalLaw_map_sum ν hν 0

/-- The same common marginal on the companion's ambient rank-one row
carrier, for direct use of the scalar density and inverse-Gamma moments. -/
theorem inverseLaguerreDiagonalLaw_map_eval_eq_inverseLaguerre
    (ν : ℝ) (hν : -1 < ν) (i : ℕ) :
    (inverseLaguerreDiagonalLaw ν hν).toMeasure.map (fun e => e i) =
      (InverseWishart.inverseLaguerreEigenvalueLaw ν 1).map (fun x => x 0) := by
  rw [inverseLaguerreDiagonalLaw_map_eval]
  have h := congrArg (Measure.map (fun x : Fin 1 → ℝ => x 0))
    (ISDE.nativeInverseLaguerrePositiveRow_map_val_eq ν hν 1)
  rw [Measure.map_map (measurable_pi_apply 0) measurable_subtype_coe] at h
  exact h

/-- The native trace law is also the companion's actual finite inverse-
Laguerre trace law. -/
theorem inverseLaguerreDiagonalLaw_map_sum_eq_inverseLaguerre (ν : ℝ) (hν : -1 < ν) (n : ℕ) :
    (inverseLaguerreDiagonalLaw ν hν).toMeasure.map
      (fun e => ∑ i ∈ Finset.range (n + 1), e i) =
      (InverseWishart.inverseLaguerreEigenvalueLaw ν (n + 1)).map
        (fun x => ∑ i : Fin (n + 1), x i) := by
  rw [inverseLaguerreDiagonalLaw_map_sum]
  have h := congrArg (Measure.map (fun x : Fin (n + 1) → ℝ => ∑ i, x i))
    (ISDE.nativeInverseLaguerrePositiveRow_map_val_eq ν hν (n + 1))
  rw [Measure.map_map (by fun_prop) measurable_subtype_coe] at h
  exact h

/-- Equation (95): the same sequence's first `n+1` coordinates sum to
the law of `∑ 2/x_i` under the actual finite Laguerre eigenvalue law. -/
theorem inverseLaguerreDiagonalLaw_map_sum_eq_laguerre (ν : ℝ) (hν : -1 < ν) (n : ℕ) :
    (inverseLaguerreDiagonalLaw ν hν).toMeasure.map
      (fun e => ∑ i ∈ Finset.range (n + 1), e i) =
      (InverseWishart.laguerreEigenvalueLaw ν (n + 1)).map
        (fun x => ∑ i : Fin (n + 1), 2 / x i) := by
  rw [inverseLaguerreDiagonalLaw_map_sum_eq_inverseLaguerre,
    ← InverseWishart.laguerreEigenvalueLaw_map_reciprocalReverse ν (Nat.succ_pos n),
    Measure.map_map (by fun_prop) (InverseWishart.measurable_reciprocalReverse _ _)]
  congr 1
  funext x
  exact Equiv.sum_comp Fin.revPerm (fun i => 2 / x i)

end

end DistinguishedPainleve
