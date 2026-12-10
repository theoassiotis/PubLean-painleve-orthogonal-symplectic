import DistinguishedPainleve.Section2LaguerreCoefficients
import DistinguishedPainleve.Section2LaguerreDiagonal
import DistinguishedPainleve.Section2LaguerreInput

/-! The differential identity (239) for the actual determinant.
This identifies the sigma function with the subleading coefficient plus
a constant, then uses its deformation derivative (243). -/

open Filter Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

private theorem sum_laguerre_diagonal_constants (N : ℕ) (α tilt : ℝ) :
    (∑ i : Fin N, (2 * (i.val : ℝ) + 1 + α + tilt)) =
      (N : ℝ) * ((N : ℝ) + α + tilt) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private theorem deformedLaguerreSigma_eq_subleadingCoeff (n : ℕ) {α tilt t : ℝ}
    (hα : 0 < α) (ht : 0 < t) :
    let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
    deformedLaguerreSigma (n + 1) α tilt t =
      ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α + tilt) +
        (deformedLaguerrePolynomial (tilt := tilt) hα' ht (n + 1)).coeff n := by
  let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
  let P := deformedLaguerrePolynomial (tilt := tilt) hα' ht
  let R := deformedLaguerreR (tilt := tilt) hα' ht
  let A := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα' ht
  have hA (k : ℕ) : A k = 2 * (k : ℝ) + 1 + α + tilt - t * R k :=
    deformedLaguerreRecurrenceAlpha_eq hα ht k
  have hSum : (∑ i : Fin (n + 1), A i.val) =
      ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α + tilt) -
        t * (∑ i : Fin (n + 1), R i.val) := by
    simp_rw [hA, Finset.sum_sub_distrib, sum_laguerre_diagonal_constants, ← Finset.mul_sum]
  have hCoeff : (P (n + 1)).coeff n = -(∑ i : Fin (n + 1), A i.val) :=
    deformedLaguerreSubleadingCoeff_eq_neg_sum_alpha n hα' ht
  change deformedLaguerreSigma (n + 1) α tilt t =
    ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α + tilt) + (P (n + 1)).coeff n
  rw [deformedLaguerreSigma_eq_sum_R (n + 1) hα' ht, hCoeff, hSum]
  change t * (∑ i : Fin (n + 1), R i.val) = _
  ring

/-- The actual sigma derivative (239), including all hypotheses used
by the spatial integration by parts in (230). -/
theorem actualDeformedLaguerreSigmaDerivative : ActualDeformedLaguerreSigmaDerivative := by
  intro n α tilt t hα ht
  let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
  let D (u : ℝ) := (deformedLaguerrePolynomialAt hα' tilt (n + 1) u).coeff n
  let K : ℝ := ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α + tilt)
  have hD : HasDerivAt D (-deformedLaguerreLittleR (tilt := tilt) hα' ht n) t :=
    hasDerivAt_deformedLaguerreSubleadingCoeff n hα' ht
  have hnear : deformedLaguerreSigma (n + 1) α tilt =ᶠ[𝓝 t] fun u => K + D u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := hu
    simpa only [D, K, deformedLaguerrePolynomialAt, dite_true, hu'] using
      deformedLaguerreSigma_eq_subleadingCoeff (tilt := tilt) n hα hu'
  exact (hD.const_add K).congr_of_eventuallyEq hnear

/-- Proposition 2.3 from the ladder sum rule for the actual orthogonal family. -/
theorem proposition2_3_of_actual_sumRule (hSumRule : ActualDeformedLaguerreLadderSumRule) :
    Proposition2_3 :=
  proposition2_3_of_positiveAlpha
    (proposition2_3_positiveAlpha_of_actual_ladder hSumRule actualDeformedLaguerreSigmaDerivative)

/-- The remaining input for the full statement of Theorem 1.2 is
the ladder sum rule for the actual deformed Laguerre orthogonal family. -/
theorem theorem1_2_of_actual_sumRule (hSumRule : ActualDeformedLaguerreLadderSumRule) : Theorem1_2 :=
  theorem1_2_of_proposition2_3 (proposition2_3_of_actual_sumRule hSumRule)

end DistinguishedPainleve
