import DistinguishedPainleve.Section2LaguerreContinuation
import DistinguishedPainleve.Section2LaguerreNormEvolution
import DistinguishedPainleve.Section2Theorem

/-! The actual remaining ladder inputs to Proposition 2.3. The Hankel
determinant, monic polynomials, norms, and large residues in this file
are the concrete ones for (48). -/

open Filter Set
open scoped BigOperators ContDiff Topology

namespace DistinguishedPainleve

noncomputable section

/-- The residue (r_{n+1}) in Chen–McKay (225). -/
def deformedLaguerreLittleR {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) (n : ℕ) : ℝ :=
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
  tilt * deformedLaguerrePairing α (tilt - 1) t (P (n + 1)) (P n) /
    deformedLaguerreNorm (tilt := tilt) hα ht n

/-- The rational ladder sum rule (S₂′) for the actual deformed polynomials. -/
def ActualDeformedLaguerreLadderSumRule : Prop :=
  ∀ (n : ℕ) (α tilt t : ℝ) (hα : 0 < α) (ht : 0 < t),
    let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
    DeformedLaguerreLadderSumRule (n + 1 : ℕ) α tilt t
      (deformedLaguerreLittleR (tilt := tilt) hα' ht n)
      (deformedLaguerreBeta n α tilt t)
      (deformedLaguerreR (tilt := tilt) hα' ht (n + 1))
      (deformedLaguerreR (tilt := tilt) hα' ht n)
      (∑ i : Fin (n + 1), deformedLaguerreR (tilt := tilt) hα' ht i.val)

/-- The actual differential identity (239), obtained by differentiating
the subleading coefficient in Chen–McKay (241) and (243). -/
def ActualDeformedLaguerreSigmaDerivative : Prop :=
  ∀ (n : ℕ) (α tilt t : ℝ) (hα : 0 < α) (ht : 0 < t),
    let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
    HasDerivAt (deformedLaguerreSigma (n + 1) α tilt)
      (-deformedLaguerreLittleR (tilt := tilt) hα' ht n) t

private theorem differentiableAt_deriv_deformedLaguerreSigma (N : ℕ) (α tilt : ℝ)
    (hα : -1 < α) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (deriv (deformedLaguerreSigma N α tilt)) t := by
  let D := deformedLaguerreHankel N α tilt
  have hd : ContDiffOn ℝ 3 D (Ioi 0) :=
    (contDiffOn_deformedLaguerreHankel_shift N α tilt hα).of_le (by simp)
  have hLog : ContDiffOn ℝ 3 (fun u => Real.log (D u)) (Ioi 0) :=
    hd.log (fun u hu => (deformedLaguerreHankel_pos N hα hu).ne')
  have hSigma : ContDiffOn ℝ 2 (deformedLaguerreSigma N α tilt) (Ioi 0) :=
    contDiff_id.contDiffOn.mul (hLog.deriv_of_isOpen (m := 2) isOpen_Ioi (by norm_num))
  exact ((hSigma.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).contDiffAt
    (Ioi_mem_nhds ht)).differentiableAt (by norm_num)

/-- The positive-base-parameter finite equation is reduced to the two
actual ladder identities. Norm evolution is supplied by the determinant
derivative and the quotient of adjacent monic norms. -/
theorem proposition2_3_positiveAlpha_of_actual_ladder
    (hSumRule : ActualDeformedLaguerreLadderSumRule)
    (hSigmaDerivative : ActualDeformedLaguerreSigmaDerivative) : Proposition2_3PositiveAlpha := by
  intro N α tilt t hN hα ht
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
  let r (u : ℝ) := if hu : 0 < u then deformedLaguerreLittleR (tilt := tilt) hα' hu n else 0
  let R (k : ℕ) (u : ℝ) := if hu : 0 < u then deformedLaguerreR (tilt := tilt) hα' hu k else 0
  let Rsum (u : ℝ) := ∑ i : Fin (n + 1), R i.val u
  apply deformedLaguerre_sigma_of_ladder (n + 1) α tilt ht r
    (deformedLaguerreBeta n α tilt) (R (n + 1)) (R n) Rsum
  · filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := hu
    simpa only [r, R, Rsum, dite_true, hu'] using hSumRule n α tilt u hα hu'
  · filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := hu
    simpa only [Rsum, R, dite_true, hu'] using deformedLaguerreSigma_eq_sum_R (n + 1) hα' hu'
  · filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := hu
    simpa only [r, dite_true, hu'] using hSigmaDerivative n α tilt u hα hu'
  · exact differentiableAt_deriv_deformedLaguerreSigma (n + 1) α tilt hα' ht
  · simpa only [R, dite_true, ht] using hasDerivAt_deformedLaguerreBeta n (tilt := tilt) hα' ht

/-- Theorem 1.2 from the positive-base-parameter case of Proposition 2.3. -/
theorem theorem1_2_of_positiveAlpha (hPositive : Proposition2_3PositiveAlpha) : Theorem1_2 :=
  theorem1_2_of_proposition2_3 (proposition2_3_of_positiveAlpha hPositive)

/-- The complete downstream proof of Theorem 1.2 from the two remaining
identities for the actual deformed Laguerre polynomials. -/
theorem theorem1_2_of_actual_ladder
    (hSumRule : ActualDeformedLaguerreLadderSumRule)
    (hSigmaDerivative : ActualDeformedLaguerreSigmaDerivative) : Theorem1_2 :=
  theorem1_2_of_positiveAlpha (proposition2_3_positiveAlpha_of_actual_ladder hSumRule hSigmaDerivative)

end

end DistinguishedPainleve
