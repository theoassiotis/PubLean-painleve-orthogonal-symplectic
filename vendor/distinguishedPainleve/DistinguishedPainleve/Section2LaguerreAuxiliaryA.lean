import DistinguishedPainleve.Section2LaguerreNormEvolution

open Filter MeasureTheory Polynomial Set

namespace DistinguishedPainleve

noncomputable section

/-- The two moment terms of the (A_n) ladder function, obtained from
the potential difference quotient and matching powers in the weight. -/
def deformedLaguerreAuxiliaryA {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) (n : ℕ) (z : ℝ) : ℝ :=
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht n
  let h := deformedLaguerreNorm (tilt := tilt) hα ht n
  (α * deformedLaguerrePairing (α - 1) tilt t P P / z +
    tilt * deformedLaguerrePairing α (tilt - 1) t P P / (z + t)) / h

/-- The actual (A_n) rational form (219) of Chen–McKay for positive
(alpha), using spatial integration by parts to identify its residue at zero. -/
theorem deformedLaguerreAuxiliaryA_eq {α tilt t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (n : ℕ) (z : ℝ) :
    let hα0 : -1 < α := (show (-1 : ℝ) < 0 by norm_num).trans hα
    deformedLaguerreAuxiliaryA (tilt := tilt) hα0 ht n z =
      laguerreLadderA t (deformedLaguerreR (tilt := tilt) hα0 ht n) z := by
  let hα0 : -1 < α := (show (-1 : ℝ) < 0 by norm_num).trans hα
  let P := deformedLaguerrePolynomial (tilt := tilt) hα0 ht n
  let h := deformedLaguerreNorm (tilt := tilt) hα0 ht n
  let c := α * deformedLaguerrePairing (α - 1) tilt t P P
  let d := tilt * deformedLaguerrePairing α (tilt - 1) t P P
  have hn : P.degree = (n : WithBot ℕ) := by
    obtain ⟨hm, hn⟩ := deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα0 ht n
    change P.natDegree = n at hn
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hn]
  have hp : P ≠ 0 := (deformedLaguerrePolynomial_monic_natDegree hα0 ht n).1.ne_zero
  have hOrth : deformedLaguerrePairing α tilt t P P.derivative = 0 :=
    deformedLaguerrePolynomial_orthogonal_of_degree_lt hα0 ht n _
      (hn ▸ Polynomial.degree_derivative_lt hp)
  have hOrth' : deformedLaguerrePairing α tilt t P.derivative P = 0 := by
    rw [← hOrth]
    simp only [deformedLaguerrePairing, mul_comm (P.derivative.eval _) (P.eval _)]
  have hIBP := deformedLaguerrePairing_spatial_deriv (tilt := tilt) hα ht P P
  rw [hOrth, hOrth', add_zero] at hIBP
  change 0 = h - c - d at hIBP
  have hc : c = h - d := by linarith
  have hn0 : h ≠ 0 := (deformedLaguerreNorm_pos hα0 ht n).ne'
  change (c / z + d / (z + t)) / h = (1 - d / h) / z + (d / h) / (z + t)
  rw [hc]
  simp only [div_eq_mul_inv]
  linear_combination z⁻¹ * mul_inv_cancel₀ hn0

end

end DistinguishedPainleve
