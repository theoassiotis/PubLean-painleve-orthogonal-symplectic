import DistinguishedPainleve.Section2LaguerreCoefficients
import DistinguishedPainleve.Section2LaguerreInput

open Polynomial

namespace DistinguishedPainleve

noncomputable section

/-- The two moment terms of the (B_{n+1}) ladder function. -/
def deformedLaguerreAuxiliaryB {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) (n : ℕ) (z : ℝ) : ℝ :=
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
  (α * deformedLaguerrePairing (α - 1) tilt t (P (n + 1)) (P n) / z +
    tilt * deformedLaguerrePairing α (tilt - 1) t (P (n + 1)) (P n) / (z + t)) /
      deformedLaguerreNorm (tilt := tilt) hα ht n

/-- The derivative of the next monic polynomial pairs with its predecessor
through the coefficient of its leading term. -/
theorem deformedLaguerrePairing_derivative_successor {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (n : ℕ) :
    deformedLaguerrePairing α tilt t
      (deformedLaguerrePolynomial (tilt := tilt) hα ht (n + 1)).derivative
      (deformedLaguerrePolynomial (tilt := tilt) hα ht n) =
        ((n + 1 : ℕ) : ℝ) * deformedLaguerreNorm (tilt := tilt) hα ht n := by
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht (n + 1)
  have hp := deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα ht (n + 1)
  have hPdeg : P.natDegree = n + 1 := hp.2
  have hPcoeff : P.coeff (n + 1) = 1 := by rw [← hPdeg]; exact hp.1
  have hPderivDeg : P.derivative.natDegree ≤ n := by
    rw [Polynomial.natDegree_derivative, hPdeg]
    omega
  change deformedLaguerrePairing α tilt t P.derivative _ = _
  rw [deformedLaguerrePairing_eq_coeff_mul_norm hα ht n P.derivative hPderivDeg,
    Polynomial.coeff_derivative, hPcoeff, one_mul]
  simp only [Nat.cast_add, Nat.cast_one]

/-- The rational form (220) of Chen–McKay, with the residue at zero
given by the adjacent monic derivative and spatial integration by parts. -/
theorem deformedLaguerreAuxiliaryB_eq {α tilt t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (n : ℕ) (z : ℝ) :
    let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
    deformedLaguerreAuxiliaryB (tilt := tilt) hα' ht n z =
      laguerreLadderB ((n + 1 : ℕ) : ℝ) t (deformedLaguerreLittleR (tilt := tilt) hα' ht n) z := by
  let hα' : -1 < α := (by norm_num : (-1 : ℝ) < 0).trans hα
  let P := deformedLaguerrePolynomial (tilt := tilt) hα' ht (n + 1)
  let Q := deformedLaguerrePolynomial (tilt := tilt) hα' ht n
  let h := deformedLaguerreNorm (tilt := tilt) hα' ht n
  let c := α * deformedLaguerrePairing (α - 1) tilt t P Q
  let d := tilt * deformedLaguerrePairing α (tilt - 1) t P Q
  have hQdeg : Q.natDegree = n :=
    (deformedLaguerrePolynomial_monic_natDegree hα' ht n).2
  have hPderiv : deformedLaguerrePairing α tilt t P.derivative Q = ((n + 1 : ℕ) : ℝ) * h :=
    deformedLaguerrePairing_derivative_successor hα' ht n
  have hQderiv : deformedLaguerrePairing α tilt t P Q.derivative = 0 :=
    deformedLaguerrePolynomial_orthogonal_of_natDegree_lt hα' ht (n + 1) Q.derivative
      ((Polynomial.natDegree_derivative_le Q).trans_lt (by omega))
  have hOrth : deformedLaguerrePairing α tilt t P Q = 0 :=
    deformedLaguerrePolynomial_orthogonal hα' ht (Nat.succ_ne_self n)
  have hIBP := deformedLaguerrePairing_spatial_deriv (tilt := tilt) hα ht P Q
  rw [hPderiv, hQderiv, hOrth, add_zero] at hIBP
  change ((n + 1 : ℕ) : ℝ) * h = 0 - c - d at hIBP
  have hC : c = -((n + 1 : ℕ) : ℝ) * h - d := by linarith
  have hne : h ≠ 0 := (deformedLaguerreNorm_pos hα' ht n).ne'
  change (c / z + d / (z + t)) / h = -(((n + 1 : ℕ) : ℝ) + d / h) / z + (d / h) / (z + t)
  rw [hC]
  simp only [div_eq_mul_inv]
  linear_combination -((n + 1 : ℕ) : ℝ) * z⁻¹ * mul_inv_cancel₀ hne

end

end DistinguishedPainleve
