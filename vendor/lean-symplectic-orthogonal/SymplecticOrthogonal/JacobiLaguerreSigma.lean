module

public import SymplecticOrthogonal.Painleve
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The affine change of the finite Laguerre sigma function into the Jacobi
sigma function. The source polynomial is the right-hand side of (49) in
Distinguished Painlevé. -/

open Filter Set
open scoped Topology

@[expose] public section

namespace SymplecticOrthogonal

/-- The finite deformed-Laguerre sigma polynomial of equation (49). -/
def laguerreSigmaRhs (n α tilt t H p : ℝ) : ℝ :=
  let u := t * p - H
  (u + p * (2 * n + α + tilt) + n * tilt) ^ 2 -
    4 * p * (u + n * (n + α + tilt)) * (p + tilt)

theorem laguerreSigmaRhs_eq_jacobi (n a b t σ p : ℝ) :
    laguerreSigmaRhs n b (-a - b - 2 * n) t (σ - n * (a + n) + n * t) (p + n) =
      jacobiSigmaRhs n a b t σ p := by
  unfold laguerreSigmaRhs jacobiSigmaRhs
  ring

/-- The positive reciprocal-substitution factor contributes an affine term
to the logarithmic derivative. The normalizing constant has zero derivative. -/
theorem sigma_eq_shift_of_laplace_transform {n c Z : ℝ} {F D : ℝ → ℝ}
    (hZ : 0 < Z) (hD : ∀ u > 0, 0 < D u)
    (hDiff : ∀ u > 0, DifferentiableAt ℝ D u)
    (hTransform : ∀ u > 0, F u = u ^ c * Real.exp (-n * u) * D u / Z)
    {t : ℝ} (ht : 0 < t) :
    t * deriv (fun u => Real.log (F u)) t =
      t * deriv (fun u => Real.log (D u)) t + c - n * t := by
  let G (u : ℝ) := Real.log (D u)
  have hnear : (fun u => Real.log (F u)) =ᶠ[𝓝 t]
      (fun u => c * Real.log u - n * u + G u - Real.log Z) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hp := mul_pos (Real.rpow_pos_of_pos hu c) (Real.exp_pos (-n * u))
    rw [hTransform u hu, Real.log_div (mul_pos hp (hD u hu)).ne' hZ.ne',
      Real.log_mul hp.ne' (hD u hu).ne',
      Real.log_mul (Real.rpow_pos_of_pos hu _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hu, Real.log_exp]
    unfold G
    ring
  have hG : DifferentiableAt ℝ G t := (hDiff t ht).log (hD t ht).ne'
  have hder := (((Real.hasDerivAt_log ht.ne').const_mul c).sub
    ((hasDerivAt_id' t).const_mul n) |>.add hG.hasDerivAt).sub_const (Real.log Z)
  have h1 : deriv (fun u => Real.log (F u)) t =
      c * t⁻¹ - n + deriv G t := by
    rw [hnear.deriv_eq]
    simpa only [Pi.sub_apply, Pi.add_apply, mul_one] using hder.deriv
  rw [h1]
  change t * (c * t⁻¹ - n + deriv G t) = t * deriv G t + c - n * t
  field_simp [ht.ne']
  ring

/-- The affine sigma change transports the finite Laguerre equation on positive time. -/
theorem jacobiSigma_eq_of_laguerreSigmaShift {n a b t : ℝ} {S H : ℝ → ℝ}
    (ht : 0 < t)
    (hShift : ∀ u > 0, S u = H u + n * (a + n) - n * u)
    (hDiff : ∀ u > 0, DifferentiableAt ℝ H u)
    (hEq : (t * deriv (deriv H) t) ^ 2 =
      laguerreSigmaRhs n b (-a - b - 2 * n) t (H t) (deriv H t)) :
    (t * iteratedDeriv 2 S t) ^ 2 = jacobiSigmaRhs n a b t (S t) (deriv S t) := by
  have hd (u : ℝ) (hu : 0 < u) : deriv S u = deriv H u - n := by
    have h := ((hDiff u hu).hasDerivAt.add_const (n * (a + n))).sub
      ((hasDerivAt_id' u).const_mul n)
    have hnear : (fun v => H v + n * (a + n) - n * v) =ᶠ[𝓝 u] S := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact (hShift v hv).symm
    simpa only [mul_one] using (h.congr_of_eventuallyEq hnear.symm).deriv
  have hnear : deriv S =ᶠ[𝓝 t] (fun u => deriv H u - n) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact hd u hu
  rw [iteratedDeriv_succ, iteratedDeriv_one, hnear.deriv_eq, deriv_sub_const]
  rw [hEq, show H t = S t - n * (a + n) + n * t by linarith [hShift t ht],
    show deriv H t = deriv S t + n by linarith [hd t ht], laguerreSigmaRhs_eq_jacobi]

end SymplecticOrthogonal
