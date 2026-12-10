import SymplecticOrthogonal.JacobiHankelExpansion
import SymplecticOrthogonal.JacobiHankelScaledHookInitial
import SymplecticOrthogonal.JacobiLaplaceAnalytic

/-! Proposition 4.1 identifies the empty-partition jets with the normalized
Jacobi mixed moments. The positive zero-time determinant is common to all
jets. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

namespace SymplecticOrthogonal

/-- The empty jet divided by the Jacobi mass is the mixed moment in (7). -/
theorem jacobiScaledEmptyJet_eq_normalization_mul_mixed {k N : ℕ}
    (hN : 0 < N) (a : ℝ) {b t : ℝ} (n : Fin k → ℕ)
    (hb : -1 < b) (ha : (insertionWeight n : ℝ) - 1 < a) (ht : 0 ≤ t) :
    let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
    jacobiScaledEmptyJet N a b n t = Z * jacobiMixed N a b n t := by
  dsimp only
  have h4 := proposition4_1 N k a b n hN hb ha
  have h := (h4.2 (t / (N : ℝ) ^ 2) (div_nonneg ht (sq_nonneg _))).2
  have hF : (fun x : Fin N → ℝ => Real.exp (-(t / (N : ℝ) ^ 2) * finitePowerSum 1 x) *
      ∏ i, finitePowerSum (i.val + 2) x ^ n i) = jacobiMixedIntegrand n t := by
    funext x
    simp only [jacobiMixedIntegrand, scaledJacobiPowerSum_eq, Nat.mul_one]
    congr 2
    ring
  rw [hF] at h
  rw [jacobiScaledEmptyJet_eq_mixedHankel, jacobiMixed, h]
  have hZ := h4.1.ne'
  field_simp

/-- With no higher-time marks the normalized empty jet is the Jacobi
Laplace transform, up to the same constant mass. -/
theorem jacobiScaledEmptyJet_zero_eq_normalization_mul_laplace {k N : ℕ}
    (hN : 0 < N) (a : ℝ) {b t : ℝ} (hb : -1 < b) (ha : -1 < a) (ht : 0 ≤ t) :
    let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
    jacobiScaledEmptyJet N a b (fun _ : Fin k => 0) t = Z * jacobiLaplace N a b t := by
  have hWeight : (insertionWeight (fun _ : Fin k => 0) : ℝ) - 1 < a := by
    simpa [insertionWeight] using ha
  dsimp only
  rw [jacobiScaledEmptyJet_eq_normalization_mul_mixed hN a _ hb hWeight ht]
  simp [jacobiMixed, jacobiMixedIntegrand, jacobiLaplace]

/-- Every positive-time derivative of the zero-mark jet has the same
constant Hankel mass. -/
theorem iteratedDeriv_jacobiScaledEmptyJet_zero {k N : ℕ}
    (hN : 0 < N) (m : ℕ) (a : ℝ) {b t : ℝ} (hb : -1 < b) (ha : -1 < a) (ht : 0 < t) :
    let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
    iteratedDeriv m (jacobiScaledEmptyJet N a b (fun _ : Fin k => 0)) t =
      Z * iteratedDeriv m (jacobiLaplace N a b) t := by
  let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
  have hEq : jacobiScaledEmptyJet N a b (fun _ : Fin k => 0) =ᶠ[𝓝 t]
      fun u => Z * jacobiLaplace N a b u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact jacobiScaledEmptyJet_zero_eq_normalization_mul_laplace hN a hb ha hu.le
  rw [hEq.iteratedDeriv_eq m, iteratedDeriv_const_mul_field]

/-- Differentiation of the base jet with its constant zero-time mass. -/
theorem hasDerivAt_normalization_mul_iteratedDeriv_jacobiLaplace (N m : ℕ)
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
    HasDerivAt (fun u => Z * iteratedDeriv m (jacobiLaplace N a b) u)
      (Z * iteratedDeriv (m+1) (jacobiLaplace N a b) t) t :=
  (hasDerivAt_iteratedDeriv_jacobiLaplace N m ha hb ht).const_mul _

end SymplecticOrthogonal
