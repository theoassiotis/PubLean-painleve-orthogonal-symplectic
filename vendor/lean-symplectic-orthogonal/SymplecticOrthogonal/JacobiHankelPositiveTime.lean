import SymplecticOrthogonal.JacobiHankelEntry
import SymplecticOrthogonal.JacobiHankelExpansion
import SymplecticOrthogonal.JacobiHankelScaledHookInitial
import Batteries.Tactic.OpenPrivate

/-! The exponential damping makes every shifted Jacobi entry integrable
at positive time. The determinant and probability normalization are
the same as in Proposition 4.1. -/

open Filter MeasureTheory Set
open scoped BigOperators

open private jacobiAndreief_from_portfolio reversedMonomial shiftedMonomial
  jacobiMonomialPair_eq_weight integral_weighted_jacobi_eq_mixedHankel_of_pairs
  jacobiHankelLaw_of_weighted from SymplecticOrthogonal.JacobiHankelExpansion

noncomputable section

namespace SymplecticOrthogonal

/-- The positive-time mixed Hankel formula only needs the ordinary Jacobi
probability parameter range. -/
theorem jacobiMixed_unscaled_eq_hankel_pos (N : ℕ) {k : ℕ} (a b s : ℝ)
    (n : Fin k → ℕ) (ha : -1 < a) (hb : -1 < b) (hs : 0 < s) :
    let f := fun x : Fin N → ℝ =>
      Real.exp (-s * finitePowerSum 1 x) * ∏ i, finitePowerSum (i.val+2) x ^ n i
    Integrable f (jacobiLaw N a b) ∧
      (∫ x, f x ∂jacobiLaw N a b) =
        jacobiMixedHankel N a b s n / jacobiShiftedHankel N a b 0 (fun _ => 0) := by
  apply jacobiHankelLaw_of_weighted jacobiAndreief_from_portfolio N a b s n ha hb
  apply integral_weighted_jacobi_eq_mixedHankel_of_pairs jacobiAndreief_from_portfolio
  intro l i j
  let shift := jacobiHankelLayoutShift l
  let c := a + 2*(N:ℝ)-2 - ((i.val+j.val+shift j : ℕ):ℝ)
  refine (integrableOn_jacobiReciprocalWeight c hb hs).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
    with x hx
  exact (jacobiMonomialPair_eq_weight a b s shift i j hx.1).symm

/-- The same positive-time formula after the paper's rank scaling. -/
theorem jacobiScaledEmptyJet_eq_normalization_mul_mixed_pos {k N : ℕ}
    (hN : 0 < N) (a : ℝ) {b t : ℝ} (n : Fin k → ℕ)
    (hb : -1 < b) (ha : -1 < a) (ht : 0 < t) :
    let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
    jacobiScaledEmptyJet N a b n t = Z * jacobiMixed N a b n t := by
  dsimp only
  have hNt : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN
  have h := (jacobiMixed_unscaled_eq_hankel_pos N a b (t/(N:ℝ)^2) n ha hb
    (div_pos ht (pow_pos hNt _))).2
  have hF : (fun x : Fin N → ℝ => Real.exp (-(t/(N:ℝ)^2) * finitePowerSum 1 x) *
      ∏ i, finitePowerSum (i.val+2) x ^ n i) = jacobiMixedIntegrand n t := by
    funext x
    simp only [jacobiMixedIntegrand, scaledJacobiPowerSum_eq, Nat.mul_one]
    congr 2
    ring
  dsimp only at h
  rw [hF] at h
  rw [jacobiScaledEmptyJet_eq_mixedHankel, jacobiMixed, h]
  have hZ : jacobiShiftedHankel N a b 0 (fun _ => 0) ≠ 0 := by
    rw [jacobiShiftedHankel_zero_eq_jacobiNormalization N ha hb]
    exact (jacobiNormalization_pos N ha hb).ne'
  field_simp

end SymplecticOrthogonal
