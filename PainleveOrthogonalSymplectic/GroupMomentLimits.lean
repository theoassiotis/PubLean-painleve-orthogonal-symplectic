import PainleveOrthogonalSymplectic.GroupNormalisations

/-! The finite Haar reduction and the pure Haar asymptotics combine with the
scalar Jacobi moment limit to give the two statements of Theorem 1.3. -/

set_option autoImplicit false

open Filter MeasureTheory SymplecticOrthogonal
open scoped Topology

open private positiveCpow_add' positiveCpow_rpow' from PainleveOrthogonalSymplectic.GroupJacobi

namespace PainleveOrthogonalSymplectic

 
def JacobiMomentConvergence : Prop :=
  ∀ (a b : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega) (h : ℂ),
    -1 < a → -1 < b → IsBesselLaw a ν → h.re < a + 1 →
    Integrable (fun ω => positiveCpow (limitStatistic ω) h) ν.toMeasure ∧
    Tendsto (fun N : ℕ => jacobiMoment N a b h) atTop (𝓝 (besselMoment ν h))

private theorem tendsto_normalized_groupMoment {F J : ℕ → ℂ} {P : ℕ → ℝ} {u C : ℝ}
    {h L : ℂ} (hP : Tendsto (fun N : ℕ => P N / (N : ℝ) ^ u) atTop (𝓝 C))
    (hJ : Tendsto J atTop (𝓝 L))
    (hF : ∀ N : ℕ, 0 < N → F N = (P N : ℂ) * positiveCpow N (2 * h) * J N) :
    Tendsto (fun N : ℕ => F N / positiveCpow N ((u : ℂ) + 2 * h))
      atTop (𝓝 ((C : ℂ) * L)) := by
  have hPC := (Complex.continuous_ofReal.tendsto C).comp hP
  refine (hPC.mul hJ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNpow : (((N : ℝ) ^ u : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hNr u).ne'
  have hCpow : positiveCpow N (2 * h) ≠ 0 := by
    rw [positiveCpow, ite_eq_left hNr]
    exact Complex.exp_ne_zero _
  change ((P N / (N : ℝ) ^ u : ℝ) : ℂ) * J N = _
  rw [hF N hN, positiveCpow_add' hNr, positiveCpow_rpow' hNr, Complex.ofReal_div]
  field_simp [hNpow, hCpow]

/-- The symplectic conclusion of Theorem 1.3 from the full scalar limit (28). -/
theorem usp_theorem1_3_of_jacobiMomentConvergence
    (hConv : JacobiMomentConvergence) : USpTheorem1_3 := by
  intro s h ν hs hh hν
  obtain ⟨hI, hJ⟩ := hConv (s + 1 / 2) (1 / 2) ν h
    (by linarith) (by norm_num) hν (by linarith)
  refine ⟨hI, tendsto_normalized_groupMoment (tendsto_uspPureMoment_normalized hs) hJ ?_⟩
  intro N hN
  exact (usp_lemma1_6 N s h hN hs hh).2.2.2

/-- The even-orthogonal conclusion of Theorem 1.3 from the full scalar limit (28). -/
theorem so_theorem1_3_of_jacobiMomentConvergence
    (hConv : JacobiMomentConvergence) : SOTheorem1_3 := by
  intro s h ν hs hh hν
  obtain ⟨hI, hJ⟩ := hConv (s - 1 / 2) (-1 / 2) ν h
    (by linarith) (by norm_num) hν (by linarith)
  refine ⟨hI, tendsto_normalized_groupMoment (tendsto_soPureMoment_normalized hs) hJ ?_⟩
  intro N hN
  exact (so_lemma1_6 N s h hN hs hh).2.2.2

end PainleveOrthogonalSymplectic
