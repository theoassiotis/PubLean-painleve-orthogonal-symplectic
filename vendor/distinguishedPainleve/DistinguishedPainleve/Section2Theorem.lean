import DistinguishedPainleve.Section2FiniteSigma

/-! The final limit and boundary conditions of Theorem 1.2 in
arXiv:2009.04760v3. -/

open Filter
open scoped Topology

namespace DistinguishedPainleve

/-- Proposition 2.4 for the actual finite and limiting characteristics. -/
theorem proposition2_4 : Proposition2_4 :=
  proposition2_4_of_finiteIntegral finiteIntegralRepresentation

/-- Strict positivity and reality on all of the real line, in the proof
of Theorem 1.2 following (56). -/
theorem phi_real_pos (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (t : ℝ) :
    (phi s hs t).im = 0 ∧ 0 < (phi s hs t).re :=
  ⟨phi_im_eq_zero s hs t, (finitePhi_phi_re_pos finiteIntegralRepresentation proposition2_4 s hs).2 t⟩

private theorem finiteTau_hasDerivAt_zero (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (hpos : 1 / 2 < s) (n : ℕ) : HasDerivAt (finiteTau (n + 1) s) 0 0 := by
  have hc : ContDiff ℝ 2 (JointMoments.normalizedTraceCharacteristic (n + 1) s) := by
    exact mod_cast contDiff_finitePhi_of_moment s hs 2 (by decide) (by simp; linarith) n
  exact scaledLogDerivative_hasDerivAt_zero hc (finitePhi_zero s hs n) (finitePhi_even s hs n)

/-- Equation (57) on all of the real line. At zero the finite and limiting
values and first derivatives are computed separately using the moments. -/
theorem tendsto_iteratedDeriv_finiteTau_of_moment (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (k : ℕ) (hk : k ≤ 1) (hsk : (k : ℝ) + 1 < 2 * s + 1) (t : ℝ) :
    Tendsto (fun n => iteratedDeriv k (finiteTau (n + 1) s) t) atTop
      (𝓝 (iteratedDeriv k (tau s hs) t)) := by
  by_cases ht : t = 0
  · subst t
    interval_cases k
    · simpa [finiteTau, tau] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have hpos : 1 / 2 < s := by norm_num at hsk; linarith
      simp only [iteratedDeriv_one, (tau_hasDerivAt_zero s hs hpos).deriv]
      have h₀ (n : ℕ) : deriv (finiteTau (n + 1) s) 0 = 0 :=
        (finiteTau_hasDerivAt_zero s hs hpos n).deriv
      simp only [h₀, tendsto_const_nhds]
  · exact tendsto_iteratedDeriv_finiteTau_of_ne_zero finiteIntegralRepresentation s hs k ht

/-- Theorem 1.2 reduces to the finite deformed Laguerre equation
(Proposition 2.3). Both thresholds at zero are retained. -/
theorem theorem1_2_of_proposition2_3 (h23 : Proposition2_3) : Theorem1_2 := by
  intro s hs
  refine ⟨phi_real_pos s hs, ?_, tau_continuousAt_zero s hs, tau_hasDerivAt_zero s hs⟩
  intro t ht
  refine ⟨analyticAt_tau_of_ne_zero finiteIntegralRepresentation s hs ht, ?_⟩
  have hV : ∀ᶠ n : ℕ in atTop, JointMoments.scaledSigmaPainleveV s (((n : ℝ) + 1)⁻¹)
      (finiteTau (n + 1) s) t := Eventually.of_forall fun n => by
    simpa only [Nat.cast_add, Nat.cast_one] using
      proposition2_1_of_proposition2_3 h23 (n + 1) s t (Nat.succ_pos n) hs ht
  have h := tendsto_iteratedDeriv_finiteTau_of_ne_zero finiteIntegralRepresentation s hs
  apply JointMoments.sigmaPainleveIII_of_scaled_limit s t (fun n => finiteTau (n + 1) s) (tau s hs) hV
  · simpa only [iteratedDeriv_zero] using h 0 ht
  · simpa only [iteratedDeriv_one] using h 1 ht
  · simpa only [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_zero] using h 2 ht

end DistinguishedPainleve
