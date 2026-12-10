import JointMoments.ISDENonpositiveMoments
import JointMoments.ISDEPositiveMoments
import JointMoments.PaperProposition2_10
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Proposition 2.10 and the limiting value in Theorem 1.2 of
arXiv:2005.13961v2. The two moment arguments are carried out on the same
boundary equilibrium used in Theorem 2.2. -/

open Filter MeasureTheory
open scoped Topology

namespace JointMoments

noncomputable section

/-- The trace-moment convergence supplying Proposition 2.10, for every law
of Definition 1.1. -/
theorem normalizedTrace_moment_limit (s h : ℝ) (μ : ProbabilityMeasure Configuration)
    (hs : -(1 / 2 : ℝ) < s) (hh : 0 ≤ h) (hhs : h < s + 1 / 2)
    (hμ : IsHuaPickrellPointLaw s μ) :
    Integrable (fun C => |C.principalValue| ^ (2 * h)) μ.toMeasure ∧
      Tendsto (fun n : ℕ => ∫ x, |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s)
        atTop (𝓝 (principalRpowMoment μ h)) := by
  let ν := realBoundaryEquilibrium s hs
  have hDet := ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith)
  have hUnique := (configurationLawFromISDE_spec ν hDet (ae_isde_strict_cutoff_tendsto_gamma1 s hs)).2.1
  have he : μ = huaPickrellConfiguration s hs := hUnique μ hμ
  subst μ
  by_cases hsPos : 0 < s
  · exact tendsto_normalizedTrace_absRpow_configuration_of_pos s h hsPos hh hhs
  · exact tendsto_normalizedTrace_absRpow_configuration_of_nonpos s h hs (le_of_not_gt hsPos) hh hhs

/-- The actual trace powers have uniformly vanishing tails on the full
parameter strip. The higher power lies in the same proved moment range. -/
theorem normalizedTrace_uniform_tails (s h : ℝ) (μ : ProbabilityMeasure Configuration)
    (hs : -(1 / 2 : ℝ) < s) (hh : 0 ≤ h) (hhs : h < s + 1 / 2)
    (hμ : IsHuaPickrellPointLaw s μ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (∫ x in {x : Row (n + 1) | R < |normalizedTrace x| ^ (2 * h)},
        |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s) ≤ ε := by
  intro ε hε
  let r := (h + (s + 1 / 2)) / 2
  have hhr : h < r := by dsimp [r]; linarith
  have hr : 0 < r := hh.trans_lt hhr
  have hrs : r < s + 1 / 2 := by dsimp [r]; linarith
  obtain ⟨K, hK⟩ := (normalizedTrace_moment_limit s r μ hs hr.le hrs hμ).2.bddAbove_range
  have hbound (n : ℕ) : (∫ x, |normalizedTrace x| ^ (2 * r) ∂huaPickrell (n + 1) s) ≤ K :=
    hK ⟨n, rfl⟩
  have hExponent : 0 < 2 * r - 2 * h := by linarith
  have hDecay : Tendsto (fun R : ℝ => R ^ (2 * h - 2 * r) * K) atTop (𝓝 0) := by
    simpa only [neg_sub, zero_mul] using (tendsto_rpow_neg_atTop hExponent).mul_const K
  obtain ⟨R, hR, hSmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Metric.tendsto_nhds.mp hDecay ε hε)).exists
  refine ⟨R ^ (2 * h), Real.rpow_pos_of_pos hR _, ?_⟩
  intro n
  let a := fun x : Row (n + 1) => |normalizedTrace x|
  let S := {x : Row (n + 1) | R ^ (2 * h) < a x ^ (2 * h)}
  let P := huaPickrell (n + 1) s
  have hlow : Integrable (fun x => a x ^ (2 * h)) P :=
    integrable_normalizedTrace_absRpow s h hs (by linarith) hhs n
  have hhi : Integrable (fun x => a x ^ (2 * r)) P :=
    integrable_normalizedTrace_absRpow s r hs (by linarith) hrs n
  have hm : MeasurableSet S := by
    apply measurableSet_lt measurable_const
    have ha : Measurable a := by unfold a normalizedTrace traceSum; fun_prop
    exact (Real.continuous_rpow_const (by positivity)).measurable.comp ha
  have hDom : ∀ x ∈ S, a x ^ (2 * h) ≤ R ^ (2 * h - 2 * r) * a x ^ (2 * r) := by
    intro x hx
    have hax : 0 ≤ a x := abs_nonneg _
    have hXR : R < a x := by
      by_contra! hn
      exact (not_lt_of_ge (Real.rpow_le_rpow hax hn (by positivity))) hx
    calc
      a x ^ (2 * h) = a x ^ (2 * h - 2 * r) * a x ^ (2 * r) := by
        rw [← Real.rpow_add (hR.trans hXR), show 2 * h - 2 * r + 2 * r = 2 * h by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR hXR.le (by linarith)) (Real.rpow_nonneg hax _)
  change (∫ x in S, a x ^ (2 * h) ∂P) ≤ ε
  calc
    _ ≤ ∫ x in S, R ^ (2 * h - 2 * r) * a x ^ (2 * r) ∂P :=
      setIntegral_mono_on hlow.integrableOn (hhi.const_mul _).integrableOn hm hDom
    _ ≤ ∫ x, R ^ (2 * h - 2 * r) * a x ^ (2 * r) ∂P :=
      setIntegral_le_integral (hhi.const_mul _) (Eventually.of_forall fun _ => by positivity)
    _ ≤ R ^ (2 * h - 2 * r) * K := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hbound n) (by positivity)
    _ ≤ ε := by
      rw [Real.dist_eq, sub_zero] at hSmall
      exact (le_abs_self _).trans hSmall.le

/-- The convergence and finite limiting moment asserted in Theorem 1.2. -/
theorem theorem1_2_moment_limit (s h : ℝ) (μ : ProbabilityMeasure Configuration)
    (hs : -(1 / 2 : ℝ) < s) (hh : 0 ≤ h) (hhs : h < s + 1 / 2)
    (hμ : IsHuaPickrellPointLaw s μ) :
    Integrable (fun C => |C.principalValue| ^ (2 * h)) μ.toMeasure ∧
      Tendsto (fun n : ℕ => jointMoment (n + 1) s h /
        ((n : ℝ) + 1) ^ (s ^ 2 + 2 * h)) atTop (𝓝 (limitingMoment μ s h)) := by
  have hi := (normalizedTrace_moment_limit s h μ hs hh hhs hμ).1
  exact ⟨hi, proposition2_10 s h μ hs hh hhs hμ (normalizedTrace_uniform_tails s h μ hs hh hhs hμ)⟩

theorem limitingMoment_zero_pos (s : ℝ) (μ : ProbabilityMeasure Configuration) :
    0 < limitingMoment μ s 0 := by
  simpa [limitingMoment, principalRpowMoment] using barnesConstant_pos s

end
end JointMoments
