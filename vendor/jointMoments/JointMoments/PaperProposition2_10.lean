import JointMoments.ConfigurationLimit
import JointMoments.JointMomentLimit
import JointMoments.PaperTheorem2_4
import JointMoments.UniformMomentConvergence

/-! Proposition 2.10 of arXiv:2005.13961v2, p. 14. The hypothesis is uniform
integrability of the normalized trace powers, expressed as uniform tail
integrals for their finite laws. -/

open Filter MeasureTheory
open scoped Topology

namespace JointMoments

noncomputable section

theorem integrable_normalizedTrace_absRpow (s h : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (hh : -(1 / 2 : ℝ) < h) (hhs : h < s + 1 / 2) (n : ℕ) :
    Integrable (fun x : Row (n + 1) => |normalizedTrace x| ^ (2 * h)) (huaPickrell (n + 1) s) := by
  have hi := (proposition2_7 (n + 1) s h (Nat.succ_pos n) hs hh hhs).2.1
  have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hf : (fun x : Row (n + 1) => |normalizedTrace x| ^ (2 * h)) =
      (fun x : Row (n + 1) => |traceSum x| ^ (2 * h) / (((n + 1 : ℕ) : ℝ)) ^ (2 * h)) := by
    funext x
    change |traceSum x / ((n + 1 : ℕ) : ℝ)| ^ (2 * h) = _
    rw [abs_div, abs_of_nonneg hn, Real.div_rpow (abs_nonneg _) hn]
  rw [hf]
  exact hi.div_const _

/-- Proposition 2.10, the implication from uniform integrability to (14). -/
theorem proposition2_10 (s h : ℝ) (μ : ProbabilityMeasure Configuration)
    (hs : -(1 / 2 : ℝ) < s) (hh : 0 ≤ h) (hhs : h < s + 1 / 2)
    (hμ : IsHuaPickrellPointLaw s μ)
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (∫ x in {x : Row (n + 1) | R < |normalizedTrace x| ^ (2 * h)},
        |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s) ≤ ε) :
    Tendsto (fun n : ℕ => jointMoment (n + 1) s h /
      ((n : ℝ) + 1) ^ (s ^ 2 + 2 * h)) atTop (𝓝 (limitingMoment μ s h)) := by
  let ρ (n : ℕ) : ProbabilityMeasure (Row (n + 1)) :=
    ⟨huaPickrell (n + 1) s, huaPickrellFiniteLaw _ s (Nat.succ_pos n) hs⟩
  let P (n : ℕ) := (ρ n).map (normalizedTrace (N := n + 1))
  let Q := μ.map Configuration.principalValue
  let f := fun t : ℝ => |t| ^ (2 * h)
  have hT (n : ℕ) : Measurable (normalizedTrace (N := n + 1)) := by
    unfold normalizedTrace traceSum
    fun_prop
  have hf : Measurable f := ((Real.continuous_rpow_const (by positivity)).comp continuous_abs).measurable
  have hWeak : Tendsto P atTop (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have hFinite (n : ℕ) : (∫ t, g t ∂(P n).toMeasure) =
        ∫ x, g (normalizedTrace x) ∂huaPickrell (n + 1) s :=
      integral_map (hT n).aemeasurable g.continuous.measurable.aestronglyMeasurable
    have hLimit : (∫ t, g t ∂Q.toMeasure) = ∫ C, g C.principalValue ∂μ.toMeasure :=
      integral_map Configuration.measurable_principalValue.aemeasurable
        g.continuous.measurable.aestronglyMeasurable
    simpa only [hFinite, hLimit] using (theorem2_2.2 s μ hs hμ g)
  have hInt (n : ℕ) : Integrable f (P n).toMeasure := by
    exact (integrable_map_measure hf.aestronglyMeasurable (hT n).aemeasurable).2
      (integrable_normalizedTrace_absRpow s h hs (by linarith) hhs n)
  have hTail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (∫ t in {t : ℝ | R < f t}, f t ∂(P n).toMeasure) ≤ ε := by
    intro ε hε
    obtain ⟨R, hR, hRtail⟩ := hUI ε hε
    refine ⟨R, hR, ?_⟩
    intro n
    have hm : MeasurableSet {t : ℝ | R < f t} := measurableSet_lt measurable_const hf
    change (∫ t in {t : ℝ | R < f t}, f t ∂(huaPickrell (n + 1) s).map normalizedTrace) ≤ ε
    rw [setIntegral_map hm hf.aestronglyMeasurable (hT n).aemeasurable]
    exact hRtail n
  obtain ⟨_, ht⟩ := tendsto_integral_absRpow_of_uniform_tails (show 0 ≤ 2 * h by positivity)
    hWeak hInt hTail
  have hFinite (n : ℕ) : (∫ t, f t ∂(P n).toMeasure) =
      ∫ x, f (normalizedTrace x) ∂huaPickrell (n + 1) s :=
    integral_map (hT n).aemeasurable hf.aestronglyMeasurable
  have hLimit : (∫ t, f t ∂Q.toMeasure) = principalRpowMoment μ h :=
    integral_map Configuration.measurable_principalValue.aemeasurable hf.aestronglyMeasurable
  apply tendsto_jointMoment_of_trace_limit proposition2_7 theorem2_4 s h hs hh hhs μ
  rw [← hLimit]
  exact ht.congr hFinite

end
end JointMoments
