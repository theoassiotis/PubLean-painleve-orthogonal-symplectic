import PainleveOrthogonalSymplectic.RHFiniteSegmentOrdinaryTraces
import PainleveOrthogonalSymplectic.RHCircleSpectralEvaluation
import Mathlib.Tactic

/-! Identification of ordinary translated-circle traces with the actual
clockwise L² Cauchy operators. No existence of ordinary traces is asserted. -/

open Complex Filter MeasureTheory Set
open scoped Topology
namespace PainleveOrthogonalSymplectic
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- An `Lp` norm limit determines every ordinary pointwise limit, almost
everywhere. Neither the potential limit nor its domain needs to be measurable. -/
theorem ae_forall_limit_eq_of_Lp_tendsto
    {α E ι:Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ:Measure α} {p:ENNReal} [Fact (1≤p)] {l:Filter ι}
    [NeBot l] [IsCountablyGenerated l]
    {f:ι → Lp E p μ} {F:ι → α → E} {u:Lp E p μ}
    (hLp:Tendsto f l (𝓝 u)) (hRep:∀ᶠ i in l,F i =ᵐ[μ] (f i:α → E)) :
    ∀ᵐ x ∂μ, ∀ v:E, Tendsto (fun i => F i x) l (𝓝 v) → v=u x := by
  obtain ⟨s,hs,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually hRep)
  have hRepSeq : ∀ᵐ x ∂μ, ∀ n:ℕ,N≤n → F (s n) x=(f (s n):α → E) x := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn:N≤n
    · exact (hN n hn).mono (fun x hx _ => hx)
    · exact Eventually.of_forall (fun x hx => (hn hx).elim)
  filter_upwards [hAe,hRepSeq] with x hLimit hRep
  intro v hOrd
  exact tendsto_nhds_unique (hOrd.comp hs)
    (hLimit.congr' (eventually_atTop.mpr ⟨N,fun n hn => (hRep n hn).symm⟩))

variable {T:ℝ} [Fact (0<T)]
local notation "μ" => (@AddCircle.haarAddCircle T _)

/-- Exact translated angular chart formula for the actual radial L² operator. -/
theorem coeFn_circleCauchyAtRadius_eq_translated_evaluation
    {R r:ℝ} (hR:0<R) (hr:|r|≠R) (p:ℂ) (f:CircleL2 T) :
    circleCauchyAtRadius T R r f =ᵐ[μ] fun x =>
      circleCauchyEvaluationCLM T R (p+circleRadialPoint r x-p) f := by
  filter_upwards [coeFn_circleCauchyAtRadius hR hr f] with x hx
  rw [add_sub_cancel_left,circleCauchyEvaluationCLM_apply hR (by rw [norm_circleRadialPoint]; exact hr)]
  exact hx

/-- The clockwise positive circle operator is the full exterior ordinary
trace wherever that trace exists, outside one angular null set. -/
theorem circleCauchyPlus_ae_eq_ordinary_exterior_trace
    {R:ℝ} (hR:0<R) (p:ℂ) (f:CircleL2 T) :
    ∀ᵐ x ∂μ, ∀ v:ℂ,
      Tendsto (fun z:ℂ => circleCauchyEvaluationCLM T R (z-p) f)
        (𝓝[{z:ℂ | R<‖z-p‖}] (p+circleRadialPoint R x)) (𝓝 v) →
      v=circleCauchyPlus T f x := by
  have hRep : ∀ᶠ r:ℝ in 𝓝[>] R,
      (fun x => circleCauchyEvaluationCLM T R (p+circleRadialPoint r x-p) f) =ᵐ[μ]
        (circleCauchyAtRadius T R r f:AddCircle T → ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0:0<r := hR.trans hr
    exact (coeFn_circleCauchyAtRadius_eq_translated_evaluation hR
      (by rw [abs_of_pos hr0]; exact ne_of_gt hr) p f).symm
  have hId := ae_forall_limit_eq_of_Lp_tendsto (tendsto_circleCauchyAtRadius_plus hR f) hRep
  filter_upwards [hId] with x hx
  intro v hOrd
  apply hx v
  have hPath : Tendsto (fun r:ℝ => p+circleRadialPoint r x) (𝓝[>] R)
      (𝓝[{z:ℂ | R<‖z-p‖}] (p+circleRadialPoint R x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc:Continuous (fun r:ℝ => p+circleRadialPoint r x) := by
        simp only [circleRadialPoint]
        fun_prop
      exact (hc.tendsto R).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [add_sub_cancel_left,norm_circleRadialPoint,abs_of_pos (hR.trans hr)]
      exact hr
  exact hOrd.comp hPath

/-- The clockwise negative circle operator is the full interior ordinary
trace wherever that trace exists, outside one angular null set. -/
theorem circleCauchyMinus_ae_eq_ordinary_interior_trace
    {R:ℝ} (hR:0<R) (p:ℂ) (f:CircleL2 T) :
    ∀ᵐ x ∂μ, ∀ v:ℂ,
      Tendsto (fun z:ℂ => circleCauchyEvaluationCLM T R (z-p) f)
        (𝓝[{z:ℂ | ‖z-p‖<R}] (p+circleRadialPoint R x)) (𝓝 v) →
      v=circleCauchyMinus T f x := by
  have hRep : ∀ᶠ r:ℝ in 𝓝[<] R,
      (fun x => circleCauchyEvaluationCLM T R (p+circleRadialPoint r x-p) f) =ᵐ[μ]
        (circleCauchyAtRadius T R r f:AddCircle T → ℂ) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR)] with r hr hr0
    exact (coeFn_circleCauchyAtRadius_eq_translated_evaluation hR
      (by rw [abs_of_pos hr0]; exact ne_of_lt hr) p f).symm
  have hId := ae_forall_limit_eq_of_Lp_tendsto (tendsto_circleCauchyAtRadius_minus hR f) hRep
  filter_upwards [hId] with x hx
  intro v hOrd
  apply hx v
  have hPath : Tendsto (fun r:ℝ => p+circleRadialPoint r x) (𝓝[<] R)
      (𝓝[{z:ℂ | ‖z-p‖<R}] (p+circleRadialPoint R x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc:Continuous (fun r:ℝ => p+circleRadialPoint r x) := by
        simp only [circleRadialPoint]
        fun_prop
      exact (hc.tendsto R).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR)] with r hr hr0
      rw [add_sub_cancel_left,norm_circleRadialPoint,abs_of_pos hr0]
      exact hr
  exact hOrd.comp hPath

/-- Exact translated radial chart formula for every matrix entry of the
finite-circle Cauchy assembly. -/
theorem coeFn_matrixCircleCauchyAtRadius_eq_translated_rhEvaluation
    {R r:ℝ} (hR:0<R) (hr:|r|≠R) (p:ℂ) (f:MatrixCircleL2 (Fin 2) T) (i j:Fin 2) :
    matrixCircleCauchyAtRadius (Fin 2) T R r f i j =ᵐ[μ] fun x =>
      rhCircleCauchyEvaluationCLM T R (p+circleRadialPoint r x-p) f i j := by
  simpa only [matrixCircleCauchyAtRadius_apply,rhCircleCauchyEvaluationCLM_apply] using
    coeFn_circleCauchyAtRadius_eq_translated_evaluation hR hr p (f i j)

/-- Matrix ordinary exterior traces coincide with the actual entrywise
positive L² circle trace, outside one common angular null set. -/
theorem rhCircleCauchyPlus_ae_eq_ordinary_exterior_trace
    {R:ℝ} (hR:0<R) (p:ℂ) (f:MatrixCircleL2 (Fin 2) T) :
    ∀ᵐ x ∂μ, ∀ V:RHMatrix,
      Tendsto (fun z:ℂ => rhCircleCauchyEvaluationCLM T R (z-p) f)
        (𝓝[{z:ℂ | R<‖z-p‖}] (p+circleRadialPoint R x)) (𝓝 V) →
      V=(fun i j => matrixCircleCauchyPlus (Fin 2) T f i j x) := by
  have hEntries : ∀ᵐ x ∂μ, ∀ i j:Fin 2, ∀ v:ℂ,
      Tendsto (fun z:ℂ => circleCauchyEvaluationCLM T R (z-p) (f i j))
        (𝓝[{z:ℂ | R<‖z-p‖}] (p+circleRadialPoint R x)) (𝓝 v) →
      v=circleCauchyPlus T (f i j) x := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact circleCauchyPlus_ae_eq_ordinary_exterior_trace hR p (f i j)
  filter_upwards [hEntries] with x hx
  intro V hV
  ext i j
  have hEntry := ((rhEntryCLM i j).continuous.tendsto V).comp hV
  change Tendsto (fun z:ℂ => circleCauchyEvaluationCLM T R (z-p) (f i j))
    (𝓝[{z:ℂ | R<‖z-p‖}] (p+circleRadialPoint R x)) (𝓝 (V i j)) at hEntry
  exact hx i j (V i j) hEntry

/-- Matrix ordinary interior traces coincide with the actual entrywise
negative L² circle trace, outside one common angular null set. -/
theorem rhCircleCauchyMinus_ae_eq_ordinary_interior_trace
    {R:ℝ} (hR:0<R) (p:ℂ) (f:MatrixCircleL2 (Fin 2) T) :
    ∀ᵐ x ∂μ, ∀ V:RHMatrix,
      Tendsto (fun z:ℂ => rhCircleCauchyEvaluationCLM T R (z-p) f)
        (𝓝[{z:ℂ | ‖z-p‖<R}] (p+circleRadialPoint R x)) (𝓝 V) →
      V=(fun i j => matrixCircleCauchyMinus (Fin 2) T f i j x) := by
  have hEntries : ∀ᵐ x ∂μ, ∀ i j:Fin 2, ∀ v:ℂ,
      Tendsto (fun z:ℂ => circleCauchyEvaluationCLM T R (z-p) (f i j))
        (𝓝[{z:ℂ | ‖z-p‖<R}] (p+circleRadialPoint R x)) (𝓝 v) →
      v=circleCauchyMinus T (f i j) x := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact circleCauchyMinus_ae_eq_ordinary_interior_trace hR p (f i j)
  filter_upwards [hEntries] with x hx
  intro V hV
  ext i j
  have hEntry := ((rhEntryCLM i j).continuous.tendsto V).comp hV
  change Tendsto (fun z:ℂ => circleCauchyEvaluationCLM T R (z-p) (f i j))
    (𝓝[{z:ℂ | ‖z-p‖<R}] (p+circleRadialPoint R x)) (𝓝 (V i j)) at hEntry
  exact hx i j (V i j) hEntry

end
end PainleveOrthogonalSymplectic
