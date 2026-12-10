module

public import PainleveOrthogonalSymplectic.RHFiniteSegmentInteractions
public import PainleveOrthogonalSymplectic.RHCircleSpectralEvaluation
public import PainleveOrthogonalSymplectic.RHFiniteErrorEstimates
import all PainleveOrthogonalSymplectic.RHUnitCircleError
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Off-contour evaluation for the finite Jacobi error contour. The sum of
the actual circle and segment Cauchy integrals is a bounded linear evaluation
of the jump density, including at the endpoint zero used in (167). -/

open Filter MeasureTheory Set Complex
open scoped Topology ENNReal Matrix Matrix.Norms.Operator ContDiff

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

open private norm_rhMatrix_le_twice from PainleveOrthogonalSymplectic.RHUnitCircleError

private abbrev ν (L : ℝ) := rhPositiveRayMeasure.restrict (Iic L)

private theorem eval_measure_eq (L : ℝ) : ν L = volume.restrict (Ioc 0 L) :=
  finiteSegmentMeasure_eq L

private instance (L : ℝ) : IsFiniteMeasure (ν L) := by
  rw [eval_measure_eq]
  exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private def finiteSegmentEvaluationKernel (outward : Bool) (u z : ℂ) (s : ℝ) : ℂ :=
  (if outward then 1 else -1) * (((2*(Real.pi:ℂ)*I)⁻¹ * u) / (u*(s:ℂ)-z))

private theorem memLp_finiteSegmentEvaluationKernel {L δ : ℝ} (hδ : 0 < δ)
    (outward : Bool) {u z : ℂ} (hSep : ∀ s ∈ Ioc 0 L, δ ≤ ‖u*(s:ℂ)-z‖) :
    MemLp (fun s => (starRingEnd ℂ) (finiteSegmentEvaluationKernel outward u z s)) 2 (ν L) := by
  have hMeas : Measurable (finiteSegmentEvaluationKernel outward u z) :=
    measurable_const.mul (measurable_const.div
      ((Complex.continuous_ofReal.measurable.const_mul u).sub_const z))
  refine MemLp.of_bound (Complex.continuous_conj.measurable.comp hMeas).aestronglyMeasurable
    (‖(2*(Real.pi:ℂ)*I)⁻¹ * u‖ / δ) ?_
  rw [eval_measure_eq]
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 L) measurableSet_Ioc] with s hs
  rw [Complex.norm_conj, finiteSegmentEvaluationKernel, norm_mul, norm_div]
  have hSign : ‖(if outward then 1 else -1 : ℂ)‖ = 1 := by split <;> simp
  rw [hSign, one_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hSep s hs)

/-- The exact off-contour evaluation for a translated finite segment, whose
test point is specified relative to the segment's initial endpoint. -/
@[no_expose] def finiteSegmentCauchyEvaluationCLM {L δ : ℝ} (hδ : 0 < δ)
    (outward : Bool) {u z : ℂ} (hSep : ∀ s ∈ Ioc 0 L, δ ≤ ‖u*(s:ℂ)-z‖) :
    FiniteSegmentL2 L →L[ℂ] ℂ :=
  innerSL ℂ ((memLp_finiteSegmentEvaluationKernel hδ outward hSep).toLp _)

theorem finiteSegmentCauchyEvaluationCLM_apply {L δ : ℝ} (hδ : 0 < δ)
    (outward : Bool) {u z : ℂ} (hSep : ∀ s ∈ Ioc 0 L, δ ≤ ‖u*(s:ℂ)-z‖)
    (f : FiniteSegmentL2 L) :
    finiteSegmentCauchyEvaluationCLM hδ outward hSep f =
      finiteSegmentCauchyIntegral L outward u f z := by
  unfold finiteSegmentCauchyEvaluationCLM finiteSegmentCauchyIntegral
  rw [innerSL_apply_apply, L2.inner_def]
  trans ∫ s, finiteSegmentEvaluationKernel outward u z s * f s ∂(ν L)
  · apply integral_congr_ae
    filter_upwards [(memLp_finiteSegmentEvaluationKernel hδ outward hSep).coeFn_toLp] with s hs
    rw [RCLike.inner_apply, hs, Complex.conj_conj, mul_comm]
  · have h := congrArg (fun μ : Measure ℝ =>
      ∫ s, finiteSegmentEvaluationKernel outward u z s * (f : ℝ → ℂ) s ∂μ) (eval_measure_eq L)
    rw [h]
    simp only [finiteSegmentEvaluationKernel, mul_assoc, integral_const_mul]

private def rhMatrixEvaluationLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] ℂ) : (Fin 2 → Fin 2 → E) →ₗ[ℂ] RHMatrix where
  toFun f i j := A (f i j)
  map_add' f g := by funext i j; exact map_add A (f i j) (g i j)
  map_smul' c f := by funext i j; exact map_smul A c (f i j)

/-- Entrywise evaluation with values in the genuine matrix operator norm. -/
@[no_expose] def rhMatrixEvaluationCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] ℂ) : (Fin 2 → Fin 2 → E) →L[ℂ] RHMatrix :=
  (rhMatrixEvaluationLinear A).mkContinuous (2 * ‖A‖) fun f => by
    refine (norm_rhMatrix_le_twice (B := ‖A‖ * ‖f‖) (by positivity) ?_).trans_eq (by ring)
    intro i j
    exact (A.le_opNorm (f i j)).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) (norm_nonneg _))

theorem rhMatrixEvaluationCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] ℂ) (f : Fin 2 → Fin 2 → E) (i j : Fin 2) :
    rhMatrixEvaluationCLM A f i j = A (f i j) := by
  unfold rhMatrixEvaluationCLM rhMatrixEvaluationLinear
  rfl

variable {κ : Type*} [Fintype κ]

/-- The exact finite-contour Cauchy evaluation as a bounded linear map.
The two matching circles are centered at zero and one. Each segment has
the actual physical initial point, unit-speed direction and orientation. -/
def finiteErrorContourEvaluationCLM (r : ℝ) (L : κ → ℝ) (outward : κ → Bool)
    (p u : κ → ℂ) (z : ℂ) {δ : κ → ℝ}
    (hδ : ∀ j, 0 < δ j)
    (hSep : ∀ j, ∀ s ∈ Ioc 0 (L j), δ j ≤ ‖u j*(s:ℂ) - (z - p j)‖) :
    FiniteErrorContourL2 (Fin 2) κ L →L[ℂ] RHMatrix :=
  let F := ContinuousLinearMap.fst ℂ (TwoCircleL2 (Fin 2) (2*Real.pi))
    ((j : κ) → MatrixFiniteSegmentL2 (Fin 2) (L j))
  let S := ContinuousLinearMap.snd ℂ (TwoCircleL2 (Fin 2) (2*Real.pi))
    ((j : κ) → MatrixFiniteSegmentL2 (Fin 2) (L j))
  let G₀ := ContinuousLinearMap.fst ℂ (MatrixCircleL2 (Fin 2) (2*Real.pi))
    (MatrixCircleL2 (Fin 2) (2*Real.pi))
  let G₁ := ContinuousLinearMap.snd ℂ (MatrixCircleL2 (Fin 2) (2*Real.pi))
    (MatrixCircleL2 (Fin 2) (2*Real.pi))
  (rhCircleCauchyEvaluationCLM (2*Real.pi) r z).comp (G₀.comp F) +
    (rhCircleCauchyEvaluationCLM (2*Real.pi) r (z-1)).comp (G₁.comp F) +
    ∑ j, (rhMatrixEvaluationCLM (finiteSegmentCauchyEvaluationCLM (hδ j) (outward j)
      (hSep j))).comp ((ContinuousLinearMap.proj j).comp S)

theorem finiteErrorContourEvaluationCLM_apply (r : ℝ) (L : κ → ℝ) (outward : κ → Bool)
    (p u : κ → ℂ) (z : ℂ) {δ : κ → ℝ}
    (hδ : ∀ j, 0 < δ j)
    (hSep : ∀ j, ∀ s ∈ Ioc 0 (L j), δ j ≤ ‖u j*(s:ℂ) - (z - p j)‖)
    (f : FiniteErrorContourL2 (Fin 2) κ L) (i j : Fin 2) :
    finiteErrorContourEvaluationCLM r L outward p u z hδ hSep f i j =
      circleCauchyEvaluationCLM (2*Real.pi) r z (f.1.1 i j) +
      circleCauchyEvaluationCLM (2*Real.pi) r (z-1) (f.1.2 i j) +
      ∑ k, finiteSegmentCauchyIntegral (L k) (outward k) (u k) (f.2 k i j) (z - p k) := by
  simp [finiteErrorContourEvaluationCLM, Matrix.add_apply, sum_apply,
    Matrix.sum_apply, rhMatrixEvaluationCLM_apply, finiteSegmentCauchyEvaluationCLM_apply]

/-- If the actual finite error has the Cauchy representation, its minus
trace and jump density determine the exact small-norm solution. This
transfers the differentiated estimate to the actual zero evaluation. -/
theorem exists_finiteContourRHError_zero_rho_bounds_of_traces
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ℝ} {s : Set ℝ} {ε : ι → ℝ}
    (ha : -1 < a) (hs : IsOpen s) (ht : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hε : ∀ i, 0 ≤ ε i) (P : E →L[ℝ] E) (ev : E →L[ℝ] RHMatrix)
    (M : ι → ℝ → E →L[ℝ] E) (Δ U D : ι → ℝ → E) (R : ι → ℝ → RHMatrix)
    (hM : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (M i) x)
    (hΔ : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (Δ i) x)
    (hSmall : ∀ i, ∀ x ∈ s, ‖P.comp (M i x)‖ ≤ 1 / 2)
    (hMB : ∀ k : ℕ, ∃ A > 0, ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (M i) x‖ ≤ A * rho a k x)
    (hΔB : ∀ k : ℕ, ∃ B > 0, ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (Δ i) x‖ ≤ B * rho a k x * ε i)
    (hDensity : ∀ i, ∀ x ∈ s, D i x = Δ i x + M i x (U i x))
    (hTrace : ∀ i, ∀ x ∈ s, U i x = P (D i x))
    (hValue : ∀ i, ∀ x ∈ s, R i x = 1 + ev (D i x)) :
    (∀ i, ContDiffOn ℝ ∞ (R i) s) ∧
    ∀ k : ℕ, ∃ C > 0, ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => R i y - 1) x‖ ≤ C * rho a k x * ε i := by
  let Q (i : ι) (x : ℝ) := P.comp (M i x)
  let b (i : ι) (x : ℝ) := P (Δ i x)
  let u (i : ι) (x : ℝ) := smallNormSolution (Q i x) (b i x)
  let d (i : ι) (x : ℝ) := Δ i x + M i x (u i x)
  have hU (i : ι) (x : ℝ) (hx : x ∈ s) : U i x = u i x := by
    apply smallNormSolution_unique (Q i x) ((hSmall i x hx).trans_lt (by norm_num)) (b i x)
    calc
      U i x = P (D i x) := hTrace i x hx
      _ = P (Δ i x + M i x (U i x)) := congrArg P (hDensity i x hx)
      _ = b i x + Q i x (U i x) := map_add P _ _
  have hR (i : ι) : EqOn (fun x => 1 + ev (d i x)) (R i) s := by
    intro x hx
    rw [hValue i x hx, hDensity i x hx, hU i x hx]
  constructor
  · intro i
    apply ContDiffOn.congr ?_ (hR i).symm
    intro x hx
    let P' := ContinuousLinearMap.compL ℝ E E E P
    have hQ : ContDiffAt ℝ ∞ (Q i) x := P'.contDiff.contDiffAt.comp x (hM i x hx)
    have hb : ContDiffAt ℝ ∞ (b i) x := P.contDiff.contDiffAt.comp x (hΔ i x hx)
    have hu : ContDiffAt ℝ ∞ (u i) x :=
      contDiffAt_smallNormSolution hQ hb ((hSmall i x hx).trans_lt (by norm_num))
    have hd : ContDiffAt ℝ ∞ (d i) x := (hΔ i x hx).add ((hM i x hx).clm_apply hu)
    exact (contDiffAt_const.add (ev.contDiff.contDiffAt.comp x hd)).contDiffWithinAt
  · intro k
    obtain ⟨C, hC, hB⟩ :=
      (exists_finiteContourRHError_rho_bounds ha ht hε P ev M Δ hM hΔ hSmall hMB hΔB).2.2 k
    refine ⟨C, hC, fun i x hx => ?_⟩
    have hEq : (fun y => R i y - 1) =ᶠ[𝓝 x] fun y => ev (d i y) := by
      filter_upwards [hs.mem_nhds hx] with y hy
      rw [← hR i hy]
      simp
    rw [hEq.iteratedDeriv_eq k]
    exact hB i x hx

end PainleveOrthogonalSymplectic
