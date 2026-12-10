module

public import PainleveOrthogonalSymplectic.RHCircleFredholm
public import PainleveOrthogonalSymplectic.RHMatchingAngular
import all PainleveOrthogonalSymplectic.RHMatchingAngular
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Fixed continuous matrix weights send scalar continuous circle data to
actual matrix `L∞` symbols. -/
open Complex Filter MeasureTheory Set
open scoped Topology ENNReal Matrix Matrix.Norms.Operator
open private circleRadialPoint_injective circleRadialPoint_eq_neg_of_not_slit
  from PainleveOrthogonalSymplectic.RHMatchingAngular
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {T : ℝ} [Fact (0<T)]
local notation "μC" => (@AddCircle.haarAddCircle T _)
local notation "E" => C(AddCircle T,ℂ)

/-- Real-linear multiplication by a fixed continuous matrix weight, in the
actual normalized-Haar `L∞` symbol space. -/
def matrixCircleWeightedSymbolCLM (W : C(AddCircle T,RHMatrix)) :
    E →L[ℝ] MatrixCircleLInf (Fin 2) T :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousMap.toLp ∞ μC ℝ).comp
      (ContinuousLinearMap.mul ℝ E (rhCircleSymbol W i j))

/-- Each symbol entry is literally the scalar data times the prescribed weight. -/
theorem coeFn_matrixCircleWeightedSymbolCLM (W : C(AddCircle T,RHMatrix)) (f : E)
    (i j : Fin 2) :
    matrixCircleWeightedSymbolCLM W f i j =ᵐ[μC] fun t => f t*W t i j := by
  change ContinuousMap.toLp ∞ μC ℝ (rhCircleSymbol W i j*f) =ᵐ[μC] _
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := ∞) μC (rhCircleSymbol W i j*f)] with t ht
  rw [ht]
  change W t i j*f t=f t*W t i j
  exact mul_comm _ _

/-- A positive-radius matching circle lies in the principal slit plane
almost everywhere; the excluded angular point is a null singleton. -/
theorem ae_circleRadialPoint_mem_slitPlane {R : ℝ} (hR : 0<R) :
    ∀ᵐ t : AddCircle T ∂μC, circleRadialPoint R t∈Complex.slitPlane := by
  have hsingle : Set.Subsingleton {t : AddCircle T | circleRadialPoint R t∉Complex.slitPlane} := by
    intro s hs t ht
    apply circleRadialPoint_injective (Fact.out : 0<T).ne' hR.ne'
    rw [circleRadialPoint_eq_neg_of_not_slit hR hs,circleRadialPoint_eq_neg_of_not_slit hR ht]
  haveI : NullSingletonClass μC := by
    constructor
    intro t
    have hv : (volume : Measure (AddCircle T)) {t}=0 := by
      rw [← Metric.closedBall_zero]
      simp only [AddCircle.volume_closedBall,mul_zero,min_eq_right (Fact.out : 0<T).le,ENNReal.ofReal_zero]
    rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (ENNReal.ofReal_pos.mpr (Fact.out : 0<T)).ne'
  rw [ae_iff]
  exact hsingle.measure_zero _

/-- Continuous conjugated matrix-unit weight on a circle inside any disk
where the analytic prefactor is continuous. No determinant premise is needed. -/
def matchingCircleConjugatedMatrixUnit {R ρ : ℝ} (hR : 0≤R) (hRρ : R<ρ)
    (A : ℂ → RHMatrix) (hA : ContinuousOn A (Metric.ball (0:ℂ) ρ)) (i j : Fin 2) :
    C(AddCircle T,RHMatrix) where
  toFun t := A (circleRadialPoint R t)*Matrix.single i j 1*(A (circleRadialPoint R t)).adjugate
  continuous_toFun := by
    have hAc : Continuous (fun t : AddCircle T => A (circleRadialPoint R t)) :=
      hA.comp_continuous (continuous_circleRadialPoint R) (fun t => by
        simpa only [Metric.mem_ball,dist_zero_right,norm_circleRadialPoint,abs_of_nonneg hR] using hRρ)
    exact (hAc.mul continuous_const).mul hAc.matrix_adjugate

@[simp] theorem matchingCircleConjugatedMatrixUnit_apply {R ρ : ℝ} (hR : 0≤R) (hRρ : R<ρ)
    (A : ℂ → RHMatrix) (hA : ContinuousOn A (Metric.ball (0:ℂ) ρ)) (i j : Fin 2) (t : AddCircle T) :
    matchingCircleConjugatedMatrixUnit hR hRρ A hA i j t =
      A (circleRadialPoint R t)*Matrix.single i j 1*(A (circleRadialPoint R t)).adjugate := rfl

/-- The weighted-symbol map for a conjugated matrix unit has its exact physical representative. -/
theorem coeFn_weightedConjugatedMatrixUnit {R ρ : ℝ} (hR : 0≤R) (hRρ : R<ρ)
    (A : ℂ → RHMatrix) (hA : ContinuousOn A (Metric.ball (0:ℂ) ρ)) (i j : Fin 2) (f : E) (k l : Fin 2) :
    matrixCircleWeightedSymbolCLM (matchingCircleConjugatedMatrixUnit hR hRρ A hA i j) f k l =ᵐ[μC]
      fun t => f t*((A (circleRadialPoint R t)*Matrix.single i j (1:ℂ)*
        (A (circleRadialPoint R t)).adjugate : RHMatrix) k l) :=
  coeFn_matrixCircleWeightedSymbolCLM _ _ _ _

end PainleveOrthogonalSymplectic
