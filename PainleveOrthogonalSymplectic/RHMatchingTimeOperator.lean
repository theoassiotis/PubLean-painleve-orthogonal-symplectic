module

public import PainleveOrthogonalSymplectic.RHMatchingIntegerCircle
public import PainleveOrthogonalSymplectic.RHSmallNorm
public import PainleveOrthogonalSymplectic.RHMatrixReflection
import all PainleveOrthogonalSymplectic.CircleCauchy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-! Norm differentiation of the actual matrix-circle multiplication operator.
Uniform representative remainders are transported to L∞ and to the Cauchy operator. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

/-- Uniform entrywise essential bounds control the matrix L∞ norm. -/
theorem norm_matrixCircleLInf_le_of_ae_bound {Δ : MatrixCircleLInf (Fin 2) T}
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, ∀ᵐ t : AddCircle T ∂AddCircle.haarAddCircle, ‖Δ i j t‖ ≤ K) : ‖Δ‖ ≤ K := by
  apply (pi_norm_le_iff_of_nonneg hK).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hK).mpr
  intro j
  simpa using Lp.norm_le_of_ae_bound hK (h i j)

/-- A common uniform remainder for the genuine angular representatives proves
real-time differentiation in matrix L∞, rather than merely pointwise differentiation. -/
theorem hasDerivAt_matrixCircleLInf_of_uniform_remainder
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ i j,
      ∀ᵐ t : AddCircle T ∂AddCircle.haarAddCircle,
        ‖Δ y i j t - Δ x i j t - (y - x) • Δ' i j t‖ ≤ ε * |y - x|) :
    HasDerivAt Δ Δ' x := by
  apply HasDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h ε hε] with y hy
  rw [Real.norm_eq_abs]
  apply norm_matrixCircleLInf_le_of_ae_bound (by positivity)
  intro i j
  filter_upwards [hy i j, Lp.coeFn_sub (Δ y i j - Δ x i j) ((y - x) • Δ' i j),
    Lp.coeFn_sub (Δ y i j) (Δ x i j), Lp.coeFn_smul (y - x) (Δ' i j)]
      with t ht hsub hdiff hsmul
  simpa only [Pi.sub_apply, Pi.smul_apply, hsub, hdiff, hsmul] using ht

/-- A uniform quadratic Taylor bound is a concrete sufficient condition for
operator differentiation at a positive time. -/
theorem hasDerivAt_matrixCircleLInf_of_uniform_quadratic
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ᶠ y in 𝓝 x, ∀ i j,
      ∀ᵐ t : AddCircle T ∂AddCircle.haarAddCircle,
        ‖Δ y i j t - Δ x i j t - (y - x) • Δ' i j t‖ ≤ C * |y - x| ^ 2) :
    HasDerivAt Δ Δ' x := by
  apply hasDerivAt_matrixCircleLInf_of_uniform_remainder
  intro ε hε
  have hn : ∀ᶠ y in 𝓝 x, |y - x| < ε / (C + 1) := by
    have hc : ContinuousAt (fun y : ℝ => |y - x|) x := by fun_prop
    exact hc.eventually (Iio_mem_nhds (by simpa using div_pos hε (by positivity : 0 < C + 1)))
  filter_upwards [h, hn] with y hy hyn i j
  filter_upwards [hy i j] with t ht
  refine ht.trans ?_
  have hm : C * |y - x| ≤ ε := by
    have hh := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hyn
    nlinarith [abs_nonneg (y - x)]
  nlinarith [abs_nonneg (y - x)]

theorem matrixCircleRightJump_add_jump (Δ Γ : MatrixCircleLInf (Fin 2) T) :
    matrixCircleRightJump (Δ + Γ) = matrixCircleRightJump Δ + matrixCircleRightJump Γ := by
  apply ContinuousLinearMap.ext
  intro f
  funext i j
  apply Lp.ext
  filter_upwards [coeFn_matrixCircleRightJump (Δ + Γ) f i j,
    coeFn_matrixCircleRightJump Δ f i j, coeFn_matrixCircleRightJump Γ f i j,
    Lp.coeFn_add (matrixCircleRightJump Δ f i j) (matrixCircleRightJump Γ f i j),
    ae_all_iff.mpr (fun k : Fin 2 => Lp.coeFn_add (Δ k j) (Γ k j))]
      with t hs hΔ hΓ hadd harg
  change ((matrixCircleRightJump (Δ + Γ) f i j : AddCircle T → ℂ) t) =
    (((matrixCircleRightJump Δ f i j + matrixCircleRightJump Γ f i j) : CircleL2 T) : AddCircle T → ℂ) t
  rw [hadd, hs]
  simp only [Pi.add_apply] at harg ⊢
  rw [hΔ, hΓ]
  simp_rw [harg, mul_add]
  rw [Finset.sum_add_distrib]

theorem matrixCircleRightJump_smul_jump (c : ℂ) (Δ : MatrixCircleLInf (Fin 2) T) :
    matrixCircleRightJump (c • Δ) = c • matrixCircleRightJump Δ := by
  apply ContinuousLinearMap.ext
  intro f
  funext i j
  apply Lp.ext
  filter_upwards [coeFn_matrixCircleRightJump (c • Δ) f i j,
    coeFn_matrixCircleRightJump Δ f i j, Lp.coeFn_smul c (matrixCircleRightJump Δ f i j),
    ae_all_iff.mpr (fun k : Fin 2 => Lp.coeFn_smul c (Δ k j))]
      with t hs hΔ hsmul harg
  change ((matrixCircleRightJump (c • Δ) f i j : AddCircle T → ℂ) t) =
    ((c • matrixCircleRightJump Δ f i j : CircleL2 T) : AddCircle T → ℂ) t
  rw [hsmul, hs]
  simp only [Pi.smul_apply, smul_eq_mul] at harg ⊢
  rw [hΔ]
  simp_rw [harg]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The actual right-jump operator is a bounded complex-linear function of
its L∞ matrix multiplier. Its norm bound retains the matrix dimension 2. -/
def matrixCircleRightJumpCLM : MatrixCircleLInf (Fin 2) T →L[ℂ]
    (MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) :=
  ({ toFun := matrixCircleRightJump
     map_add' := matrixCircleRightJump_add_jump
     map_smul' := matrixCircleRightJump_smul_jump } : MatrixCircleLInf (Fin 2) T →ₗ[ℂ]
      (MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T)).mkContinuous 2
        (fun Δ => by simpa using norm_matrixCircleRightJump_le Δ)

@[simp] theorem matrixCircleRightJumpCLM_apply (Δ : MatrixCircleLInf (Fin 2) T) :
    matrixCircleRightJumpCLM Δ = matrixCircleRightJump Δ := rfl

theorem norm_matrixCircleRightJumpCLM_le :
    ‖matrixCircleRightJumpCLM (T := T)‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Time differentiation of the actual circle multiplication operator in
operator norm follows from differentiation of the jump in L∞. -/
theorem hasDerivAt_matrixCircleRightJump
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) :
    HasDerivAt (fun y => matrixCircleRightJump (Δ y)) (matrixCircleRightJump Δ') x := by
  exact (matrixCircleRightJumpCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hΔ

/-- The genuine Cauchy-minus perturbation is bounded linear in the jump. -/
def matrixCircleSmallNormOperatorCLM : MatrixCircleLInf (Fin 2) T →L[ℂ]
    (MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) :=
  ((ContinuousLinearMap.compL ℂ _ _ _) (matrixCircleCauchyMinus (Fin 2) T)).comp
    matrixCircleRightJumpCLM

@[simp] theorem matrixCircleSmallNormOperatorCLM_apply (Δ : MatrixCircleLInf (Fin 2) T) :
    matrixCircleSmallNormOperatorCLM Δ = matrixCircleSmallNormOperator Δ := by
  simp only [matrixCircleSmallNormOperatorCLM, ContinuousLinearMap.comp_apply,
    matrixCircleRightJumpCLM_apply, ContinuousLinearMap.compL_apply, matrixCircleSmallNormOperator]

theorem hasDerivAt_matrixCircleSmallNormOperator
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) :
    HasDerivAt (fun y => matrixCircleSmallNormOperator (Δ y))
      (matrixCircleSmallNormOperator Δ') x :=
  (matrixCircleSmallNormOperatorCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hΔ

/-- Restrict the genuine complex Cauchy operator to real scalars, retaining
its action and its norm, for real-time differentiated resolvent equations. -/
def matrixCircleRealSmallNormOperator (Δ : MatrixCircleLInf (Fin 2) T) :
    MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T :=
  (matrixCircleSmallNormOperator Δ).restrictScalars ℝ

@[simp] theorem matrixCircleRealSmallNormOperator_apply (Δ : MatrixCircleLInf (Fin 2) T)
    (f : MatrixCircleL2 (Fin 2) T) :
    matrixCircleRealSmallNormOperator Δ f =
      matrixCircleCauchyMinus (Fin 2) T (matrixCircleRightJump Δ f) := by
  simp only [matrixCircleRealSmallNormOperator, ContinuousLinearMap.coe_restrictScalars',
    matrixCircleSmallNormOperator, ContinuousLinearMap.comp_apply]

theorem norm_matrixCircleRealSmallNormOperator_le (Δ : MatrixCircleLInf (Fin 2) T) :
    ‖matrixCircleRealSmallNormOperator Δ‖ ≤ 2 * ‖Δ‖ := by
  rw [matrixCircleRealSmallNormOperator, ContinuousLinearMap.norm_restrictScalars]
  simpa using norm_matrixCircleSmallNormOperator_le Δ

theorem hasDerivAt_matrixCircleRealSmallNormOperator
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) :
    HasDerivAt (fun y => matrixCircleRealSmallNormOperator (Δ y))
      (matrixCircleRealSmallNormOperator Δ') x := by
  let L : (MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) →L[ℝ]
      (MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T) :=
    ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ
  exact L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_matrixCircleSmallNormOperator hΔ)

/-- The canonical normalized circle error, specified by the actual Cauchy
operator and the constant identity in matrix L². -/
def matrixCircleTimeError (Δ : MatrixCircleLInf (Fin 2) T) : MatrixCircleL2 (Fin 2) T :=
  smallNormSolution (matrixCircleRealSmallNormOperator Δ)
    (matrixCircleRealSmallNormOperator Δ (matrixCircleIdentity (Fin 2) T))

theorem matrixCircleTimeError_equation (Δ : MatrixCircleLInf (Fin 2) T)
    (hΔ : 2 * ‖Δ‖ < 1) :
    matrixCircleTimeError Δ = matrixCircleCauchyMinus (Fin 2) T
      (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError Δ)) := by
  have hs : ‖matrixCircleRealSmallNormOperator Δ‖ < 1 :=
    (norm_matrixCircleRealSmallNormOperator_le Δ).trans_lt hΔ
  have he := smallNormSolution_eq (matrixCircleRealSmallNormOperator Δ) hs
    (matrixCircleRealSmallNormOperator Δ (matrixCircleIdentity (Fin 2) T))
  simpa only [matrixCircleTimeError, map_add, matrixCircleRealSmallNormOperator_apply] using he

/-- The canonical error is the unique ordinary L² solution, including both
strong radial traces and the exact clockwise jump. -/
theorem rhCircleError_matrixCircleTimeError {R : ℝ} (hR : 0 < R)
    (Δ : MatrixCircleLInf (Fin 2) T) (hΔ : 2 * ‖Δ‖ < 1) :
    rhCircleError R Δ (matrixCircleTimeError Δ) := by
  have he := matrixCircleTimeError_equation Δ hΔ
  exact ⟨he, matrixCircleSmallNorm_boundaryJump Δ he,
    matrixCircleSmallNorm_boundaryLimits hR Δ he⟩

/-- The exact real-time differentiated circle equation. The forcing is
C₋((I+u)Δ'), with the same actual clockwise Cauchy projection. -/
theorem hasDerivAt_matrixCircleTimeError
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) (hsmall : 2 * ‖Δ x‖ < 1) :
    HasDerivAt (fun y => matrixCircleTimeError (Δ y))
      (smallNormSolution (matrixCircleRealSmallNormOperator (Δ x))
        (matrixCircleRealSmallNormOperator Δ'
          (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x)))) x := by
  have hT := hasDerivAt_matrixCircleRealSmallNormOperator hΔ
  have hb := hT.clm_apply (hasDerivAt_const x (matrixCircleIdentity (Fin 2) T))
  have hs : ‖matrixCircleRealSmallNormOperator (Δ x)‖ < 1 :=
    (norm_matrixCircleRealSmallNormOperator_le _).trans_lt hsmall
  have he := hasDerivAt_smallNormSolution hT hb hs
  simpa only [matrixCircleTimeError, map_zero, add_zero, map_add] using he

/-- A checked consumer of the uniform pointwise second-order remainder:
it differentiates the genuine circle error in the L² norm. -/
theorem hasDerivAt_matrixCircleTimeError_of_uniform_quadratic
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x C : ℝ}
    (hC : 0 ≤ C) (hsmall : 2 * ‖Δ x‖ < 1)
    (h : ∀ᶠ y in 𝓝 x, ∀ i j,
      ∀ᵐ t : AddCircle T ∂AddCircle.haarAddCircle,
        ‖Δ y i j t - Δ x i j t - (y - x) • Δ' i j t‖ ≤ C * |y - x| ^ 2) :
    HasDerivAt (fun y => matrixCircleTimeError (Δ y))
      (smallNormSolution (matrixCircleRealSmallNormOperator (Δ x))
        (matrixCircleRealSmallNormOperator Δ'
          (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x)))) x :=
  hasDerivAt_matrixCircleTimeError (hasDerivAt_matrixCircleLInf_of_uniform_quadratic hC h) hsmall

/-- A uniform second time-jet bound gives a common quadratic remainder.
The estimate is valid on any convex positive-time window in applications. -/
theorem norm_timeTaylor_remainder_le_sq {f : ℝ → ℂ} {s : Set ℝ} {x y C : ℝ}
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) (hC : 0 ≤ C)
    (hf : ∀ v ∈ s, ContDiffAt ℝ ∞ f v)
    (hb : ∀ v ∈ s, ‖iteratedDeriv 2 f v‖ ≤ C) :
    ‖f y - f x - (y - x) • deriv f x‖ ≤ C * |y - x| ^ 2 := by
  let S := segment ℝ x y
  have hS : S ⊆ s := hs.segment_subset hx hy
  have hd (v : ℝ) (hv : v ∈ S) : HasDerivAt (deriv f) (iteratedDeriv 2 f v) v := by
    have hh := ((hf v (hS hv)).derivWithin (m := 1) (by simp)).differentiableAt (by norm_num)
    simpa only [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hh.hasDerivAt
  have hdiff (v : ℝ) (hv : v ∈ S) : ‖deriv f v - deriv f x‖ ≤ C * |v - x| := by
    simpa only [Real.norm_eq_abs] using
      (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw => (hd w hw).hasDerivWithinAt) (fun w hw => hb w (hS hw))
        (left_mem_segment ℝ x y) hv
  let g : ℝ → ℂ := fun v => f v - f x - (v - x) • deriv f x
  have hg (v : ℝ) (hv : v ∈ S) : HasDerivAt g (deriv f v - deriv f x) v := by
    have h := (((hf v (hS hv)).differentiableAt (by simp)).hasDerivAt.sub_const (f x)).fun_sub
      (((hasDerivAt_id v).sub_const x).smul_const (deriv f x))
    simpa only [g, Pi.sub_apply, id_eq, one_smul] using h
  have hbound (v : ℝ) (hv : v ∈ S) : ‖deriv f v - deriv f x‖ ≤ C * |y - x| :=
    (hdiff v hv).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using norm_sub_le_of_mem_segment hv) hC)
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (hg v hv).hasDerivWithinAt) hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [g, sub_self, zero_smul, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using h

/-- Every genuine cutoff matching entry is smooth at every positive time.
No angular regularity or analyticity of the fixed prefactor is needed here. -/
theorem contDiffAt_relativeCircleJump_time_entry (A : ℂ → RHMatrix) (a R : ℝ)
    (t : AddCircle T) (i j : Fin 2) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun y => relativeCircleJump A a y R t i j) x := by
  let z := circleRadialPoint R t
  by_cases hz : z ∈ Metric.ball 0 1 ∩ Complex.slitPlane
  · have hF : ContDiffAt ℝ ∞ (fun y : ℝ => rhOriginCauchy a y z) x :=
      (contDiffOn_rhOriginCauchy_time a hz.2).contDiffAt (Ioi_mem_nhds hx)
    have hp : ContDiffAt ℝ ∞ (fun y : ℝ => Complex.exp (z⁻¹ * (y : ℂ))) x :=
      ((contDiffAt_const (c := z⁻¹)).mul Complex.ofRealCLM.contDiff.contDiffAt).cexp
    have hm : ContDiffAt ℝ ∞ (fun y : ℝ => Complex.exp (-z⁻¹ * (y : ℂ))) x :=
      ((contDiffAt_const (c := -z⁻¹)).mul Complex.ofRealCLM.contDiff.contDiffAt).cexp
    have hcore (k l : Fin 2) : ContDiffAt ℝ ∞ (fun y : ℝ =>
        rhMatchingCore (rhOriginCauchy a 0 z) (rhOriginCauchy a y z) ((y : ℂ) / z) k l) x := by
      fin_cases k <;> fin_cases l
      · convert hp using 1
        funext y
        simp [rhMatchingCore, div_eq_mul_inv, mul_comm]
      · convert (hF.mul hm).sub ((contDiffAt_const (c := rhOriginCauchy a 0 z)).mul hp) using 1
        funext y
        simp [rhMatchingCore, div_eq_mul_inv, mul_comm, neg_mul]
      · convert (contDiffAt_const (c := (0 : ℂ))) using 1
        funext y
        simp [rhMatchingCore]
      · convert hm using 1
        funext y
        simp [rhMatchingCore, div_eq_mul_inv, mul_comm, neg_mul]
    have he : (fun y => relativeCircleJump A a y R t i j) = fun y =>
        ((A z * rhMatchingCore (rhOriginCauchy a 0 z) (rhOriginCauchy a y z) ((y : ℂ) / z) *
          (A z).adjugate) i j - (1 : RHMatrix) i j) := by
      funext y
      simp only [relativeCircleJump, z, ite_eq_left hz, Matrix.sub_apply]
      rw [rhLocalTheta_jump_eq_conj a y (Complex.slitPlane_ne_zero hz.2)]
    rw [he]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h00 := hcore 0 0
    have h01 := hcore 0 1
    have h10 := hcore 1 0
    have h11 := hcore 1 1
    fin_cases i <;> fin_cases j <;> fun_prop
  · have he : (fun y => relativeCircleJump A a y R t i j) = fun _ => (0 : ℂ) := by
      funext y
      simp only [relativeCircleJump, z, ite_eq_right hz, Matrix.zero_apply]
    rw [he]
    exact contDiffAt_const

private theorem iteratedDeriv_rhEntry {f : ℝ → RHMatrix} {x : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (i j : Fin 2) :
    iteratedDeriv k (fun y => f y i j) x = (iteratedDeriv k f x) i j := by
  let L : RHMatrix →L[ℝ] ℂ := (rhEntryCLM i j).restrictScalars ℝ
  change iteratedDeriv k (L ∘ f) x = L (iteratedDeriv k f x)
  simp only [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hf le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- The checked uniform time-jet estimates on the slit circle transport
entrywise to the genuine cutoff representatives, including zero on the cut. -/
theorem exists_norm_iteratedDeriv_relativeCircleJump_entry_le {a R : ℝ}
    {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R)
    (hA : ContinuousOn A (Metric.sphere 0 R)) (k : ℕ) (hk : 0 < k) :
    ∃ C > (0 : ℝ), ∀ t : AddCircle T, ∀ i j : Fin 2,
      ∀ x ∈ Ioc (0 : ℝ) (min R (Real.exp (-1))),
        ‖iteratedDeriv k (fun y => relativeCircleJump A a y R t i j) x‖ ≤ C * rho a k x := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_rhLocalTheta_matchingJump_le ha hR hA k
  refine ⟨C, hC, fun t i j x hx => ?_⟩
  let z := circleRadialPoint R t
  by_cases hz : z ∈ Metric.ball 0 1 ∩ Complex.slitPlane
  · let Q : ℝ → RHMatrix := fun y => rhQuotient (rhLocalTheta A a y z) (rhLocalTheta A a 0 z)
    have he (i j : Fin 2) : (fun y => relativeCircleJump A a y R t i j) =
        fun y => -(1 : RHMatrix) i j + Q y i j := by
      funext y
      simp only [relativeCircleJump, z, ite_eq_left hz, Matrix.sub_apply, Q]
      ring
    have hq (i j : Fin 2) : ContDiffAt ℝ ∞ (fun y => Q y i j) x := by
      have hf := contDiffAt_relativeCircleJump_time_entry A a R t i j hx.1
      rw [he i j] at hf
      have h := hf.add (contDiffAt_const (c := (1 : RHMatrix) i j))
      convert h using 1
      funext y
      ring
    have heQ : Q = fun y =>
        Q y 0 0 • (Matrix.single 0 0 (1 : ℂ) : RHMatrix) +
        Q y 0 1 • (Matrix.single 0 1 (1 : ℂ) : RHMatrix) +
        Q y 1 0 • (Matrix.single 1 0 (1 : ℂ) : RHMatrix) +
        Q y 1 1 • (Matrix.single 1 1 (1 : ℂ) : RHMatrix) := by
      funext y
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hfs : ContDiffAt ℝ ∞ Q x := by
      rw [heQ]
      exact ((((hq 0 0).smul_const _).add ((hq 0 1).smul_const _)).add
        ((hq 1 0).smul_const _)).add ((hq 1 1).smul_const _)
    have hf : ContDiffAt ℝ k Q x := hfs.of_le (by simp)
    rw [he i j, iteratedDeriv_const_add hk, iteratedDeriv_rhEntry hf]
    have hs : z ∈ Metric.sphere (0 : ℂ) R := by
      simp only [Metric.mem_sphere, dist_zero_right, z, norm_circleRadialPoint, abs_of_pos hR]
    exact (norm_rhEntry_le (iteratedDeriv k Q x) i j).trans (hBound z hs hz.2 x hx)
  · have he : (fun y => relativeCircleJump A a y R t i j) = fun _ => (0 : ℂ) := by
      funext y
      simp only [relativeCircleJump, z, ite_eq_right hz, Matrix.zero_apply]
    rw [he, iteratedDeriv_const]
    simp only [hk.ne', ite_false, norm_zero]
    exact mul_nonneg hC.le (rho_nonneg a k hx.1.le)

/-- The paper's jet majorants are continuous at every positive time. -/
theorem continuousAt_matchingRho (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (rho a k) x := by
  have hp := Real.continuousAt_rpow_const x (a + 1 - (k : ℝ)) (Or.inl hx.ne')
  have hl := Real.continuousAt_log hx.ne'
  unfold rho
  split_ifs
  · exact continuousAt_const.add (hp.mul hl.abs)
  · exact continuousAt_const.add (hp.mul continuousAt_const)

/-- The actual second-jet estimate yields a uniform Taylor remainder on a
compact neighborhood of each positive time inside the small-time window. -/
theorem exists_uniform_timeTaylor_relativeCircleJump {a R x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hA : ContinuousOn A (Metric.sphere 0 R))
    (hx : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1)))) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      Metric.ball x δ ⊆ Ioo 0 (min R (Real.exp (-1))) ∧
      ∀ y ∈ Metric.ball x δ, ∀ t : AddCircle T, ∀ i j : Fin 2,
        ‖relativeCircleJump A a y R t i j - relativeCircleJump A a x R t i j -
          (y - x) • deriv (fun v => relativeCircleJump A a v R t i j) x‖ ≤ C * |y - x| ^ 2 := by
  obtain ⟨B, hB, hBound⟩ := exists_norm_iteratedDeriv_relativeCircleJump_entry_le
    (T := T) ha hR hA 2 (by norm_num)
  have hρ := continuousAt_matchingRho a 2 hx.1
  have hNear : Ioo 0 (min R (Real.exp (-1))) ∩ {v : ℝ | rho a 2 v < rho a 2 x + 1} ∈ 𝓝 x :=
    inter_mem (isOpen_Ioo.mem_nhds hx) (hρ (Iio_mem_nhds (by linarith)))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hNear
  have hwin {v : ℝ} (hv : v ∈ Metric.closedBall x (r / 2)) :
      v ∈ Ioo 0 (min R (Real.exp (-1))) ∧ rho a 2 v < rho a 2 x + 1 := by
    apply hsub
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt (by linarith))
  have hρ0 := rho_nonneg a 2 hx.1.le
  refine ⟨r / 2, B * (rho a 2 x + 1), by positivity, by positivity,
    fun v hv => (hwin (Metric.ball_subset_closedBall hv)).1, ?_⟩
  intro y hy t i j
  apply norm_timeTaylor_remainder_le_sq (convex_closedBall x (r / 2))
    (Metric.mem_closedBall_self (by positivity)) (Metric.ball_subset_closedBall hy) (by positivity)
  · intro v hv
    exact contDiffAt_relativeCircleJump_time_entry A a R t i j (hwin hv).1.1
  · intro v hv
    exact (hBound t i j v ⟨(hwin hv).1.1, (hwin hv).1.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (hwin hv).2.le hB.le)

/-- Actual matching representatives and their first time-jet representative
satisfy the required L∞ derivative: the uniform remainder is proved from the
checked second time-jet bound and is not a premise. -/
theorem hasDerivAt_matchingCircleLInf {a R x : ℝ} {A : ℂ → RHMatrix}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hR : 0 < R) (hA : ContinuousOn A (Metric.sphere 0 R))
    (hx : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))))
    (hRep : ∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
      (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a y R t i j)
    (hRep' : ∀ i j, (Δ' i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => deriv (fun y => relativeCircleJump A a y R t i j) x) :
    HasDerivAt Δ Δ' x := by
  obtain ⟨δ, C, hδ, hC, hwin, hTaylor⟩ := exists_uniform_timeTaylor_relativeCircleJump (T := T) ha hR hA hx
  apply hasDerivAt_matrixCircleLInf_of_uniform_quadratic hC.le
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy i j
  have hxR : x ∈ Ioc (0 : ℝ) R := ⟨hx.1, hx.2.le.trans (min_le_left _ _)⟩
  have hyR : y ∈ Ioc (0 : ℝ) R := ⟨(hwin hy).1, (hwin hy).2.le.trans (min_le_left _ _)⟩
  filter_upwards [hRep y hyR i j, hRep x hxR i j, hRep' i j] with t hyRep hxRep hDRep
  rw [hyRep, hxRep, hDRep]
  exact hTaylor y hy t i j

/-- Differentiation of the actual matching circle error, with the uniform
operator-norm step supplied by the checked time jets of the Cauchy factor. -/
theorem hasDerivAt_matchingCircleTimeError {a R x : ℝ} {A : ℂ → RHMatrix}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hR : 0 < R) (hA : ContinuousOn A (Metric.sphere 0 R))
    (hx : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1)))) (hsmall : 2 * ‖Δ x‖ < 1)
    (hRep : ∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
      (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a y R t i j)
    (hRep' : ∀ i j, (Δ' i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => deriv (fun y => relativeCircleJump A a y R t i j) x) :
    HasDerivAt (fun y => matrixCircleTimeError (Δ y))
      (smallNormSolution (matrixCircleRealSmallNormOperator (Δ x))
        (matrixCircleRealSmallNormOperator Δ'
          (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x)))) x :=
  hasDerivAt_matrixCircleTimeError (hasDerivAt_matchingCircleLInf ha hR hA hx hRep hRep') hsmall

private theorem aestronglyMeasurable_matchingTimeDerivative {a R x : ℝ}
    {A : ℂ → RHMatrix} {Δ : ℝ → MatrixCircleLInf (Fin 2) T}
    (hx : x ∈ Ioo (0 : ℝ) R)
    (hRep : ∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
      (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a y R t i j) (i j : Fin 2) :
    AEStronglyMeasurable (fun t : AddCircle T =>
      deriv (fun y => relativeCircleJump A a y R t i j) x) AddCircle.haarAddCircle := by
  let q := min x (R - x)
  have hq : 0 < q := lt_min hx.1 (by linarith [hx.2])
  let h (n : ℕ) : ℝ := q / ((n + 2 : ℕ) : ℝ)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hl (n : ℕ) : h n < q := by
    apply div_lt_self hq
    exact_mod_cast (by omega : 1 < n + 2)
  have hy (n : ℕ) : x + h n ∈ Ioc (0 : ℝ) R := by
    constructor
    · linarith [hp n, hx.1]
    · have hm : q ≤ R - x := min_le_right _ _
      linarith [hl n]
  have hN : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have ht : Tendsto h atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall hp⟩
    simpa only [h, div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hN).const_mul q
  have hm (y : ℝ) (hy : y ∈ Ioc 0 R) :
      AEStronglyMeasurable (fun t : AddCircle T => relativeCircleJump A a y R t i j)
        AddCircle.haarAddCircle :=
    (Lp.aestronglyMeasurable (Δ y i j)).congr (hRep y hy i j)
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n t => (h n)⁻¹ •
      (relativeCircleJump A a (x + h n) R t i j - relativeCircleJump A a x R t i j))
  · intro n
    exact ((hm _ (hy n)).sub (hm x ⟨hx.1, hx.2.le⟩ )).const_smul ((h n)⁻¹)
  · apply ae_of_all
    intro t
    have hf := ((contDiffAt_relativeCircleJump_time_entry A a R t i j hx.1).differentiableAt
      (by simp)).hasDerivAt
    simpa only [Function.comp_def] using hf.tendsto_slope_zero_right.comp ht

/-- The first time jet has an actual matrix L∞ representative. Therefore
any L∞ lift of the matching jump is differentiable in norm throughout the
positive small-time interval, with the checked first-jet majorant. -/
theorem exists_hasDerivAt_matchingCircleLInf {a R : ℝ} {A : ℂ → RHMatrix}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} (ha : -1 < a) (hR : 0 < R)
    (hA : ContinuousOn A (Metric.sphere 0 R))
    (hRep : ∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
      (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a y R t i j) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))),
      ∃ Δ' : MatrixCircleLInf (Fin 2) T,
        (∀ i j, (Δ' i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => deriv (fun y => relativeCircleJump A a y R t i j) x) ∧
        HasDerivAt Δ Δ' x ∧ ‖Δ'‖ ≤ C * rho a 1 x := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_relativeCircleJump_entry_le
    (T := T) ha hR hA 1 (by norm_num)
  refine ⟨C, hC, fun x hx => ?_⟩
  have hxR : x ∈ Ioo (0 : ℝ) R := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  let d (i j : Fin 2) (t : AddCircle T) := deriv (fun y => relativeCircleJump A a y R t i j) x
  have hm (i j : Fin 2) : MemLp (d i j) ∞ AddCircle.haarAddCircle := by
    apply MemLp.of_bound (aestronglyMeasurable_matchingTimeDerivative hxR hRep i j)
      (C * rho a 1 x)
    exact ae_of_all _ fun t => by
      simpa only [d, iteratedDeriv_one] using hBound t i j x ⟨hx.1, hx.2.le⟩
  let Δ' : MatrixCircleLInf (Fin 2) T := fun i j => (hm i j).toLp (d i j)
  have hRep' : ∀ i j, (Δ' i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] d i j :=
    fun i j => (hm i j).coeFn_toLp
  refine ⟨Δ', hRep', hasDerivAt_matchingCircleLInf ha hR hA hx hRep hRep', ?_⟩
  apply norm_matrixCircleLInf_le_of_ae_bound (mul_nonneg hC.le (rho_nonneg a 1 hx.1.le))
  intro i j
  filter_upwards [hRep' i j] with t ht
  rw [ht]
  simpa only [d, iteratedDeriv_one] using hBound t i j x ⟨hx.1, hx.2.le⟩

/-- An actual differentiable matrix L∞ matching-jump family exists. Both its
zero-time size and first positive-time derivative retain the checked rates. -/
theorem exists_matchingCircleTimeFamily {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hAdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1) :
    ∃ (Δ : ℝ → MatrixCircleLInf (Fin 2) T) (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      (∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
        (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => relativeCircleJump A a y R t i j) ∧
      (∀ y ∈ Ioc (0 : ℝ) R, ‖Δ y‖ ≤ C₀ * matchingRate a y) ∧
      ∀ x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))),
        HasDerivAt Δ (deriv Δ x) x ∧ ‖deriv Δ x‖ ≤ C₁ * rho a 1 x := by
  obtain ⟨C₀, hC₀, hBound⟩ := exists_norm_rhLocalTheta_matchingJump_le ha hR hR₁ hA hAdet
  have hLift (y : Ioc (0 : ℝ) R) : ∃ d : MatrixCircleLInf (Fin 2) T,
      ‖d‖ ≤ C₀ * matchingRate a y ∧ ∀ i j,
        (d i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => relativeCircleJump A a y R t i j := by
    have hy₀ : 0 < (y : ℝ) := y.2.1
    have hrate : 0 ≤ matchingRate a y := by unfold matchingRate; split_ifs <;> positivity
    exact exists_relativeCircleJump_LInf (T := T) (K := C₀ * matchingRate a y)
      ha hy₀.le hR (mul_nonneg hC₀.le hrate) hA
      (fun z hz hslit => hBound z hz hslit y y.2)
  choose F hNorm hRep using hLift
  let Δ (y : ℝ) : MatrixCircleLInf (Fin 2) T := if hy : y ∈ Ioc 0 R then F ⟨y, hy⟩ else 0
  have hΔRep : ∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
      (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a y R t i j := by
    intro y hy i j
    simpa only [Δ, dite_eq_left hy] using hRep ⟨y, hy⟩ i j
  have hsub : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro z hz
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hz]
  obtain ⟨C₁, hC₁, hD⟩ := exists_hasDerivAt_matchingCircleLInf ha hR (hA.continuousOn.mono hsub) hΔRep
  refine ⟨Δ, C₀, C₁, hC₀, hC₁, hΔRep, ?_, fun x hx => ?_⟩
  · intro y hy
    simpa only [Δ, dite_eq_left hy] using hNorm ⟨y, hy⟩
  · obtain ⟨D, _, hDeriv, hNormD⟩ := hD x hx
    exact ⟨by simpa only [hDeriv.deriv] using hDeriv, by simpa only [hDeriv.deriv] using hNormD⟩

/-- The actual small-time circle error has a real L² derivative satisfying
the differentiated singular-integral equation. This is a Section 3 operator
step; no coefficient asymptotics or Painlevé endpoint statement is asserted. -/
theorem exists_matchingCircleTimeErrorFamily {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hAdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1) :
    ∃ Δ : ℝ → MatrixCircleLInf (Fin 2) T,
      (∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
        (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => relativeCircleJump A a y R t i j) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ),
        rhCircleError R (Δ x) (matrixCircleTimeError (Δ x)) ∧
        HasDerivAt (fun y => matrixCircleTimeError (Δ y))
          (smallNormSolution (matrixCircleRealSmallNormOperator (Δ x))
            (matrixCircleRealSmallNormOperator (deriv Δ x)
              (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x)))) x := by
  obtain ⟨Δ, C₀, C₁, hC₀, _, hRep, hNorm, hD⟩ := exists_matchingCircleTimeFamily (T := T) ha hR hR₁ hA hAdet
  have hT : Tendsto (fun x => C₀ * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul C₀
  have hcap : 0 < min R (Real.exp (-1)) := lt_min hR (Real.exp_pos _)
  refine ⟨Δ, hRep, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hcap),
    hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx hxc hsmall
  have hx' : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))) := ⟨hx, hxc⟩
  have hxR : x ∈ Ioc (0 : ℝ) R := ⟨hx, hxc.le.trans (min_le_left _ _)⟩
  have hs : 2 * ‖Δ x‖ < 1 := by linarith [hNorm x hxR]
  exact ⟨rhCircleError_matrixCircleTimeError hR _ hs, hasDerivAt_matrixCircleTimeError (hD x hx').1 hs⟩

/-- The derivative satisfies the differentiated genuine singular-integral
equation, with the jump derivative in the forcing term. -/
theorem matrixCircleTimeError_derivative_equation
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) (hsmall : 2 * ‖Δ x‖ < 1) :
    deriv (fun y => matrixCircleTimeError (Δ y)) x = matrixCircleCauchyMinus (Fin 2) T
      (matrixCircleRightJump Δ' (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x)) +
        matrixCircleRightJump (Δ x) (deriv (fun y => matrixCircleTimeError (Δ y)) x)) := by
  have hd := (hasDerivAt_matrixCircleTimeError hΔ hsmall).deriv
  rw [hd]
  have hs : ‖matrixCircleRealSmallNormOperator (Δ x)‖ < 1 :=
    (norm_matrixCircleRealSmallNormOperator_le _).trans_lt hsmall
  have he := smallNormSolution_eq (matrixCircleRealSmallNormOperator (Δ x)) hs
    (matrixCircleRealSmallNormOperator Δ' (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x)))
  simpa only [matrixCircleRealSmallNormOperator_apply, map_add] using he

/-- The differentiated L² error estimate retains the actual first jump-jet
norm and the small-norm denominator. -/
theorem norm_deriv_matrixCircleTimeError_le
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) (hsmall : 2 * ‖Δ x‖ < 1) :
    ‖deriv (fun y => matrixCircleTimeError (Δ y)) x‖ ≤
      (2 * ‖Δ'‖ * (‖matrixCircleIdentity (Fin 2) T‖ + ‖matrixCircleTimeError (Δ x)‖)) /
        (1 - 2 * ‖Δ x‖) := by
  rw [(hasDerivAt_matrixCircleTimeError hΔ hsmall).deriv]
  have hT := norm_matrixCircleRealSmallNormOperator_le (Δ x)
  have hs : ‖matrixCircleRealSmallNormOperator (Δ x)‖ < 1 := hT.trans_lt hsmall
  refine (norm_smallNormSolution_le _ hs _).trans ?_
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (by linarith : 0 < 1 - 2 * ‖Δ x‖)
    (sub_le_sub_left hT 1)).trans
  apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ 1 - 2 * ‖Δ x‖)
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (norm_matrixCircleRealSmallNormOperator_le Δ') (norm_add_le _ _)
      (norm_nonneg _) (by positivity)))

/-- All admissible real Bessel shapes, including integer orders, supply an
actual differentiated small-time circle-error family without caller-supplied
jump derivatives or determinant assumptions. -/
theorem exists_besselMatchingCircleTimeErrorFamily {a R : ℝ}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) :
    ∃ (A : ℂ → RHMatrix) (Δ : ℝ → MatrixCircleLInf (Fin 2) T),
      AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball 0 1, (A z).det = 1) ∧
      EqOn (besselThetaModel a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ Complex.slitPlane) ∧
      (∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
        (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => besselModelCircleJump A a y R t i j) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ),
        rhCircleError R (Δ x) (matrixCircleTimeError (Δ x)) ∧
        HasDerivAt (fun y => matrixCircleTimeError (Δ y))
          (smallNormSolution (matrixCircleRealSmallNormOperator (Δ x))
            (matrixCircleRealSmallNormOperator (deriv Δ x)
              (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x)))) x := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  obtain ⟨Δ, hRep, hError⟩ := exists_matchingCircleTimeErrorFamily (T := T) ha hR hR₁ hA hdet
  refine ⟨A, Δ, hA, hdet, he, ?_, hError⟩
  intro y hy i j
  have hEq : besselModelCircleJump (T := T) A a y R = relativeCircleJump A a y R := by
    funext t
    simp only [besselModelCircleJump, relativeCircleJump]
    split_ifs with hz
    · rw [he hz]
    · rfl
  simpa only [hEq] using hRep y hy i j

end PainleveOrthogonalSymplectic
end
