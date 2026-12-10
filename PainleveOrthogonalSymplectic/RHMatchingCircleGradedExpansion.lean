import PainleveOrthogonalSymplectic.RHMatchingScalarGraded
import PainleveOrthogonalSymplectic.RHMatchingWeightedCircleSymbol
import PainleveOrthogonalSymplectic.RHOriginMassExponentialIntegralSeries
import PainleveOrthogonalSymplectic.RHOriginMassSeries

/-! Lift the continuous origin-mass expansion to the physical clockwise
matching jump on the fixed circle, preserving its `L∞` representatives. -/

open Complex Filter MeasureTheory Set
open scoped Classical Matrix Matrix.Norms.Operator Topology

noncomputable section
namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]
local notation "E" => C(AddCircle T,ℂ)
local notation "μ" => (@AddCircle.haarAddCircle T _)

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

omit [Fact (0 < T)] in
private theorem matchingCirclePoint_ne_zero {R : ℝ} (hR : 0 < R) (t : AddCircle T) :
    circleRadialPoint R t ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_circleRadialPoint,abs_of_pos hR]; exact hR)

private def matchingCircleInversePoint {R : ℝ} (hR : 0 < R) : E :=
  ⟨fun t => (circleRadialPoint R t)⁻¹,
    (continuous_circleRadialPoint R).inv₀ (matchingCirclePoint_ne_zero hR)⟩

private def matchingCircleMassScaleMap {R : ℝ} (hR : 0 < R) : E :=
  ⟨fun t => rhOriginMatchingMassScale (circleRadialPoint R t), by
    have hP := continuous_circleRadialPoint (T := T) R
    exact (((Complex.continuous_exp.comp hP.neg).div_const _).neg).div₀ hP
      (matchingCirclePoint_ne_zero hR)⟩

/-- The exponential integral in the upper matching entry, viewed as
continuous data on the angular circle. -/
def matchingCircleMassIntegral (a : ℝ) (ha : -1 < a) {R : ℝ} (hR : 0 < R) (x : ℝ) : E :=
  if hx : 0 ≤ x then
    ⟨fun t => ∫ y in (0:ℝ)..x,
      Complex.exp ((y:ℂ)* (-(2 / circleRadialPoint R t))) * (rhOriginMassDifference a y : ℂ),
      (continuous_rhExpIntegral_real hx
        (((continuousOn_rhOriginMass_nonneg ha).sub continuousOn_const).mono
          Icc_subset_Ici_self)).comp
        (((continuous_const.div₀ (continuous_circleRadialPoint R)
          (matchingCirclePoint_ne_zero hR))).neg)⟩
  else 0

theorem matchingCircleMassIntegral_apply (a : ℝ) (ha : -1 < a) {R : ℝ} (hR : 0 < R)
    {x : ℝ} (hx : 0 ≤ x) (t : AddCircle T) :
    matchingCircleMassIntegral a ha hR x t =
      ∫ y in (0:ℝ)..x, Complex.exp ((y:ℂ)* (-(2 / circleRadialPoint R t))) *
        (rhOriginMassDifference a y : ℂ) := by
  rw [matchingCircleMassIntegral, dite_eq_left hx]
  rfl

private theorem matchingGradedProduct_at_zero
    {U V Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : U →L[ℝ] V →L[ℝ] Z) (c : ℕ → ℕ → U) (d : ℕ → ℕ → V) :
    matchingGradedProduct B c d 0 0 = B (c 0 0) (d 0 0) := by
  have hi : matchingGradedIndices 0 = {(0,0)} := by
    ext i
    rcases i with ⟨a,b⟩
    simp only [mem_matchingGradedIndices, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [matchingGradedProduct,hi,Finset.singleton_product_singleton,Finset.filter_singleton]
  simp [matchingIndexAdd]

private theorem matrix_single_diag_add :
    (Matrix.single 0 0 (1:ℂ) : RHMatrix) + Matrix.single 1 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem matchingCore_sub_one_eq_weights {a x R : ℝ}
    (ha : -1 < a) (hx : 0 < x) (hR : 0 < R) (hR₁ : R < 1)
    {A : ℂ → RHMatrix} (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1)
    (t : AddCircle T) (ht : circleRadialPoint R t ∈ Complex.slitPlane) :
    let z := circleRadialPoint R t
    let w := (x:ℂ) / z
    let U := rhOriginMatchingMassScale z *
      (Complex.exp (-w) * (rhOriginMassDifference a x : ℂ) +
        Complex.exp w * ((2/z) * matchingCircleMassIntegral a ha hR x t))
    let W (i j : Fin 2) := A z * Matrix.single i j 1 * (A z).adjugate
    rhMatchingExtension A a x z - 1 =
      (Complex.exp w-1) • W 0 0 + U • W 0 1 + (Complex.exp (-w)-1) • W 1 1 := by
  dsimp only
  let z := circleRadialPoint R t
  let w := (x:ℂ)/z
  have hz : z ∈ Metric.ball (0:ℂ) 1 := by
    simpa only [z,Metric.mem_ball,dist_zero_right,norm_circleRadialPoint,abs_of_pos hR] using hR₁
  rw [rhMatchingExtension_eq_slit ha hx.le hA ⟨hz,ht⟩,rhMatchingRelative,
    rhLocalTheta_jump_eq_conj a x (matchingCirclePoint_ne_zero hR t),rhMatchingCore_eq_basis]
  have hUpper : rhOriginCauchy a x z * Complex.exp (-w) -
       rhOriginCauchy a 0 z * Complex.exp w =
      rhOriginMatchingMassScale z *
        (Complex.exp (-w) * (rhOriginMassDifference a x : ℂ) +
          Complex.exp w * ((2/z) * matchingCircleMassIntegral a ha hR x t)) := by
    have hI : matchingCircleMassIntegral a ha hR x t =
        ∫ y in (0:ℝ)..x, Complex.exp (-(2/z)*(y:ℂ)) * (rhOriginMassDifference a y : ℂ) := by
      rw [matchingCircleMassIntegral_apply a ha hR hx.le]
      apply intervalIntegral.integral_congr
      intro y _
      change Complex.exp ((y:ℂ)*(-(2/z))) * _ = Complex.exp (-(2/z)*(y:ℂ)) * _
      rw [mul_comm (y:ℂ) (-(2/z))]
    have ht' : z ∈ Complex.slitPlane := ht
    have he := rhOriginMatchingUpperEntry_eq_massIntegral ha hx ht'
    rw [hI]
    unfold rhOriginMatchingUpperEntry at he
    rw [neg_div] at he
    rw [show w = (x:ℂ)/z from rfl, he]
    ring
  change A z * (Complex.exp w • Matrix.single 0 0 1 +
      (rhOriginCauchy a x z * Complex.exp (-w) - rhOriginCauchy a 0 z * Complex.exp w) •
        Matrix.single 0 1 1 + Complex.exp (-w) • Matrix.single 1 1 1) * (A z).adjugate - 1 = _
  rw [hUpper]
  have hOne : A z * Matrix.single 0 0 1 * (A z).adjugate +
      A z * Matrix.single 1 1 1 * (A z).adjugate = 1 := by
    rw [← add_mul,← mul_add,matrix_single_diag_add,mul_one,Matrix.mul_adjugate,hdet z hz,one_smul]
  rw (occs := .pos [1]) [← hOne]
  simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,sub_smul,one_smul]
  abel

/-- A uniform expansion of the actual integrated mass gives the graded
expansion of the genuine fixed-circle (L^\infty) perturbation. -/
theorem exists_actualMatchingJump_graded_of_massIntegral
    {a R δ : ℝ} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hδ : δ ∈ Ioo (0:ℝ) 1) (hδ₁ : δ ≤ 1/2) {A : ℂ → RHMatrix}
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1)
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[μ]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j)
    (hIntegral : ∃ c : ℕ → ℕ → E, c 0 0 = 0 ∧
      HasMatchingGradedExpansion (Ioc 0 δ) id (sigmaExpansionVariable a)
        (matchingCircleMassIntegral a ha hR) c) :
    ∃ c : ℕ → ℕ → MatrixCircleLInf (Fin 2) T, c 0 0 = 0 ∧
      HasMatchingGradedExpansion (Ioc 0 δ) id (sigmaExpansionVariable a) Δ c := by
  let W := Ioc (0:ℝ) δ
  let q := sigmaExpansionVariable a
  have hρ : ∀ x ∈ W, max |x| |q x| ≤ 1 :=
    fun x hx => sigmaExpansionVariable_radius_le_one ha hx.1 (hx.2.trans hδ.2.le)
  obtain ⟨ic,hi0,hi⟩ := hIntegral
  obtain ⟨u,v,hu,hMass⟩ := exists_rhOriginMassDifference_series a ha
  have hm := hasMatchingGradedExpansion_realMass (rhOriginMassDifference a) q u v hu hρ
    (fun n => by
      obtain ⟨K,hK,hB⟩ := hMass n
      exact ⟨K,hK.le,fun x hx => hB x ⟨hx.1,hx.2.trans hδ₁⟩⟩)
  let w := matchingCircleInversePoint (T := T) hR
  let L := (matchingContinuousConstCLM (X:=AddCircle T)).comp Complex.ofRealCLM
  let B := ContinuousLinearMap.mul ℝ E
  let scale := matchingCircleMassScaleMap (T := T) hR
  let twice := (2 : ℝ) • w
  have hp := hasMatchingGradedExpansion_continuousExp w q hδ.2.le
  have hn := hasMatchingGradedExpansion_continuousExp (-w) q hδ.2.le
  have hMinusOne := hasMatchingGradedExpansion_const W id q (-1:E)
  let U (x : ℝ) := scale * (matchingContinuousExp (-w) x * L (rhOriginMassDifference a x) +
      matchingContinuousExp w x * (twice * matchingCircleMassIntegral a ha hR x))
  have hU := ((hn.bilinear (hm.map L) B hρ).add (hp.bilinear (hi.map (B twice)) B hρ)).map (B scale)
  let P (i j : Fin 2) := matrixCircleWeightedSymbolCLM (T := T)
    (matchingCircleConjugatedMatrixUnit hR.le hR₁ A hA.continuousOn i j)
  let D (x : ℝ) := P 0 0 (matchingContinuousExp w x + (-1)) + P 0 1 (U x) +
    P 1 1 (matchingContinuousExp (-w) x + (-1))
  have hD := (((hp.add hMinusOne).map (P 0 0)).add (hU.map (P 0 1))).add
    ((hn.add hMinusOne).map (P 1 1))
  have hEq (x : ℝ) (hx : x ∈ W) : Δ x = D x := by
    funext k l
    apply Lp.ext
    have hleft := hRep x hx.1 k l
    have huAE := coeFn_matrixCircleWeightedSymbolCLM
      (matchingCircleConjugatedMatrixUnit hR.le hR₁ A hA.continuousOn 0 1) (U x) k l
    have hposAE := coeFn_matrixCircleWeightedSymbolCLM
      (matchingCircleConjugatedMatrixUnit hR.le hR₁ A hA.continuousOn 0 0)
      (matchingContinuousExp w x + (-1)) k l
    have hnegAE := coeFn_matrixCircleWeightedSymbolCLM
      (matchingCircleConjugatedMatrixUnit hR.le hR₁ A hA.continuousOn 1 1)
      (matchingContinuousExp (-w) x + (-1)) k l
    have hsumAE := Lp.coeFn_add (P 0 0 (matchingContinuousExp w x + (-1)) k l +
      P 0 1 (U x) k l) (P 1 1 (matchingContinuousExp (-w) x + (-1)) k l)
    have hsumAE' := Lp.coeFn_add (P 0 0 (matchingContinuousExp w x + (-1)) k l) (P 0 1 (U x) k l)
    filter_upwards [hleft,hposAE,huAE,hnegAE,hsumAE,hsumAE',ae_circleRadialPoint_mem_slitPlane (T:=T) hR]
      with t hLt hpT huT hnT hsum hsum' hslit
    change (Δ x k l : AddCircle T → ℂ) t =
      ((P 0 0 (matchingContinuousExp w x + (-1)) k l + P 0 1 (U x) k l) +
        P 1 1 (matchingContinuousExp (-w) x + (-1)) k l : _ ) t
    rw [hLt,hsum,Pi.add_apply,hsum',Pi.add_apply,hpT,huT,hnT]
    let z := circleRadialPoint R t
    have hUm : U x t = rhOriginMatchingMassScale z *
        (Complex.exp (-(x:ℂ)/z) * (rhOriginMassDifference a x : ℂ) +
          Complex.exp ((x:ℂ)/z) * ((2/z) * matchingCircleMassIntegral a ha hR x t)) := by
      simp [U, scale, matchingCircleMassScaleMap, L, matchingContinuousConstCLM_apply,
        twice, w, matchingCircleInversePoint, matchingContinuousExp, z, div_eq_mul_inv,
        Complex.real_smul, mul_neg, neg_mul]
      ring_nf
      simp
    rw [hUm]
    have hM := congrArg (fun M : RHMatrix => M k l) (matchingCore_sub_one_eq_weights
      ha hx.1 hR hR₁ hA hdet t hslit)
    simpa [matchingCircleConjugatedMatrixUnit_apply, matchingContinuousExp, w, matchingCircleInversePoint,
      z, div_eq_mul_inv, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_neg, neg_mul,
      sub_eq_add_neg] using hM
  have transfer (c : ℕ → ℕ → MatrixCircleLInf (Fin 2) T)
      (hc : HasMatchingGradedExpansion W id q D c) (h0 : c 0 0 = 0) :
      ∃ c : ℕ → ℕ → MatrixCircleLInf (Fin 2) T, c 0 0 = 0 ∧
        HasMatchingGradedExpansion W id q Δ c := by
    refine ⟨c,h0,fun n => ?_⟩
    obtain ⟨K,hK,hBound⟩ := hc n
    refine ⟨K,hK,fun x hx => ?_⟩
    rw [hEq x hx]
    exact hBound x hx
  refine transfer _ hD ?_
  simp [matchingGradedProduct_at_zero, hi0, matchingGradedConstant]

/-- The actual integrated mass has a common-coefficient expansion on
the entire angular circle. -/
theorem exists_matchingCircleMassIntegral_graded {a R : ℝ} (ha : -1 < a) (hR : 0 < R) :
    ∃ c : ℕ → ℕ → E, c 0 0 = 0 ∧
      HasMatchingGradedExpansion (Ioc 0 (1/2)) id (sigmaExpansionVariable a)
        (matchingCircleMassIntegral a ha hR) c := by
  let logCase : Bool := if isNonnegativeInteger a then true else false
  have hScale : rhOriginSeriesScale (a+1) logCase = sigmaExpansionVariable a := by
    funext x
    by_cases h : isNonnegativeInteger a
    · simp [logCase, rhOriginSeriesScale, sigmaExpansionVariable, h]
    · simp [logCase, rhOriginSeriesScale, sigmaExpansionVariable, h]
  have hNat (h : logCase = true) : ∃ q : ℕ, a+1 = (q:ℝ) := by
    have haInt : isNonnegativeInteger a := by
      by_contra hn
      simp [logCase, hn] at h
    obtain ⟨n,rfl⟩ := haInt
    exact ⟨n+1, (Nat.cast_succ n).symm⟩
  obtain ⟨u,v,_,hMass⟩ := exists_rhOriginMassDifference_series a ha
  have hm : ContinuousOn (rhOriginMassDifference a) (Icc 0 (1/2)) :=
    ((continuousOn_rhOriginMass_nonneg ha).sub continuousOn_const).mono Icc_subset_Ici_self
  obtain ⟨c,d,hc,hd,hI⟩ := exists_rhExpIntegral_mass_series (by linarith : 0 < a+1)
    (by norm_num : 0 < (1/2:ℝ)) (by norm_num) logCase hNat hm u v
    (fun n => by
      rw [hScale]
      obtain ⟨K,hK,hBound⟩ := hMass n
      exact ⟨K,hK.le,hBound⟩) (2/R)
  let zInv (t : AddCircle T) : ℂ := -(2 / circleRadialPoint R t)
  have hzInv : Continuous zInv :=
    (continuous_const.div₀ (continuous_circleRadialPoint R) (matchingCirclePoint_ne_zero hR)).neg
  have hNorm (t : AddCircle T) : ‖zInv t‖ ≤ 2/R := by
    simp [zInv, norm_circleRadialPoint, abs_of_pos hR]
  let A (k : ℕ) : E := ⟨fun t => c k (zInv t), (hc k).comp hzInv⟩
  let B (k : ℕ) : E := ⟨fun t => d k (zInv t), (hd k).comp hzInv⟩
  refine ⟨matchingGradedLinearCoefficients A (fun k => if k=0 then 0 else B (k-1)), by simp, ?_⟩
  apply hasMatchingGradedExpansion_shifted_mixed
  · exact fun x hx => sigmaExpansionVariable_radius_le_one ha hx.1 (hx.2.trans (by norm_num))
  · intro M
    obtain ⟨K,hK,hBound⟩ := hI M
    refine ⟨K,hK,fun x hx => ?_⟩
    have hx0 : 0 ≤ x := hx.1.le
    apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hK (pow_nonneg hx0 _))
      (by positivity))).2
    intro t
    have h := hBound x hx (zInv t) (hNorm t)
    rw [hScale] at h
    simpa [A, B, zInv, matchingCircleMassIntegral_apply a ha hR hx.1.le,
      Complex.real_smul, ContinuousMap.sum_apply, mul_add] using h

/-- Graded fixed-circle expansion of the actual matching defect in (56). -/
theorem exists_actualMatchingJump_graded {a R : ℝ} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    {A : ℂ → RHMatrix} (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1)
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[μ]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    ∃ c : ℕ → ℕ → MatrixCircleLInf (Fin 2) T, c 0 0 = 0 ∧
      HasMatchingGradedExpansion (Ioc 0 (1/2)) id (sigmaExpansionVariable a) Δ c :=
  exists_actualMatchingJump_graded_of_massIntegral ha hR hR₁ (by norm_num) le_rfl hA hdet Δ hRep
    (exists_matchingCircleMassIntegral_graded ha hR)

end PainleveOrthogonalSymplectic
