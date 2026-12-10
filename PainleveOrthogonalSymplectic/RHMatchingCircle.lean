module

public import PainleveOrthogonalSymplectic.RHMatchingBounds
public import PainleveOrthogonalSymplectic.CircleCauchyInfinity

/-! The actual noninteger jump in (40) as an essentially bounded circle
multiplier. The negative cut point is assigned the identity jump. -/

open Filter MeasureTheory Set
open scoped Classical Topology ENNReal Matrix Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem norm_rhEntry_le (A : RHMatrix) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  let v : Fin 2 → ℂ := Pi.single j 1
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases h : k = j <;> simp [v, h]
  have he : (A *ᵥ v) i = A i j := by
    exact congrFun (Matrix.mulVec_single_one A j) i
  calc
    ‖A i j‖ = ‖(A *ᵥ v) i‖ := congrArg norm he.symm
    _ ≤ ‖A *ᵥ v‖ := norm_le_pi_norm _ _
    _ ≤ ‖A‖ * ‖v‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg _) hv

private theorem continuousOn_rhMatchingDifference {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    ContinuousOn (fun ξ => rhQuotient (rhLocalTheta A a x ξ) (rhLocalTheta A a 0 ξ) - 1)
      (Metric.ball 0 1 ∩ Complex.slitPlane) := by
  have hF := (analyticOnNhd_rhOriginCauchy ha hx).continuousOn.mono
    (inter_subset_right : Metric.ball (0 : ℂ) 1 ∩ Complex.slitPlane ⊆ Complex.slitPlane)
  have hF₀ := (analyticOnNhd_rhOriginCauchy ha le_rfl).continuousOn.mono
    (inter_subset_right : Metric.ball (0 : ℂ) 1 ∩ Complex.slitPlane ⊆ Complex.slitPlane)
  have hW : ContinuousOn (fun z : ℂ => (x : ℂ) / z) (Metric.ball 0 1 ∩ Complex.slitPlane) :=
    continuousOn_const.div continuousOn_id (fun _ hz => Complex.slitPlane_ne_zero hz.2)
  have hp := Complex.continuous_exp.comp_continuousOn hW
  have hm := Complex.continuous_exp.comp_continuousOn hW.neg
  have hC : ContinuousOn (fun z : ℂ => rhMatchingCore (rhOriginCauchy a 0 z)
      (rhOriginCauchy a x z) ((x : ℂ) / z)) (Metric.ball 0 1 ∩ Complex.slitPlane) := by
    simp only [rhMatchingCore_eq_basis]
    exact ((hp.smul continuousOn_const).add (((hF.mul hm).sub (hF₀.mul hp)).smul
      continuousOn_const)).add (hm.smul continuousOn_const)
  have hAc := hA.continuousOn.mono (inter_subset_left : Metric.ball 0 1 ∩ Complex.slitPlane ⊆ _)
  have hAdj := continuous_id.matrix_adjugate.comp_continuousOn hAc
  apply (((hAc.mul hC).mul hAdj).sub (continuousOn_const (c := (1 : RHMatrix)))).congr
  intro z hz
  exact congrArg (fun Q : RHMatrix => Q - 1)
    (rhLocalTheta_jump_eq_conj a x (Complex.slitPlane_ne_zero hz.2))

/-- The perturbation `J_R - I` on the circle, with zero value on the excluded cut. -/
def relativeCircleJump {T : ℝ} (A : ℂ → RHMatrix) (a x R : ℝ) (t : AddCircle T) : RHMatrix :=
  let z := circleRadialPoint R t
  if z ∈ Metric.ball 0 1 ∩ Complex.slitPlane then
    rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z) - 1 else 0

private theorem measurable_relativeCircleJump {T : ℝ} {A : ℂ → RHMatrix} {a x R : ℝ}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    Measurable (relativeCircleJump (T := T) A a x R) := by
  let U : Set ℂ := Metric.ball 0 1 ∩ Complex.slitPlane
  have hU : MeasurableSet U := (Metric.isOpen_ball.inter Complex.isOpen_slitPlane).measurableSet
  have hJ := (continuousOn_rhMatchingDifference ha hx hA).measurable_piecewise
    (continuousOn_const (c := (0 : RHMatrix))) hU
  exact hJ.comp (continuous_circleRadialPoint R).measurable

theorem exists_relativeCircleJump_LInf {T : ℝ} [Fact (0 < T)]
    {A : ℂ → RHMatrix} {a x R K : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    (hR : 0 < R) (hK : 0 ≤ K) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hBound : ∀ z ∈ Metric.sphere (0 : ℂ) R, z ∈ Complex.slitPlane →
      ‖rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z) - 1‖ ≤ K) :
    ∃ Δ : MatrixCircleLInf (Fin 2) T, ‖Δ‖ ≤ K ∧ ∀ i j,
      (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] fun t => relativeCircleJump A a x R t i j := by
  let μ := @AddCircle.haarAddCircle T _
  have hM := measurable_relativeCircleJump (T := T) (R := R) ha hx hA
  have hN (t : AddCircle T) : ‖relativeCircleJump A a x R t‖ ≤ K := by
    unfold relativeCircleJump
    dsimp only
    split_ifs with h
    · have ht : circleRadialPoint R t ∈ Metric.sphere (0 : ℂ) R := by
        rw [Metric.mem_sphere, dist_zero_right, norm_circleRadialPoint, abs_of_pos hR]
      exact hBound _ ht h.2
    · simpa using hK
  let F (i j : Fin 2) (t : AddCircle T) := relativeCircleJump A a x R t i j
  have hF (i j : Fin 2) : MemLp (F i j) ∞ μ := by
    have hE : Continuous (fun V : RHMatrix => V i j) := by fun_prop
    exact MemLp.of_bound (hE.measurable.comp hM).aestronglyMeasurable K
      (ae_of_all _ fun t => (norm_rhEntry_le _ _ _).trans (hN t))
  let Δ : MatrixCircleLInf (Fin 2) T := fun i j => (hF i j).toLp (F i j)
  refine ⟨Δ, ?_, fun i j => (hF i j).coeFn_toLp⟩
  apply (pi_norm_le_iff_of_nonneg hK).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hK).mpr
  intro j
  have hb : ∀ᵐ (t : AddCircle T) ∂μ, ‖Δ i j t‖ ≤ K := by
    filter_upwards [(hF i j).coeFn_toLp] with t ht
    rw [show Δ i j t = F i j t from ht]
    exact (norm_rhEntry_le _ _ _).trans (hN t)
  simpa using Lp.norm_le_of_ae_bound hK hb

/-- Equations (40), (43), and the circle small-norm equation for the actual
noninteger Bessel parametrices at sufficiently small positive time. -/
theorem existsUnique_nonintegerBesselCircleSmallNorm {T : ℝ} [Fact (0 < T)]
    {a R : ℝ} (ha : -1 < a) (hSin : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0)
    (hR : 0 < R) (hR₁ : R < 1) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball 0 1, (A z).det = 1) ∧
      EqOn (besselThetaNoninteger a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ Complex.slitPlane) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Δ : MatrixCircleLInf (Fin 2) T,
        (∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => relativeCircleJump A a x R t i j) ∧
        (2 : ℝ) * ‖Δ‖ < 1 ∧
        ∃! u : MatrixCircleL2 (Fin 2) T,
          u = matrixCircleCauchyMinus (Fin 2) T
            (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u)) := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaNoninteger_eq_rhLocalTheta ha hSin
  obtain ⟨C, hC, hBound⟩ := exists_norm_rhLocalTheta_matchingJump_le ha hR hR₁ hA hdet
  have ha₀ : a ≠ 0 := by
    intro h
    apply hSin
    simp [h]
  let q := min 1 (a + 1)
  have hq : 0 < q := lt_min zero_lt_one (by linarith)
  have hT : Tendsto (fun x : ℝ => C * x ^ q) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto
    simpa only [Real.zero_rpow hq.ne', mul_zero] using
      (h.const_mul C).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  refine ⟨A, hA, hdet, he, ?_⟩
  have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < R :=
    nhdsWithin_le_nhds (Iio_mem_nhds hR)
  filter_upwards [self_mem_nhdsWithin, hnear,
    hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx hxR hsmall
  have hx₀ : 0 < x := hx
  have hx' : x ∈ Ioc 0 R := ⟨hx₀, hxR.le⟩
  obtain ⟨Δ, hΔ, hAe⟩ := exists_relativeCircleJump_LInf (T := T) ha hx₀.le hR
    (mul_nonneg hC.le (Real.rpow_nonneg hx₀.le _)) hA (by
      intro z hz hslit
      simpa only [ite_eq_right ha₀, q] using hBound z hz hslit x hx')
  have hSmall : (2 : ℝ) * ‖Δ‖ < 1 := by
    change C * x ^ q < 1 / 2 at hsmall
    linarith
  refine ⟨Δ, hAe, hSmall, existsUnique_matrixCircleSmallNormSolution Δ ?_⟩
  simpa using hSmall

end
end PainleveOrthogonalSymplectic
