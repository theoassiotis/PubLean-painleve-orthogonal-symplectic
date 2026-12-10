import PainleveOrthogonalSymplectic.BesselSigmaEndpoint
import PainleveOrthogonalSymplectic.LaplaceMoment
import PainleveOrthogonalSymplectic.SigmaReconstruction
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Fundamental theorem at zero for the scaled logarithmic Laplace derivative.
It applies to every finite-rank Jacobi law in the full shape range, even when
its undamped first inverse moment is infinite. -/

open Filter MeasureTheory ProbabilityTheory Set SymplecticOrthogonal
open scoped Topology

namespace PainleveOrthogonalSymplectic

open private tendsto_laplaceLogSigma_zero_right_without_mean from PainleveOrthogonalSymplectic.BesselSigmaEndpoint
open private mem_interior_integrableExpSet_neg from PainleveOrthogonalSymplectic.LaplaceMoment
open private continuousOn_laplace_nonneg from PainleveOrthogonalSymplectic.SigmaReconstruction

noncomputable section

/-- The scaled log derivative has an integrable derivative up to zero. The
nonnegative part of the proof uses the tilted variance identity in Mathlib. -/
theorem laplaceLogSigma_integral_deriv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY₀ : 0 ≤ᵐ[μ] Y) {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable (deriv (laplaceLogSigma (laplace μ Y))) volume 0 z ∧
      (∫ u in (0 : ℝ)..z, deriv (laplaceLogSigma (laplace μ Y)) u) = laplaceLogSigma (laplace μ Y) z := by
  let L := laplace μ Y
  let F (u : ℝ) := Real.log (L u)
  let S := laplaceLogSigma L
  let H := S - F
  have hFcgf : F = cgf (fun ω => -Y ω) μ := by
    funext u
    simp only [F, L, laplace, cgf, mgf, mul_neg, neg_mul]
  have hL₀ : L 0 = 1 := by simp [L, laplace, measureReal_def]
  have hS₀ : S 0 = 0 := by simp [S, laplaceLogSigma]
  have hLpos (u : ℝ) (hu : 0 ≤ u) : 0 < L u := by
    rcases hu.eq_or_lt with heq | hpos
    · rw [← heq, hL₀]
      norm_num
    · exact (analyticAt_positiveLaplace hY hY₀ hpos).2
  have hFa (u : ℝ) (hu : 0 < u) : AnalyticAt ℝ F u :=
    (analyticAt_positiveLaplace hY hY₀ hu).1.log (hLpos u hu.le)
  have hSa (u : ℝ) (hu : 0 < u) : AnalyticAt ℝ S u :=
    analyticAt_laplaceLogSigma (analyticAt_positiveLaplace hY hY₀ hu).1 (hLpos u hu.le)
  have hFc : ContinuousOn F (Icc 0 z) :=
    ((continuousOn_laplace_nonneg hY hY₀).mono fun _ hu => hu.1).log
      (fun u hu => (hLpos u hu.1).ne')
  have hSc : ContinuousOn S (Icc 0 z) := by
    intro u hu
    rcases hu.1.eq_or_lt with heq | hpos
    · subst u
      have hRight : ContinuousWithinAt S (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hS₀]
        exact tendsto_laplaceLogSigma_zero_right_without_mean hY hY₀
      exact (continuousWithinAt_insert_self.mpr hRight).mono fun v hv => by
        rcases hv.1.eq_or_lt with he | hp
        · exact Or.inl he.symm
        · exact Or.inr hp
    · exact (hSa u hpos).continuousAt.continuousWithinAt
  have hH u (hu : 0 < u) : HasDerivAt H (deriv S u - deriv F u) u :=
    (hSa u hu).differentiableAt.hasDerivAt.sub (hFa u hu).differentiableAt.hasDerivAt
  have hHpos (u : ℝ) (hu : 0 < u) : 0 ≤ deriv S u - deriv F u := by
    have h2 : 0 ≤ iteratedDeriv 2 F u := by
      rw [hFcgf, iteratedDeriv_two_cgf_eq_integral (mem_interior_integrableExpSet_neg hY hY₀ hu)]
      refine div_nonneg ?_ ?_
      · exact integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
      · rw [← show L = mgf (fun ω => -Y ω) μ from by funext v; simp [L, laplace, mgf, mul_neg, neg_mul]]
        exact (hLpos u hu.le).le
    have hD : deriv S u = deriv F u + u * iteratedDeriv 2 F u := by
      have h := (hasDerivAt_id u).fun_mul ((hFa u hu).deriv.differentiableAt.hasDerivAt)
      rw [show S = (fun v => v * deriv F v) from rfl]
      simpa only [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, id_eq, one_mul] using h.deriv
    rw [hD, add_sub_cancel_left]
    exact mul_nonneg hu.le h2
  have hFI : IntervalIntegrable (deriv F) volume 0 z := by
    refine (laplace_reconstruct_from_sigma hY hY₀ hz).1.congr ?_
    rw [uIoc_of_le hz.le]
    intro u hu
    change (u * deriv F u) / u = _
    rw [mul_comm, mul_div_cancel_right₀ _ hu.1.ne']
  have hHI : IntervalIntegrable (fun u => deriv S u - deriv F u) volume 0 z :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg (hSc.sub hFc)
        (fun u hu => hH u hu.1) (fun u hu => hHpos u hu.1))
  have hI : IntervalIntegrable (deriv S) volume 0 z := by
    apply (hHI.add hFI).congr
    intro u _
    exact sub_add_cancel _ _
  exact ⟨hI, (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.le hSc
    (fun u hu => (hSa u hu.1).differentiableAt.hasDerivAt) hI).trans (by rw [hS₀, sub_zero])⟩

end
end PainleveOrthogonalSymplectic
