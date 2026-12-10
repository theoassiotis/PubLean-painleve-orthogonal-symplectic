module

public import PainleveOrthogonalSymplectic.RHMatchingTimeOperator
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! Simultaneous norm derivatives of the actual matching jump in matrix `L∞`.
The representatives are the existing cutoff circle representatives; every uniform remainder
is deduced from the checked scalar time jets. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

private theorem contDiffAt_iteratedDeriv_smooth {f : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv k f) x := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

private theorem iteratedDeriv_comp_iteratedDeriv (f : ℝ → ℂ) (k l : ℕ) :
    iteratedDeriv l (iteratedDeriv k f) = iteratedDeriv (k + l) f := by
  simp only [iteratedDeriv_eq_iterate]
  rw [Nat.add_comm k l, Function.iterate_add_apply]

/-- Every scalar time jet of the actual cutoff representative is smooth at positive time. -/
theorem contDiffAt_relativeCircleJump_time_jet (A : ℂ → RHMatrix) (a R : ℝ)
    (t : AddCircle T) (i j : Fin 2) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (iteratedDeriv k (fun y => relativeCircleJump A a y R t i j)) x :=
  contDiffAt_iteratedDeriv_smooth
    (contDiffAt_relativeCircleJump_time_entry A a R t i j hx) k

/-- Each scalar time jet has a common quadratic remainder on a neighborhood of a positive
time. The radius and constant can depend on the derivative order. -/
theorem exists_uniform_timeTaylor_relativeCircleJump_jet {a R x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hA : ContinuousOn A (Metric.sphere 0 R))
    (k : ℕ) (hx : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1)))) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      Metric.ball x δ ⊆ Ioo 0 (min R (Real.exp (-1))) ∧
      ∀ y ∈ Metric.ball x δ, ∀ t : AddCircle T, ∀ i j : Fin 2,
        ‖iteratedDeriv k (fun v => relativeCircleJump A a v R t i j) y -
          iteratedDeriv k (fun v => relativeCircleJump A a v R t i j) x -
          (y - x) • iteratedDeriv (k + 1) (fun v => relativeCircleJump A a v R t i j) x‖ ≤
            C * |y - x| ^ 2 := by
  obtain ⟨B, hB, hBound⟩ := exists_norm_iteratedDeriv_relativeCircleJump_entry_le
    (T := T) ha hR hA (k + 2) (by omega)
  have hρ := continuousAt_matchingRho a (k + 2) hx.1
  have hNear : Ioo 0 (min R (Real.exp (-1))) ∩
      {v : ℝ | rho a (k + 2) v < rho a (k + 2) x + 1} ∈ 𝓝 x :=
    inter_mem (isOpen_Ioo.mem_nhds hx) (hρ (Iio_mem_nhds (by linarith)))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hNear
  have hwin {v : ℝ} (hv : v ∈ Metric.closedBall x (r / 2)) :
      v ∈ Ioo 0 (min R (Real.exp (-1))) ∧ rho a (k + 2) v < rho a (k + 2) x + 1 := by
    apply hsub
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt (by linarith))
  have hρ0 := rho_nonneg a (k + 2) hx.1.le
  refine ⟨r / 2, B * (rho a (k + 2) x + 1), by positivity, by positivity,
    fun v hv => (hwin (Metric.ball_subset_closedBall hv)).1, ?_⟩
  intro y hy t i j
  have h := norm_timeTaylor_remainder_le_sq (f := iteratedDeriv k
      (fun v => relativeCircleJump A a v R t i j))
    (convex_closedBall x (r / 2)) (Metric.mem_closedBall_self (by positivity))
    (Metric.ball_subset_closedBall hy) (by positivity : 0 ≤ B * (rho a (k + 2) x + 1))
    (fun v hv => contDiffAt_relativeCircleJump_time_jet A a R t i j k (hwin hv).1.1)
    (fun v hv => ?_)
  · simpa only [← iteratedDeriv_succ] using h
  · rw [iteratedDeriv_comp_iteratedDeriv]
    exact (hBound t i j v ⟨(hwin hv).1.1, (hwin hv).1.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (hwin hv).2.le hB.le)

private theorem aestronglyMeasurable_matchingJet_succ {a R x : ℝ}
    {A : ℂ → RHMatrix} {D : ℝ → MatrixCircleLInf (Fin 2) T} (k : ℕ)
    (hx : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))))
    (hRep : ∀ y ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))), ∀ i j,
      (D y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => iteratedDeriv k (fun v => relativeCircleJump A a v R t i j) y)
    (i j : Fin 2) :
    AEStronglyMeasurable (fun t : AddCircle T =>
      iteratedDeriv (k + 1) (fun y => relativeCircleJump A a y R t i j) x)
        AddCircle.haarAddCircle := by
  let U := min R (Real.exp (-1))
  let q := min x (U - x)
  have hq : 0 < q := lt_min hx.1 (by dsimp [U]; linarith [hx.2])
  let h (n : ℕ) : ℝ := q / ((n + 2 : ℕ) : ℝ)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hl (n : ℕ) : h n < q := by
    apply div_lt_self hq
    exact_mod_cast (by omega : 1 < n + 2)
  have hy (n : ℕ) : x + h n ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))) := by
    constructor
    · linarith [hp n, hx.1]
    · have hm : q ≤ U - x := min_le_right _ _
      change x + h n < U
      linarith [hl n]
  have hN : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have ht : Tendsto h atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall hp⟩
    simpa only [h, div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hN).const_mul q
  have hm (y : ℝ) (hy : y ∈ Ioo 0 (min R (Real.exp (-1)))) :
      AEStronglyMeasurable (fun t : AddCircle T =>
        iteratedDeriv k (fun v => relativeCircleJump A a v R t i j) y)
          AddCircle.haarAddCircle :=
    (Lp.aestronglyMeasurable (D y i j)).congr (hRep y hy i j)
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n t => (h n)⁻¹ •
      (iteratedDeriv k (fun v => relativeCircleJump A a v R t i j) (x + h n) -
        iteratedDeriv k (fun v => relativeCircleJump A a v R t i j) x))
  · intro n
    exact ((hm _ (hy n)).sub (hm x hx)).const_smul ((h n)⁻¹)
  · apply ae_of_all
    intro t
    have hf := ((contDiffAt_relativeCircleJump_time_jet A a R t i j k hx.1).differentiableAt
      (by simp)).hasDerivAt
    simpa only [Function.comp_def, ← iteratedDeriv_succ] using hf.tendsto_slope_zero_right.comp ht

/-- Any actual `L∞` lift of the `k`th scalar matching jet differentiates in `L∞`, with the
next scalar jet as representative and its checked `rho` norm bound. -/
theorem exists_hasDerivAt_matchingCircleLInf_jet {a R : ℝ} {A : ℂ → RHMatrix}
    {D : ℝ → MatrixCircleLInf (Fin 2) T} (ha : -1 < a) (hR : 0 < R)
    (hA : ContinuousOn A (Metric.sphere 0 R)) (k : ℕ)
    (hRep : ∀ y ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))), ∀ i j,
      (D y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => iteratedDeriv k (fun v => relativeCircleJump A a v R t i j) y) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))),
      ∃ D' : MatrixCircleLInf (Fin 2) T,
        (∀ i j, (D' i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => iteratedDeriv (k + 1) (fun y => relativeCircleJump A a y R t i j) x) ∧
        HasDerivAt D D' x ∧ ‖D'‖ ≤ C * rho a (k + 1) x := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_relativeCircleJump_entry_le
    (T := T) ha hR hA (k + 1) (by omega)
  refine ⟨C, hC, fun x hx => ?_⟩
  let d (i j : Fin 2) (t : AddCircle T) :=
    iteratedDeriv (k + 1) (fun y => relativeCircleJump A a y R t i j) x
  have hm (i j : Fin 2) : MemLp (d i j) ∞ AddCircle.haarAddCircle := by
    apply MemLp.of_bound (aestronglyMeasurable_matchingJet_succ k hx hRep i j)
      (C * rho a (k + 1) x)
    exact ae_of_all _ fun t => hBound t i j x ⟨hx.1, hx.2.le⟩
  let D' : MatrixCircleLInf (Fin 2) T := fun i j => (hm i j).toLp (d i j)
  have hRep' : ∀ i j, (D' i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] d i j :=
    fun i j => (hm i j).coeFn_toLp
  refine ⟨D', hRep', ?_, ?_⟩
  · obtain ⟨δ, B, hδ, hB, hwin, hTaylor⟩ :=
      exists_uniform_timeTaylor_relativeCircleJump_jet (T := T) ha hR hA k hx
    apply hasDerivAt_matrixCircleLInf_of_uniform_quadratic hB.le
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy i j
    filter_upwards [hRep y (hwin hy) i j, hRep x hx i j, hRep' i j]
      with t hyRep hxRep hDRep
    rw [hyRep, hxRep, hDRep]
    exact hTaylor y hy t i j
  · apply norm_matrixCircleLInf_le_of_ae_bound
      (mul_nonneg hC.le (rho_nonneg a (k + 1) hx.1.le))
    intro i j
    filter_upwards [hRep' i j] with t ht
    rw [ht]
    exact hBound t i j x ⟨hx.1, hx.2.le⟩

/-- Every actual matching-jump lift is smooth in the matrix `L∞` norm. All of its native
iterated derivatives have the actual scalar jets as representatives, simultaneously. -/
theorem matchingCircleLInf_higher_time_jets {a R : ℝ} {A : ℂ → RHMatrix}
    {D : ℝ → MatrixCircleLInf (Fin 2) T} (ha : -1 < a) (hR : 0 < R)
    (hA : ContinuousOn A (Metric.sphere 0 R))
    (hRep : ∀ y ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))), ∀ i j,
      (D y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a y R t i j) :
    ContDiffOn ℝ ∞ D (Ioo (0 : ℝ) (min R (Real.exp (-1)))) ∧
    (∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))), ∀ i j,
      (iteratedDeriv k D x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => iteratedDeriv k (fun y => relativeCircleJump A a y R t i j) x) ∧
    ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))),
      HasDerivAt (iteratedDeriv k D) (iteratedDeriv (k + 1) D x) x ∧
        ‖iteratedDeriv (k + 1) D x‖ ≤ C * rho a (k + 1) x := by
  have hRepAll : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))), ∀ i j,
      (iteratedDeriv k D x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => iteratedDeriv k (fun y => relativeCircleJump A a y R t i j) x := by
    intro k
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hRep
    | succ k ih =>
      obtain ⟨C, hC, hD⟩ := exists_hasDerivAt_matchingCircleLInf_jet ha hR hA k ih
      intro x hx i j
      obtain ⟨D', hDRep, hDeriv, hNorm⟩ := hD x hx
      rw [iteratedDeriv_succ, hDeriv.deriv]
      exact hDRep i j
  have hAll : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))),
      HasDerivAt (iteratedDeriv k D) (iteratedDeriv (k + 1) D x) x ∧
        ‖iteratedDeriv (k + 1) D x‖ ≤ C * rho a (k + 1) x := by
    intro k
    obtain ⟨C, hC, hD⟩ := exists_hasDerivAt_matchingCircleLInf_jet ha hR hA k (hRepAll k)
    refine ⟨C, hC, fun x hx => ?_⟩
    obtain ⟨D', hDRep, hDeriv, hNorm⟩ := hD x hx
    rw [iteratedDeriv_succ, hDeriv.deriv]
    exact ⟨hDeriv, hNorm⟩
  have hD (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1)))) :
      HasDerivAt (iteratedDeriv k D) (iteratedDeriv (k + 1) D x) x := by
    obtain ⟨C, hC, h⟩ := hAll k
    exact (h x hx).1
  have hSmooth (n : ℕ) : ∀ k : ℕ, ContDiffOn ℝ n (iteratedDeriv k D)
      (Ioo (0 : ℝ) (min R (Real.exp (-1)))) := by
    induction n with
    | zero =>
      intro k
      apply contDiffOn_zero.mpr
      intro x hx
      exact (hD k x hx).continuousAt.continuousWithinAt
    | succ n ih =>
      intro k
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun x hx => (hD k x hx).differentiableAt.differentiableWithinAt,
        (by simp), ?_⟩
      simpa only [← iteratedDeriv_succ] using ih (k + 1)
  refine ⟨?_, hRepAll, hAll⟩
  apply contDiffOn_infty.mpr
  intro n
  simpa only [iteratedDeriv_zero] using hSmooth n 0

/-- The original matching-circle family admits all norm derivatives on one common positive
interval. The zeroth matching rate and the literal representatives are unchanged. -/
theorem exists_matchingCircleHigherTimeFamily {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hAdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1) :
    ∃ (D : ℝ → MatrixCircleLInf (Fin 2) T) (C₀ : ℝ), 0 < C₀ ∧
      (∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
        (D y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => relativeCircleJump A a y R t i j) ∧
      (∀ y ∈ Ioc (0 : ℝ) R, ‖D y‖ ≤ C₀ * matchingRate a y) ∧
      ContDiffOn ℝ ∞ D (Ioo (0 : ℝ) (min R (Real.exp (-1)))) ∧
      (∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))), ∀ i j,
        (iteratedDeriv k D x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => iteratedDeriv k (fun y => relativeCircleJump A a y R t i j) x) ∧
      ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))),
        HasDerivAt (iteratedDeriv k D) (iteratedDeriv (k + 1) D x) x ∧
          ‖iteratedDeriv (k + 1) D x‖ ≤ C * rho a (k + 1) x := by
  obtain ⟨D, C₀, C₁, hC₀, hC₁, hRep, hNorm, hFirst⟩ :=
    exists_matchingCircleTimeFamily (T := T) ha hR hR₁ hA hAdet
  have hsub : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro z hz
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hz]
  have hRep' : ∀ y ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))), ∀ i j,
      (D y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a y R t i j := by
    intro y hy
    exact hRep y ⟨hy.1, hy.2.le.trans (min_le_left _ _)⟩
  obtain ⟨hSmooth, hRepAll, hBounds⟩ := matchingCircleLInf_higher_time_jets ha hR
    (hA.continuousOn.mono hsub) hRep'
  exact ⟨D, C₀, hC₀, hRep, hNorm, hSmooth, hRepAll, hBounds⟩

end PainleveOrthogonalSymplectic
