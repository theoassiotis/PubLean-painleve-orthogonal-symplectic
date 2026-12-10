module

public import PainleveOrthogonalSymplectic.RHMatchingTimeOperator
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A uniform Taylor estimate transfers the time jets of a parameterized
jump to genuine norm derivatives of its matrix-valued circle symbol. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

private theorem contDiffAt_iteratedDeriv_circleEntry {f : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) : ContDiffAt ℝ ∞ (iteratedDeriv k f) x := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

private theorem aestronglyMeasurable_iteratedDeriv_circleEntry
    {s : Set ℝ} (hs : IsOpen s) {f : AddCircle T → ℝ → ℂ}
    (hf : ∀ t x, x ∈ s → ContDiffAt ℝ ∞ (f t) x)
    (hm : ∀ x ∈ s, AEStronglyMeasurable (fun t => f t x) AddCircle.haarAddCircle)
    (k : ℕ) {x : ℝ} (hx : x ∈ s) :
    AEStronglyMeasurable (fun t => iteratedDeriv k (f t) x) AddCircle.haarAddCircle := by
  induction k generalizing x with
  | zero => simpa only [iteratedDeriv_zero] using hm x hx
  | succ k ih =>
    let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hd : Tendsto d atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
        change 0 < d n
        dsimp [d]; positivity⟩
    have hs' : ∀ᶠ n in atTop, x + d n ∈ s := by
      have h : Tendsto (fun n => x + d n) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).add (hd.mono_right nhdsWithin_le_nhds)
      exact h.eventually (hs.mem_nhds hx)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hs'
    let D (n : ℕ) := d (n + N)
    have hD : Tendsto D atTop (𝓝[>] (0 : ℝ)) :=
      hd.comp (tendsto_add_atTop_nat N)
    rw [show (fun t => iteratedDeriv (k + 1) (f t) x) =
        fun t => deriv (iteratedDeriv k (f t)) x by simp only [iteratedDeriv_succ]]
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => (D n)⁻¹ • (iteratedDeriv k (f t) (x + D n) - iteratedDeriv k (f t) x))
    · intro n
      exact ((ih (hN _ (Nat.le_add_left _ _))).sub (ih hx)).const_smul (D n)⁻¹
    · apply ae_of_all
      intro t
      have h := ((contDiffAt_iteratedDeriv_circleEntry (hf t x hx) k).differentiableAt
        (by simp)).hasDerivAt
      simpa only [Function.comp_def] using h.tendsto_slope_zero_right.comp hD

/-- A locally uniform envelope for every entrywise time derivative yields
a smooth matrix-circle L∞ symbol. Its norm derivatives have the specified
pointwise representatives, so any sharper time-dependent bounds pass to
the same derivatives. -/
theorem exists_matrixCircleLInf_pointwise_time_jets {s : Set ℝ} (hs : IsOpen s)
    (f : AddCircle T → ℝ → Fin 2 → Fin 2 → ℂ)
    (hf : ∀ t x, x ∈ s → ∀ i j, ContDiffAt ℝ ∞ (fun y => f t y i j) x)
    (hm : ∀ x ∈ s, ∀ i j,
      AEStronglyMeasurable (fun t => f t x i j) AddCircle.haarAddCircle)
    (hb : ∀ x ∈ s, ∀ k : ℕ, ∃ l u C : ℝ,
      l < x ∧ x < u ∧ Icc l u ⊆ s ∧ 0 ≤ C ∧
        ∀ y ∈ Icc l u, ∀ t i j, ‖iteratedDeriv k (fun z => f t z i j) y‖ ≤ C) :
    ∃ F : ℝ → MatrixCircleLInf (Fin 2) T, ContDiffOn ℝ ∞ F s ∧
      ∀ k x, x ∈ s → ∀ i j,
        (iteratedDeriv k F x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => iteratedDeriv k (fun y => f t y i j) x := by
  classical
  let jet (k : ℕ) (x : ℝ) (i j : Fin 2) (t : AddCircle T) :=
    iteratedDeriv k (fun y => f t y i j) x
  have hMem (k : ℕ) {x : ℝ} (hx : x ∈ s) (i j : Fin 2) :
      MemLp (jet k x i j) ∞ AddCircle.haarAddCircle := by
    obtain ⟨l, u, C, hl, hu, _, _, hC⟩ := hb x hx k
    exact MemLp.of_bound
      (aestronglyMeasurable_iteratedDeriv_circleEntry hs (fun t y hy => hf t y hy i j)
        (fun y hy => hm y hy i j) k hx) C (ae_of_all _ fun t => hC x ⟨hl.le, hu.le⟩ t i j)
  let F (k : ℕ) (x : ℝ) : MatrixCircleLInf (Fin 2) T :=
    if hx : x ∈ s then fun i j => (hMem k hx i j).toLp (jet k x i j) else 0
  have hRep (k : ℕ) {x : ℝ} (hx : x ∈ s) (i j : Fin 2) :
      (F k x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] jet k x i j := by
    simpa only [F, dite_eq_left hx] using (hMem k hx i j).coeFn_toLp
  have hD (k : ℕ) {x : ℝ} (hx : x ∈ s) : HasDerivAt (F k) (F (k + 1) x) x := by
    obtain ⟨l, u, C, hl, hu, hsub, hC, hBound⟩ := hb x hx (k + 2)
    apply hasDerivAt_matrixCircleLInf_of_uniform_quadratic hC
    filter_upwards [Icc_mem_nhds hl hu] with y hy i j
    filter_upwards [hRep k (hsub hy) i j, hRep k hx i j, hRep (k + 1) hx i j]
      with t hy' hx' hd'
    rw [hy', hx', hd']
    have hTaylor := norm_timeTaylor_remainder_le_sq
      (f := iteratedDeriv k (fun z => f t z i j)) (convex_Icc l u) ⟨hl.le, hu.le⟩ hy hC
      (fun z hz => contDiffAt_iteratedDeriv_circleEntry (hf t z (hsub hz) i j) k) ?_
    · simpa only [jet, iteratedDeriv_succ] using hTaylor
    · intro z hz
      simpa only [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ, iteratedDeriv_zero] using hBound z hz t i j
  have hEq (k : ℕ) : EqOn (iteratedDeriv k (F 0)) (F k) s := by
    induction k with
    | zero => simp only [iteratedDeriv_zero, eqOn_refl]
    | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hEq' : iteratedDeriv k (F 0) =ᶠ[𝓝 x] F k := by
        filter_upwards [hs.mem_nhds hx] with y hy
        exact ih hy
      rw [hEq'.deriv_eq, (hD k hx).deriv]
  refine ⟨F 0, ?_, fun k x hx i j => ?_⟩
  · apply contDiffOn_of_differentiableOn_deriv
    intro k _
    apply DifferentiableOn.congr (fun x hx => (hD k hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [iteratedDerivWithin_of_isOpen hs hx]
    exact hEq k hx
  · rw [hEq k hx]
    exact hRep k hx i j

end PainleveOrthogonalSymplectic
