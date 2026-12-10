module

public import PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient
import all PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The finite-contour differentiated small-norm argument (118)–(122), and
transfer of its estimates to evaluation at a point off the contour. -/

open ContinuousLinearMap Filter Set
open scoped ContDiff Topology

open private iteratedDeriv_clm_comp from PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- Uniform small-norm estimates for the actual equation on a fixed contour
once its Cauchy-minus map, jump multiplication and evaluation are supplied.
The same scale appears in every derivative of the solution and its density. -/
theorem exists_finiteContourRHError_rho_bounds
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} {s : Set ℝ} {ε : ι → ℝ}
    (ha : -1 < a) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1) (hε : ∀ i, 0 ≤ ε i)
    (P : E →L[ℝ] E) (ev : E →L[ℝ] F) (M : ι → ℝ → E →L[ℝ] E) (Δ : ι → ℝ → E)
    (hM : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (M i) x)
    (hΔ : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (Δ i) x)
    (hSmall : ∀ i, ∀ x ∈ s, ‖P.comp (M i x)‖ ≤ 1 / 2)
    (hMB : ∀ k : ℕ, ∃ A > 0, ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (M i) x‖ ≤ A * rho a k x)
    (hΔB : ∀ k : ℕ, ∃ B > 0, ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (Δ i) x‖ ≤ B * rho a k x * ε i) :
    let u := fun i x => smallNormSolution (P.comp (M i x)) (P (Δ i x))
    let d := fun i x => Δ i x + M i x (u i x)
    (∀ k : ℕ, ∃ C > 0, ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (u i) x‖ ≤ C * rho a k x * ε i) ∧
    (∀ k : ℕ, ∃ C > 0, ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (d i) x‖ ≤ C * rho a k x * ε i) ∧
    ∀ k : ℕ, ∃ C > 0, ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => ev (d i y)) x‖ ≤ C * rho a k x * ε i := by
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.compL ℝ E E E) P
  let Q (i : ι) (x : ℝ) := L (M i x)
  let b (i : ι) (x : ℝ) := P (Δ i x)
  let u (i : ι) (x : ℝ) := smallNormSolution (Q i x) (b i x)
  let d (i : ι) (x : ℝ) := Δ i x + M i x (u i x)
  have hQ (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (Q i) x :=
    L.contDiff.contDiffAt.comp x (hM i x hx)
  have hb (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (b i) x :=
    P.contDiff.contDiffAt.comp x (hΔ i x hx)
  have hQB (k : ℕ) : ∃ A > 0, ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (Q i) x‖ ≤ A * rho a k x := by
    obtain ⟨A, hA, h⟩ := hMB k
    refine ⟨‖L‖ * A + 1, by positivity, fun i x hx => ?_⟩
    change ‖iteratedDeriv k (fun y => L (M i y)) x‖ ≤ _
    rw [iteratedDeriv_clm_comp L ((hM i x hx).of_le (by simp))]
    calc
      _ ≤ ‖L‖ * ‖iteratedDeriv k (M i) x‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (A * rho a k x) := mul_le_mul_of_nonneg_left (h i x hx) (norm_nonneg L)
      _ ≤ _ := by nlinarith [rho_nonneg a k (hs x hx).1.le]
  have hbB (k : ℕ) : ∃ B > 0, ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (b i) x‖ ≤ B * rho a k x * ε i := by
    obtain ⟨B, hB, h⟩ := hΔB k
    refine ⟨‖P‖ * B + 1, by positivity, fun i x hx => ?_⟩
    change ‖iteratedDeriv k (fun y => P (Δ i y)) x‖ ≤ _
    rw [iteratedDeriv_clm_comp P ((hΔ i x hx).of_le (by simp))]
    calc
      _ ≤ ‖P‖ * ‖iteratedDeriv k (Δ i) x‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (B * rho a k x * ε i) := mul_le_mul_of_nonneg_left (h i x hx) (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (rho_nonneg a k (hs x hx).1.le) (hε i)]
  have huB := exists_iteratedDeriv_smallNormSolution_rho_bound_uniform hε ha hs hQ hb hSmall hQB hbB
  have hu (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (u i) x :=
    contDiffAt_smallNormSolution (hQ i x hx) (hb i x hx) (lt_of_le_of_lt (hSmall i x hx) (by norm_num))
  have hProduct := exists_iteratedDeriv_clm_apply_rho_bound_uniform hε ha hs hM hu hMB huB
  have hd (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (d i) x :=
    (hΔ i x hx).add ((hM i x hx).clm_apply (hu i x hx))
  have hdB (k : ℕ) : ∃ C > 0, ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (d i) x‖ ≤ C * rho a k x * ε i := by
    obtain ⟨A, hA, hAB⟩ := hΔB k
    obtain ⟨B, hB, hBB⟩ := hProduct k
    refine ⟨A + B, add_pos hA hB, fun i x hx => ?_⟩
    change ‖iteratedDeriv k (Δ i + fun y => M i y (u i y)) x‖ ≤ _
    rw [iteratedDeriv_add ((hΔ i x hx).of_le (by simp)) (((hM i x hx).clm_apply (hu i x hx)).of_le (by simp))]
    exact (norm_add_le _ _).trans ((add_le_add (hAB i x hx) (hBB i x hx)).trans_eq (by ring))
  refine ⟨huB, hdB, fun k => ?_⟩
  obtain ⟨A, hA, h⟩ := hdB k
  refine ⟨‖ev‖ * A + 1, by positivity, fun i x hx => ?_⟩
  change ‖iteratedDeriv k (fun y => ev (d i y)) x‖ ≤ _
  rw [iteratedDeriv_clm_comp ev ((hd i x hx).of_le (by simp))]
  calc
    _ ≤ ‖ev‖ * ‖iteratedDeriv k (d i) x‖ := ev.le_opNorm _
    _ ≤ ‖ev‖ * (A * rho a k x * ε i) := mul_le_mul_of_nonneg_left (h i x hx) (norm_nonneg _)
    _ ≤ _ := by nlinarith [mul_nonneg (rho_nonneg a k (hs x hx).1.le) (hε i)]

end PainleveOrthogonalSymplectic
