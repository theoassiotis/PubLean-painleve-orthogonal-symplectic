module

public import PainleveOrthogonalSymplectic.RHMatchingHigherJets
public import PainleveOrthogonalSymplectic.RHSmallTimeModelDerivative
public import PainleveOrthogonalSymplectic.RHUniqueness
import Mathlib.Tactic

/-! All positive-time derivatives of the actual circle solution and its first contour
coefficient. The model is fixed in dimension two and carries no finite-rank parameter. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private theorem iteratedDeriv_clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {x : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f x) :
    iteratedDeriv k (fun y => L (f y)) x = L (iteratedDeriv k f x) := by
  change iteratedDeriv k (L ∘ f) x = L (iteratedDeriv k f x)
  simp only [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hf le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

variable {T : ℝ} [Fact (0 < T)]

/-- The real Cauchy perturbation is the same bounded linear map of the actual multiplier. -/
def matrixCircleRealSmallNormOperatorJetCLM : MatrixCircleLInf (Fin 2) T →L[ℝ]
    (MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T) :=
  (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp
    (matrixCircleSmallNormOperatorCLM.restrictScalars ℝ)

@[simp] theorem matrixCircleRealSmallNormOperatorJetCLM_apply (D : MatrixCircleLInf (Fin 2) T) :
    matrixCircleRealSmallNormOperatorJetCLM D = matrixCircleRealSmallNormOperator D := by
  simp only [matrixCircleRealSmallNormOperatorJetCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars',
    matrixCircleSmallNormOperatorCLM_apply, matrixCircleRealSmallNormOperator]
  rfl

theorem iteratedDeriv_matrixCircleRealSmallNormOperator
    {D : ℝ → MatrixCircleLInf (Fin 2) T} {x : ℝ} {k : ℕ}
    (hD : ContDiffAt ℝ k D x) :
    iteratedDeriv k (fun y => matrixCircleRealSmallNormOperator (D y)) x =
      matrixCircleRealSmallNormOperator (iteratedDeriv k D x) := by
  simpa only [matrixCircleRealSmallNormOperatorJetCLM_apply] using
    iteratedDeriv_clm_comp matrixCircleRealSmallNormOperatorJetCLM hD

theorem iteratedDeriv_matrixCircleRightJump
    {D : ℝ → MatrixCircleLInf (Fin 2) T} {x : ℝ} {k : ℕ}
    (hD : ContDiffAt ℝ k D x) :
    iteratedDeriv k (fun y => (matrixCircleRightJump (D y)).restrictScalars ℝ) x =
      (matrixCircleRightJump (iteratedDeriv k D x)).restrictScalars ℝ := by
  let L : MatrixCircleLInf (Fin 2) T →L[ℝ]
      (MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T) :=
    (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp
      (matrixCircleRightJumpCLM.restrictScalars ℝ)
  exact iteratedDeriv_clm_comp L hD

/-- Smoothness of the actual ordinary circle solution in its `L²` norm. -/
theorem contDiffAt_matrixCircleTimeError
    {D : ℝ → MatrixCircleLInf (Fin 2) T} {x : ℝ} {n : ℕ∞ω}
    (hD : ContDiffAt ℝ n D x) (hsmall : 2 * ‖D x‖ < 1) :
    ContDiffAt ℝ n (fun y => matrixCircleTimeError (D y)) x := by
  have hT : ContDiffAt ℝ n (fun y => matrixCircleRealSmallNormOperator (D y)) x :=
    by simpa only [Function.comp_def, matrixCircleRealSmallNormOperatorJetCLM_apply] using
      matrixCircleRealSmallNormOperatorJetCLM.contDiff.contDiffAt.comp x hD
  have hb := hT.clm_apply (contDiffAt_const (c := matrixCircleIdentity (Fin 2) T))
  exact contDiffAt_smallNormSolution hT hb
    ((norm_matrixCircleRealSmallNormOperator_le _).trans_lt hsmall)

/-- Smoothness of the literal density `(I+u)Δ` which supplies the contour coefficient. -/
theorem contDiffAt_matrixCircleTimeDensity
    {D : ℝ → MatrixCircleLInf (Fin 2) T} {x : ℝ} {n : ℕ∞ω}
    (hD : ContDiffAt ℝ n D x) (hsmall : 2 * ‖D x‖ < 1) :
    ContDiffAt ℝ n (fun y => matrixCircleTimeDensity (D y)) x := by
  let L : MatrixCircleLInf (Fin 2) T →L[ℝ]
      (MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T) :=
    (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp
      (matrixCircleRightJumpCLM.restrictScalars ℝ)
  have hJ := L.contDiff.contDiffAt.comp x hD
  have hu := (contDiffAt_const (c := matrixCircleIdentity (Fin 2) T)).add
    (contDiffAt_matrixCircleTimeError hD hsmall)
  exact hJ.clm_apply hu

/-- Smoothness of the literal clockwise contour coefficient, rather than a formal symbol. -/
theorem contDiffAt_matrixCircleTimeCoefficient (R : ℝ)
    {D : ℝ → MatrixCircleLInf (Fin 2) T} {x : ℝ} {n : ℕ∞ω}
    (hD : ContDiffAt ℝ n D x) (hsmall : 2 * ‖D x‖ < 1) :
    ContDiffAt ℝ n (fun y => matrixCircleTimeCoefficient R (D y)) x :=
  (matrixCircleCoefficientOpCLM R).restrictScalars ℝ |>.contDiff.contDiffAt.comp x
    (contDiffAt_matrixCircleTimeDensity hD hsmall)

/-- The differentiated resolvent bounds are uniform over an indexed family. A
rank-dependent scale in the forcing survives every order of differentiation. -/
theorem exists_iteratedDeriv_smallNormSolution_rho_bound_uniform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} {a : ℝ} {s : Set ℝ} {Q : ι → ℝ → E →L[ℝ] E} {b : ι → ℝ → E}
    {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i)
    (ha : -1 < a) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hQ : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (Q i) x)
    (hb : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (b i) x)
    (hsmall : ∀ i, ∀ x ∈ s, ‖Q i x‖ ≤ 1 / 2)
    (hQB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (Q i) x‖ ≤ C * rho a k x)
    (hbB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (b i) x‖ ≤ C * rho a k x * ε i) :
    ∀ n : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv n (fun y => smallNormSolution (Q i y) (b i y)) x‖ ≤ C * rho a n x * ε i := by
  choose A hApos hAB using hQB
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨B, hBpos, hBB⟩ := hbB n
    choose K hKpos hKB using (fun j : Fin n => ih j j.isLt)
    let V (j : ℕ) : ℝ := if hj : j < n then K ⟨j, hj⟩ else 1
    have hVpos (j : ℕ) : 0 < V j := by
      dsimp [V]
      split_ifs with hj
      · exact hKpos ⟨j, hj⟩
      · norm_num
    have hVB (j : ℕ) (hj : j < n) (i : ι) (x : ℝ) (hx : x ∈ s) :
        ‖iteratedDeriv j (fun y => smallNormSolution (Q i y) (b i y)) x‖ ≤ V j * rho a j x * ε i := by
      simpa only [V, dite_eq_left hj] using hKB ⟨j, hj⟩ i x hx
    let P : ℝ := 3 + 1 / (a + 1)
    have hPpos : 0 < P := by
      dsimp [P]
      have : 0 < a + 1 := by linarith
      positivity
    let S : ℝ := ∑ k ∈ Finset.range n,
      (n.choose (k + 1) : ℝ) * A (k + 1) * V (n - (k + 1)) * P
    have hSnonneg : 0 ≤ S := by
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hApos _).le)
        (hVpos _).le) hPpos.le
    refine ⟨2 * (B + S) + 1, by positivity, fun i x hx => ?_⟩
    have hx0 := (hs x hx).1
    have hx1 := (hs x hx).2
    have hρ := rho_nonneg a n hx0.le
    have hnum : 0 ≤ ‖iteratedDeriv n (b i) x‖ +
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * ‖iteratedDeriv (k + 1) (Q i) x‖ *
          ‖iteratedDeriv (n - (k + 1)) (fun y => smallNormSolution (Q i y) (b i y)) x‖ := by
      positivity
    have hsum : (∑ k ∈ Finset.range n,
        (n.choose (k + 1) : ℝ) * ‖iteratedDeriv (k + 1) (Q i) x‖ *
          ‖iteratedDeriv (n - (k + 1)) (fun y => smallNormSolution (Q i y) (b i y)) x‖) ≤
        S * rho a n x * ε i := by
      dsimp only [S]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hj : n - (k + 1) < n := by omega
      have hidx : k + 1 + (n - (k + 1)) = n := by omega
      calc
        _ ≤ (n.choose (k + 1) : ℝ) * (A (k + 1) * rho a (k + 1) x) *
            (V (n - (k + 1)) * rho a (n - (k + 1)) x * ε i) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (hAB (k + 1) i x hx) (Nat.cast_nonneg _)
          · exact hVB _ hj i x hx
          · exact norm_nonneg _
          · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hApos _).le
              (rho_nonneg a (k + 1) hx0.le))
        _ = ((n.choose (k + 1) : ℝ) * A (k + 1) * V (n - (k + 1))) *
            (rho a (k + 1) x * rho a (n - (k + 1)) x) * ε i := by ring
        _ ≤ _ := by
          have hp := rho_mul_le ha (k + 1) (n - (k + 1)) hx0 hx1
          rw [hidx] at hp
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (hApos _).le) (hVpos _).le)) (hε i)).trans_eq
              (by dsimp [P]; ring)
    have hrec := norm_iteratedDeriv_smallNormSolution_le
      ((hQ i x hx).of_le (by simp) : ContDiffAt ℝ n (Q i) x)
      ((hb i x hx).of_le (by simp) : ContDiffAt ℝ n (b i) x)
      (lt_of_le_of_lt (hsmall i x hx) (by norm_num : (1 / 2 : ℝ) < 1))
    calc
      _ ≤ _ := hrec
      _ ≤ 2 * (‖iteratedDeriv n (b i) x‖ +
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * ‖iteratedDeriv (k + 1) (Q i) x‖ *
            ‖iteratedDeriv (n - (k + 1)) (fun y => smallNormSolution (Q i y) (b i y)) x‖) := by
        apply (div_le_iff₀ (by linarith [hsmall i x hx] : 0 < 1 - ‖Q i x‖)).mpr
        nlinarith [hsmall i x hx]
      _ ≤ 2 * (B * rho a n x * ε i + S * rho a n x * ε i) := by gcongr; exact hBB i x hx
      _ ≤ (2 * (B + S) + 1) * rho a n x * ε i := by
        nlinarith [mul_nonneg hρ (hε i)]

/-- The checked resolvent recursion preserves the paper's `rho` majorants. All operator,
forcing, smoothness and uniform smallness assumptions are explicit. -/
theorem exists_iteratedDeriv_smallNormSolution_rho_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ℝ} {s : Set ℝ} {Q : ℝ → E →L[ℝ] E} {b : ℝ → E}
    (ha : -1 < a) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hQ : ∀ x ∈ s, ContDiffAt ℝ ∞ Q x)
    (hb : ∀ x ∈ s, ContDiffAt ℝ ∞ b x)
    (hsmall : ∀ x ∈ s, ‖Q x‖ ≤ 1 / 2)
    (hQB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k Q x‖ ≤ C * rho a k x)
    (hbB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k b x‖ ≤ C * rho a k x) :
    ∀ n : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv n (fun y => smallNormSolution (Q y) (b y)) x‖ ≤ C * rho a n x := by
  have h := exists_iteratedDeriv_smallNormSolution_rho_bound_uniform
    (ι := Unit) (Q := fun _ => Q) (b := fun _ => b) (ε := fun _ => 1)
    (fun _ => zero_le_one) ha hs (fun _ => hQ) (fun _ => hb) (fun _ => hsmall)
    (fun k => by
      obtain ⟨C, hC, h⟩ := hQB k
      exact ⟨C, hC, fun _ => h⟩)
    (fun k => by
      obtain ⟨C, hC, h⟩ := hbB k
      exact ⟨C, hC, fun _ x hx => by simpa only [mul_one] using h x hx⟩)
  intro n
  obtain ⟨C, hC, hb⟩ := h n
  exact ⟨C, hC, fun x hx => by simpa only [mul_one] using hb () x hx⟩

/-- The operator-valued Leibniz formula preserves uniform `rho` bounds and
the scale attached to the vector family. -/
theorem exists_iteratedDeriv_clm_apply_rho_bound_uniform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {a : ℝ} {s : Set ℝ} {Q : ι → ℝ → E →L[ℝ] E} {v : ι → ℝ → E}
    {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i)
    (ha : -1 < a) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hQ : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (Q i) x)
    (hv : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (v i) x)
    (hQB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (Q i) x‖ ≤ C * rho a k x)
    (hvB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (v i) x‖ ≤ C * rho a k x * ε i) :
    ∀ n : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv n (fun y => Q i y (v i y)) x‖ ≤ C * rho a n x * ε i := by
  choose A hApos hAB using hQB
  choose B hBpos hBB using hvB
  intro n
  let P : ℝ := 3 + 1 / (a + 1)
  have hPpos : 0 < P := by
    dsimp [P]
    have : 0 < a + 1 := by linarith
    positivity
  let S : ℝ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A k * B (n - k) * P
  have hSnonneg : 0 ≤ S := by
    exact Finset.sum_nonneg fun k hk => mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hApos _).le) (hBpos _).le) hPpos.le
  refine ⟨S + 1, by positivity, fun i x hx => ?_⟩
  have hx0 := (hs x hx).1
  have hx1 := (hs x hx).2
  have hρ := rho_nonneg a n hx0.le
  rw [iteratedDeriv_clm_apply ((hQ i x hx).of_le (by simp)) ((hv i x hx).of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  have hsum : (∑ k ∈ Finset.range (n + 1),
      ‖n.choose k • (iteratedDeriv k (Q i) x) (iteratedDeriv (n - k) (v i) x)‖) ≤ S * rho a n x * ε i := by
    dsimp only [S]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hidx : k + (n - k) = n := by omega
    calc
      _ ≤ (n.choose k : ℝ) * (‖iteratedDeriv k (Q i) x‖ * ‖iteratedDeriv (n - k) (v i) x‖) :=
        norm_nsmul_le.trans (mul_le_mul_of_nonneg_left
          ((iteratedDeriv k (Q i) x).le_opNorm _) (Nat.cast_nonneg _))
      _ ≤ (n.choose k : ℝ) * ((A k * rho a k x) * (B (n - k) * rho a (n - k) x * ε i)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul (hAB k i x hx) (hBB (n - k) i x hx) (norm_nonneg _)
          (mul_nonneg (hApos k).le (rho_nonneg a k hx0.le))
      _ = ((n.choose k : ℝ) * A k * B (n - k)) *
          (rho a k x * rho a (n - k) x) * ε i := by ring
      _ ≤ _ := by
        have hp := rho_mul_le ha k (n - k) hx0 hx1
        rw [hidx] at hp
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (hApos _).le) (hBpos _).le)) (hε i)).trans_eq
            (by dsimp [P]; ring)
  exact hsum.trans (by nlinarith [mul_nonneg hρ (hε i)])

/-- The operator-valued Leibniz formula preserves the same `rho` hierarchy. -/
theorem exists_iteratedDeriv_clm_apply_rho_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} {s : Set ℝ} {Q : ℝ → E →L[ℝ] E} {v : ℝ → E}
    (ha : -1 < a) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hQ : ∀ x ∈ s, ContDiffAt ℝ ∞ Q x)
    (hv : ∀ x ∈ s, ContDiffAt ℝ ∞ v x)
    (hQB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k Q x‖ ≤ C * rho a k x)
    (hvB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k v x‖ ≤ C * rho a k x) :
    ∀ n : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv n (fun y => Q y (v y)) x‖ ≤ C * rho a n x := by
  have h := exists_iteratedDeriv_clm_apply_rho_bound_uniform
    (ι := Unit) (Q := fun _ => Q) (v := fun _ => v) (ε := fun _ => 1)
    (fun _ => zero_le_one) ha hs (fun _ => hQ) (fun _ => hv)
    (fun k => by
      obtain ⟨C, hC, h⟩ := hQB k
      exact ⟨C, hC, fun _ => h⟩)
    (fun k => by
      obtain ⟨C, hC, h⟩ := hvB k
      exact ⟨C, hC, fun _ x hx => by simpa only [mul_one] using h x hx⟩)
  intro n
  obtain ⟨C, hC, hb⟩ := h n
  exact ⟨C, hC, fun x hx => by simpa only [mul_one] using hb () x hx⟩

/-- Adding the fixed identity changes only the zeroth majorant. -/
theorem exists_iteratedDeriv_const_add_rho_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} {s : Set ℝ}
    {v : ℝ → E} (e : E) (hs : ∀ x ∈ s, 0 ≤ x)
    (hvB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k v x‖ ≤ C * rho a k x) :
    ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => e + v y) x‖ ≤ C * rho a k x := by
  intro k
  obtain ⟨C, hCpos, hC⟩ := hvB k
  by_cases hk : k = 0
  · subst k
    refine ⟨‖e‖ + C, by positivity, fun x hx => ?_⟩
    simp only [iteratedDeriv_zero] at hC ⊢
    have hρ := rho_one_le a 0 (hs x hx)
    calc
      _ ≤ ‖e‖ + ‖v x‖ := norm_add_le _ _
      _ ≤ ‖e‖ * rho a 0 x + C * rho a 0 x :=
        add_le_add (le_mul_of_one_le_right (norm_nonneg _) hρ) (hC x hx)
      _ = _ := by ring
  · refine ⟨C, hCpos, fun x hx => ?_⟩
    rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hk)]
    exact hC x hx

/-- Any explicit bounded linear output functional preserves all jet majorants. -/
theorem exists_iteratedDeriv_clm_comp_rho_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ} {s : Set ℝ}
    (L : E →L[ℝ] F) {v : ℝ → E} (hs : ∀ x ∈ s, 0 ≤ x)
    (hv : ∀ x ∈ s, ContDiffAt ℝ ∞ v x)
    (hvB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k v x‖ ≤ C * rho a k x) :
    ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => L (v y)) x‖ ≤ C * rho a k x := by
  intro k
  obtain ⟨C, hCpos, hC⟩ := hvB k
  refine ⟨‖L‖ * C + 1, by positivity, fun x hx => ?_⟩
  rw [iteratedDeriv_clm_comp L ((hv x hx).of_le (by simp))]
  calc
    _ ≤ ‖L‖ * ‖iteratedDeriv k v x‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * rho a k x) := mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)
    _ ≤ (‖L‖ * C + 1) * rho a k x := by nlinarith [rho_nonneg a k (hs x hx)]

/-- All jets of the genuine ordinary circle solution, density, and literal first coefficient
have `rho` majorants. The only smallness premise is the actual multiplier norm. -/
theorem exists_matrixCircleTimeCoefficient_higher_rho_bounds {a R : ℝ} {s : Set ℝ}
    {D : ℝ → MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hD : ∀ x ∈ s, ContDiffAt ℝ ∞ D x)
    (hsmall : ∀ x ∈ s, 2 * ‖D x‖ ≤ 1 / 2)
    (hDB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k D x‖ ≤ C * rho a k x) :
    (∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => matrixCircleTimeError (D y)) x‖ ≤ C * rho a k x) ∧
    (∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => matrixCircleTimeDensity (D y)) x‖ ≤ C * rho a k x) ∧
    ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => matrixCircleTimeCoefficient R (D y)) x‖ ≤ C * rho a k x := by
  let Q : ℝ → MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T :=
    fun y => matrixCircleRealSmallNormOperator (D y)
  let b : ℝ → MatrixCircleL2 (Fin 2) T := fun y => Q y (matrixCircleIdentity (Fin 2) T)
  have hQ : ∀ x ∈ s, ContDiffAt ℝ ∞ Q x := by
    intro x hx
    simpa only [Q, Function.comp_def, matrixCircleRealSmallNormOperatorJetCLM_apply] using
      matrixCircleRealSmallNormOperatorJetCLM.contDiff.contDiffAt.comp x (hD x hx)
  have hQB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k Q x‖ ≤ C * rho a k x := by
    simpa only [Q, matrixCircleRealSmallNormOperatorJetCLM_apply] using
      exists_iteratedDeriv_clm_comp_rho_bound matrixCircleRealSmallNormOperatorJetCLM
        (fun x hx => (hs x hx).1.le) hD hDB
  have hI : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k (fun _ : ℝ => matrixCircleIdentity (Fin 2) T) x‖ ≤ C * rho a k x := by
    intro k
    refine ⟨‖matrixCircleIdentity (Fin 2) T‖ + 1, by positivity, fun x hx => ?_⟩
    rw [iteratedDeriv_const]
    split_ifs
    · exact (le_mul_of_one_le_right (norm_nonneg _) (rho_one_le a k (hs x hx).1.le)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (rho_nonneg a k (hs x hx).1.le))
    · simp only [norm_zero]
      exact mul_nonneg (by positivity) (rho_nonneg a k (hs x hx).1.le)
  have hb : ∀ x ∈ s, ContDiffAt ℝ ∞ b x :=
    fun x hx => (hQ x hx).clm_apply contDiffAt_const
  have hbB := exists_iteratedDeriv_clm_apply_rho_bound ha hs hQ
    (fun x hx => contDiffAt_const) hQB hI
  have huB := exists_iteratedDeriv_smallNormSolution_rho_bound ha hs hQ hb
    (fun x hx => (norm_matrixCircleRealSmallNormOperator_le _).trans (hsmall x hx)) hQB hbB
  have huB' : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => matrixCircleTimeError (D y)) x‖ ≤ C * rho a k x := huB
  have hJ : ∀ x ∈ s, ContDiffAt ℝ ∞
      (fun y => (matrixCircleRightJump (D y)).restrictScalars ℝ) x := by
    let L : MatrixCircleLInf (Fin 2) T →L[ℝ]
        (MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T) :=
      (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp
        (matrixCircleRightJumpCLM.restrictScalars ℝ)
    exact fun x hx => L.contDiff.contDiffAt.comp x (hD x hx)
  have hJB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => (matrixCircleRightJump (D y)).restrictScalars ℝ) x‖ ≤ C * rho a k x := by
    intro k
    obtain ⟨C, hCpos, hC⟩ := hDB k
    refine ⟨2 * C, by positivity, fun x hx => ?_⟩
    rw [iteratedDeriv_matrixCircleRightJump ((hD x hx).of_le (by simp)),
      ContinuousLinearMap.norm_restrictScalars]
    exact (norm_matrixCircleRightJump_le _).trans
      ((mul_le_mul_of_nonneg_left (hC x hx) (by norm_num)).trans_eq (by
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        ring))
  have hu : ∀ x ∈ s, ContDiffAt ℝ ∞ (fun y => matrixCircleTimeError (D y)) x :=
    fun x hx => contDiffAt_matrixCircleTimeError (hD x hx) (lt_of_le_of_lt (hsmall x hx) (by norm_num))
  have hv := fun x hx => (contDiffAt_const (c := matrixCircleIdentity (Fin 2) T)).add (hu x hx)
  have hvB := exists_iteratedDeriv_const_add_rho_bound (matrixCircleIdentity (Fin 2) T)
    (fun x hx => (hs x hx).1.le) huB'
  have hdensityB := exists_iteratedDeriv_clm_apply_rho_bound ha hs hJ hv hJB hvB
  have hdensity : ∀ x ∈ s, ContDiffAt ℝ ∞ (fun y => matrixCircleTimeDensity (D y)) x :=
    fun x hx => contDiffAt_matrixCircleTimeDensity (hD x hx) (lt_of_le_of_lt (hsmall x hx) (by norm_num))
  refine ⟨huB', hdensityB, ?_⟩
  exact exists_iteratedDeriv_clm_comp_rho_bound ((matrixCircleCoefficientOpCLM R).restrictScalars ℝ)
    (fun x hx => (hs x hx).1.le) hdensity hdensityB

/-- Lemma 3.7 for the actual model coefficient, throughout the full shape range.
The matching radius is fixed at `1/2` and the angular period at `2π`; hence neither the
coefficient, its neighborhood nor its derivative constants carry a finite-rank parameter. -/
theorem exists_smallTimeModel_coefficient_higher_derivatives {a : ℝ} (ha : -1 < a) :
    ∃ (C : ℝ → RHMatrix) (ε : ℝ), 0 < ε ∧
      ContDiffOn ℝ ∞ C (Ioo (0 : ℝ) ε) ∧
      (∀ x ∈ Ioo (0 : ℝ) ε, ∃ Ψ : ℂ → RHMatrix, ModelRH a x Ψ (C x)) ∧
      ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) ε,
        ‖iteratedDeriv k C x‖ ≤ K * rho a k x := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  let R : ℝ := 1 / 2
  have hR : 0 < R := by norm_num [R]
  have hR₁ : R < 1 := by norm_num [R]
  let C₀ := besselZeroFirstCoefficient a
  have hΘ : ModelRH a 0 (besselZeroModel a) C₀ :=
    besselZeroModel_modelRH_of_expansion ha C₀ (besselZeroUniformExpansion_all ha)
  obtain ⟨A, hA, hAdet, hMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  obtain ⟨D, B₀, hB₀, hRep, hNorm, hSmooth, hRepAll, hHigher⟩ :=
    exists_matchingCircleHigherTimeFamily (T := 2 * Real.pi) ha hR hR₁ hA hAdet
  have hRate : Tendsto (fun x => B₀ * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul B₀
  have hsmallRate : {x : ℝ | B₀ * matchingRate a x < 1 / 4} ∈ 𝓝[>] (0 : ℝ) :=
    hRate.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨r, hr, hrsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmallRate
  let ε := min r (min (min R (Real.exp (-1))) 1)
  have hε : 0 < ε := lt_min hr (lt_min (lt_min hR (Real.exp_pos _)) zero_lt_one)
  have hwin {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) ε) :
      x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))) :=
    ⟨hx.1, hx.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hxR {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) ε) : x ∈ Ioc (0 : ℝ) R :=
    ⟨hx.1, (hwin hx).2.le.trans (min_le_left _ _)⟩
  have hs {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) ε) : 2 * ‖D x‖ ≤ 1 / 2 := by
    have hxsmall := hrsub ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    have hnorm := hNorm x (hxR hx)
    change B₀ * matchingRate a x < 1 / 4 at hxsmall
    linarith
  have hD : ∀ x ∈ Ioo (0 : ℝ) ε, ContDiffAt ℝ ∞ D x := by
    intro x hx
    exact hSmooth.contDiffAt (isOpen_Ioo.mem_nhds (hwin hx))
  have hDB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) ε,
      ‖iteratedDeriv k D x‖ ≤ K * rho a k x := by
    intro k
    cases k with
    | zero =>
      refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      simp only [iteratedDeriv_zero, one_mul]
      have hρ := rho_one_le a 0 hx.1.le
      linarith [hs hx]
    | succ k =>
      obtain ⟨K, hK, hKB⟩ := hHigher k
      exact ⟨K, hK, fun x hx => (hKB x (hwin hx)).2⟩
  have hx01 : ∀ x ∈ Ioo (0 : ℝ) ε, 0 < x ∧ x ≤ 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨huB, hdensityB, hCoeffB⟩ := exists_matrixCircleTimeCoefficient_higher_rho_bounds
    (R := R) ha hx01 hD (fun x hx => hs hx) hDB
  let C : ℝ → RHMatrix := fun x => matrixCircleTimeCoefficient R (D x) + C₀
  refine ⟨C, ε, hε, ?_, ?_, ?_⟩
  · intro x hx
    exact ((contDiffAt_matrixCircleTimeCoefficient R (hD x hx)
      (lt_of_le_of_lt (hs hx) (by norm_num))).add
        (contDiffAt_const (c := C₀))).contDiffWithinAt
  · intro x hx
    have hs' : 2 * ‖D x‖ < 1 := lt_of_le_of_lt (hs hx) (by norm_num)
    obtain ⟨inside, outside, hE⟩ := exists_ordinaryCircleError_canonical_coefficient
      ha hx.1 hR hR₁ hA hs' (hRep x (hxR hx))
    have hInBall {z : ℂ} (hz : ‖z‖ = R) : z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, hz] using hR₁
    have hDet (z : ℂ) (hz : ‖z‖ = R) : (rhMatchingExtension A a x z).det = 1 :=
      det_rhMatchingExtension ha hx.1.le hA hAdet (hInBall hz)
        (norm_pos_iff.mp (by simpa [hz] using hR))
    have hEq (z : ℂ) (hz : z ∈ rhDomain) (hzR : ‖z‖ = R) :
        rhMatchingExtension A a x z = rhQuotient (A z * rhOriginFactor a x z) (besselZeroModel a z) := by
      rw [besselZeroModel, ite_eq_left hz]
      exact rhMatchingExtension_eq_besselQuotient ha hx.1.le hA hMatch
        ⟨hInBall hzR, slit_of_mem_rhDomain hz⟩
    exact ⟨_, modelRH_of_matching_circle ha hx.1.le hR hR₁ hΘ hA hAdet hE hDet hEq⟩
  · have hC : (fun x => C₀ + matrixCircleTimeCoefficient R (D x)) = C := by
      funext x
      exact add_comm _ _
    rw [← hC]
    exact exists_iteratedDeriv_const_add_rho_bound C₀ (fun x hx => hx.1.le) hCoeffB

/-- Uniformity in any auxiliary index, in particular in a finite-rank label, follows from
uniqueness of the actual model coefficient. No bound depending on that index is assumed. -/
theorem modelRH_coefficient_higher_derivatives_uniform {ι : Type*} {a δ : ℝ}
    (ha : -1 < a) (hδ : 0 < δ) {C : ι → ℝ → RHMatrix}
    (hC : ∀ i : ι, ∀ x ∈ Ioo (0 : ℝ) δ,
      ∃ Ψ : ℂ → RHMatrix, ModelRH a x Ψ (C i x)) :
    ∃ ε > (0 : ℝ), ε ≤ δ ∧
      (∀ i : ι, ContDiffOn ℝ ∞ (C i) (Ioo (0 : ℝ) ε)) ∧
      (∀ i j : ι, ∀ x ∈ Ioo (0 : ℝ) ε, C i x = C j x) ∧
      ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i : ι, ∀ x ∈ Ioo (0 : ℝ) ε,
        ‖iteratedDeriv k (C i) x‖ ≤ K * rho a k x := by
  obtain ⟨D, r, hr, hSmooth, hModel, hBounds⟩ :=
    exists_smallTimeModel_coefficient_higher_derivatives ha
  let ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hsub : Ioo (0 : ℝ) ε ⊆ Ioo (0 : ℝ) r :=
    fun x hx => ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hEq (i : ι) : EqOn (C i) D (Ioo (0 : ℝ) ε) := by
    intro x hx
    obtain ⟨Ψ, hΨ⟩ := hC i x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    obtain ⟨Φ, hΦ⟩ := hModel x (hsub hx)
    exact hΨ.coefficient_unique hΦ
  refine ⟨ε, hε, min_le_left _ _, fun i => (hSmooth.mono hsub).congr (hEq i), ?_, ?_⟩
  · intro i j x hx
    exact (hEq i hx).trans (hEq j hx).symm
  · intro k
    obtain ⟨K, hKpos, hK⟩ := hBounds k
    refine ⟨K, hKpos, fun i x hx => ?_⟩
    have he : C i =ᶠ[𝓝 x] D :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) (fun y hy => hEq i hy)
    rw [he.iteratedDeriv_eq k]
    exact hK x (hsub hx)

end PainleveOrthogonalSymplectic
