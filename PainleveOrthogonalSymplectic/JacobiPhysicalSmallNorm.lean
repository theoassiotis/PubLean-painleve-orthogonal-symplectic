import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyEvaluation

/-! The genuine small-norm solution for the physical six-piece symbol and
its differentiated evaluation at the origin. -/

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ContDiff Topology Matrix Matrix.Norms.Operator ENNReal

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PainleveOrthogonalSymplectic

open private iteratedDeriv_clm_comp from PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient

namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

private instance (L : ℝ) : IsFiniteMeasure (finiteSegmentJumpMeasure L) := by
  unfold finiteSegmentJumpMeasure
  rw [finiteSegmentMeasure_eq]
  exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

/-- The identity matrix on all six arc-length charts. The circle charts
carry normalized Haar measure. -/
def contourIdentity : FiniteErrorContourL2 (Fin 2) Piece P.length :=
  let e := matrixCircleIdentity (Fin 2) (2 * Real.pi)
  ((e, e), fun k i j => Lp.const 2 (finiteSegmentJumpMeasure (P.length k))
    (if i = j then 1 else 0))

theorem coeFn_contourIdentity_segment (k : Piece) (i j : Fin 2) :
    (P.contourIdentity.2 k i j : ℝ → ℂ) =ᵐ[finiteSegmentJumpMeasure (P.length k)]
      fun _ => if i = j then 1 else 0 :=
  Lp.coeFn_const 2 _ _

local notation "ErrL2" => FiniteErrorContourL2 (Fin 2) Piece P.length
local notation "C₋" => ContinuousLinearMap.restrictScalars ℝ (JacobiExteriorContour.cauchyMinus P (Fin 2))
local notation "J" => finiteErrorContourRealRightJumpCLM P.length

/-- The correction to the identity in the Cauchy-minus boundary equation. -/
def minusCorrection (D : FiniteErrorContourLInf P.length) : ErrL2 :=
  smallNormSolution (C₋.comp (J D)) (C₋ (J D P.contourIdentity))

/-- Density in the Cauchy formula, obtained by multiplying on the right
by the physical jump minus the identity. -/
def solutionDensity (D : FiniteErrorContourLInf P.length) : ErrL2 :=
  J D (P.contourIdentity + P.minusCorrection D)

theorem minusCorrection_eq_cauchyMinus (D : FiniteErrorContourLInf P.length)
    (hD : ‖C₋.comp (J D)‖ < 1) :
    P.minusCorrection D = C₋ (P.solutionDensity D) := by
  unfold minusCorrection solutionDensity
  rw [map_add, map_add]
  exact smallNormSolution_eq _ hD _

theorem eq_solutionDensity_of_cauchyMinus (D : FiniteErrorContourLInf P.length)
    (hD : ‖C₋.comp (J D)‖ < 1) {f : ErrL2}
    (hf : f = J D (P.contourIdentity + C₋ f)) :
    f = P.solutionDensity D := by
  have hu : C₋ f = P.minusCorrection D := by
    apply smallNormSolution_unique _ hD _
    conv_lhs => rw [hf]
    rw [map_add, map_add]
    rfl
  exact hf.trans (congrArg (fun g => J D (P.contourIdentity + g)) hu)

/-- The full physical jump jets imply the differentiated estimates for the
unique contour density, its minus correction and its evaluated Cauchy
transform at zero. -/
theorem exists_rank_solutionDensity_zero_jets {a : ℝ} (ha : -1 < a)
    {ε : ℝ} (hε : ε ≤ 1)
    (D : ℕ → ℝ → FiniteErrorContourLInf P.length) {N₀ : ℕ}
    (hSmooth : ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε, ContDiffAt ℝ ∞ (D N) x)
    (hJet : ∀ m : ℕ, ∃ B > 0, ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε,
      ‖iteratedDeriv m (D N) x‖ ≤ B * rho a m x / (N : ℝ)) :
    ∃ N₁ > N₀,
      (∀ N ≥ N₁, ∀ x ∈ Ioo 0 ε, ‖C₋.comp (J (D N x))‖ ≤ 1/2) ∧
      (∀ N ≥ N₁, ContDiffOn ℝ ∞ (fun x => P.solutionDensity (D N x)) (Ioo 0 ε)) ∧
      ∀ m : ℕ, ∃ C > 0, ∀ N ≥ N₁, ∀ x ∈ Ioo 0 ε,
        ‖iteratedDeriv m (fun y => P.minusCorrection (D N y)) x‖ ≤ C * rho a m x / (N : ℝ) ∧
        ‖iteratedDeriv m (fun y => P.solutionDensity (D N y)) x‖ ≤ C * rho a m x / (N : ℝ) ∧
        ‖iteratedDeriv m (fun y => P.cauchyEvaluationAtZero (P.solutionDensity (D N y))) x‖ ≤
          C * rho a m x / (N : ℝ) := by
  have ht : ∀ x ∈ Ioo 0 ε, 0 < x ∧ x ≤ 1 := fun _ hx => ⟨hx.1, hx.2.le.trans hε⟩
  obtain ⟨B, hB, hBJet⟩ := hJet 0
  simp only [iteratedDeriv_zero] at hBJet
  obtain ⟨N₁, hRank, hSmall⟩ := P.exists_rank_cauchyMinus_contraction ha ht D hB hBJet
  let Rank := {N : ℕ // N ≥ N₁}
  let M (N : Rank) (x : ℝ) := J (D N x)
  let evId := ContinuousLinearMap.apply ℝ ErrL2 P.contourIdentity
  let Δ (N : Rank) (x : ℝ) := evId (M N x)
  have hDh (N : Rank) (x : ℝ) (hx : x ∈ Ioo 0 ε) : ContDiffAt ℝ ∞ (D N) x :=
    hSmooth N (hRank.le.trans N.2) x hx
  have hM (N : Rank) (x : ℝ) (hx : x ∈ Ioo 0 ε) : ContDiffAt ℝ ∞ (M N) x :=
    (J).contDiff.contDiffAt.comp x (hDh N x hx)
  have hΔ (N : Rank) (x : ℝ) (hx : x ∈ Ioo 0 ε) : ContDiffAt ℝ ∞ (Δ N) x :=
    evId.contDiff.contDiffAt.comp x (hM N x hx)
  have hMB (k : ℕ) : ∃ A > 0, ∀ (N : Rank), ∀ x ∈ Ioo 0 ε,
      ‖iteratedDeriv k (M N) x‖ ≤ A * rho a k x / (N.val : ℝ) := by
    obtain ⟨A, hA, hAB⟩ := hJet k
    refine ⟨2*A, by positivity, fun N x hx => ?_⟩
    calc
      _ ≤ 2 * ‖iteratedDeriv k (D N) x‖ :=
        norm_iteratedDeriv_finiteErrorContourRightJump_le k ((hDh N x hx).of_le (by simp))
      _ ≤ 2 * (A * rho a k x / (N.val : ℝ)) :=
        mul_le_mul_of_nonneg_left (hAB N (hRank.le.trans N.2) x hx) (by norm_num)
      _ = _ := by ring
  have hΔB (k : ℕ) : ∃ A > 0, ∀ (N : Rank), ∀ x ∈ Ioo 0 ε,
      ‖iteratedDeriv k (Δ N) x‖ ≤ A * rho a k x * (1 / (N.val : ℝ)) := by
    obtain ⟨A, hA, hAB⟩ := hMB k
    refine ⟨(‖evId‖+1)*A, by positivity, fun N x hx => ?_⟩
    change ‖iteratedDeriv k (fun y => evId (M N y)) x‖ ≤ _
    rw [iteratedDeriv_clm_comp evId ((hM N x hx).of_le (by simp))]
    calc
      _ ≤ ‖evId‖ * ‖iteratedDeriv k (M N) x‖ := evId.le_opNorm _
      _ ≤ ‖evId‖ * (A * rho a k x / (N.val : ℝ)) :=
        mul_le_mul_of_nonneg_left (hAB N x hx) (norm_nonneg evId)
      _ ≤ (‖evId‖+1) * (A * rho a k x / (N.val : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (div_nonneg (mul_nonneg hA.le (rho_nonneg a k hx.1.le)) (Nat.cast_nonneg _))
      _ = _ := by ring
  refine ⟨N₁, hRank, hSmall, ?_, ?_⟩
  · intro N hN x hx
    let n : Rank := ⟨N, hN⟩
    let composeCauchy : (ErrL2 →L[ℝ] ErrL2) →L[ℝ] (ErrL2 →L[ℝ] ErrL2) := ContinuousLinearMap.compL ℝ ErrL2 ErrL2 ErrL2 C₋
    have hQ : ContDiffAt ℝ ∞ (fun y => C₋.comp (M n y)) x :=
      composeCauchy.contDiff.contDiffAt.comp x (hM n x hx)
    have hb : ContDiffAt ℝ ∞ (fun y => C₋ (Δ n y)) x :=
      C₋.contDiff.contDiffAt.comp x (hΔ n x hx)
    have hu : ContDiffAt ℝ ∞ (fun y => P.minusCorrection (D N y)) x :=
      contDiffAt_smallNormSolution hQ hb ((hSmall N hN x hx).trans_lt (by norm_num))
    change ContDiffWithinAt ℝ ∞ (fun y => M n y (P.contourIdentity + P.minusCorrection (D N y))) _ _
    exact ((hM n x hx).clm_apply (contDiffAt_const.add hu)).contDiffWithinAt
  · let evaluate := P.cauchyEvaluationAtZero.restrictScalars ℝ
    have hBounds := exists_finiteContourRHError_rho_bounds
        (ι := Rank) (E := ErrL2) (F := RHMatrix)
        (s := Ioo 0 ε) (ε := fun N : Rank => 1 / (N.val : ℝ))
        ha ht (fun N => div_nonneg zero_le_one (Nat.cast_nonneg N.val))
        C₋ evaluate M Δ hM hΔ
        (fun N => hSmall N N.2)
        (fun k => by
          obtain ⟨A,hA,hAB⟩ := hMB k
          refine ⟨A,hA,fun N x hx => (hAB N x hx).trans ?_⟩
          have hN : (1 : ℝ) ≤ N.val := by
            exact_mod_cast (Nat.succ_le_of_lt ((Nat.zero_le N₀).trans_lt hRank)).trans N.2
          exact div_le_self (mul_nonneg hA.le (rho_nonneg a k hx.1.le)) hN)
        hΔB
    intro k
    obtain ⟨A,hA,hAB⟩ := hBounds.1 k
    obtain ⟨B,hB,hBB⟩ := hBounds.2.1 k
    obtain ⟨C,hC,hCB⟩ := hBounds.2.2 k
    refine ⟨max A (max B C), hA.trans_le (le_max_left _ _), fun N hN x hx => ?_⟩
    let n : Rank := ⟨N, hN⟩
    let correction (y : ℝ) : ErrL2 :=
      smallNormSolution (C₋.comp (M n y)) (C₋ (Δ n y))
    have hDensity : (fun y => Δ n y + M n y (correction y)) =
        fun y => P.solutionDensity (D N y) := by
      funext y
      exact (map_add (M n y) _ _).symm
    dsimp only [correction] at hDensity
    have hEvaluation := congrArg (fun (f : ℝ → ErrL2) y => evaluate (f y)) hDensity
    have hu := hAB n x hx
    have hd := hBB n x hx
    have hev := hCB n x hx
    dsimp only at hd hev
    rw [hDensity] at hd
    rw [hEvaluation] at hev
    have hLift {K : ℝ} (hK : K ≤ max A (max B C)) :
        K * rho a k x * (1 / (N : ℝ)) ≤ max A (max B C) * rho a k x / (N : ℝ) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK (rho_nonneg a k hx.1.le)) (Nat.cast_nonneg _)
    exact ⟨hu.trans (hLift (le_max_left _ _)), hd.trans (hLift (le_max_of_le_right
      (le_max_left _ _))), hev.trans (hLift (le_max_of_le_right (le_max_right _ _)))⟩

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
