import PainleveOrthogonalSymplectic.JacobiExteriorLensSymbol
import PainleveOrthogonalSymplectic.JacobiLeftCircleSymbol
import PainleveOrthogonalSymplectic.JacobiRightCircleSymbol
import PainleveOrthogonalSymplectic.RHFiniteErrorSymbolEstimates
import PainleveOrthogonalSymplectic.JacobiExteriorCauchyBlocks

/-! The physical finite-rank jump and its time derivatives in the assembled
contour symbol space. -/

open MeasureTheory Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

open private iteratedDeriv_clm_comp from PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient

namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

local notation "Chart" => AddCircle (2 * Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2 * Real.pi) _)

def leftSymbolMatrix (N : ℕ) (a b : ℝ) (Ψ : ℝ → ℂ → RHMatrix) (x : ℝ) (t : Chart) : RHMatrix :=
  let z := circleRadialPoint r t
  jacobiLocalParametrix N a b (Ψ x) z * (jacobiOuterParametrix a b z)⁻¹ - 1

def rightSymbolMatrix (N : ℕ) (a b : ℝ) (t : Chart) : RHMatrix :=
  let z := jacobiRightCirclePoint r t
  jacobiRightLocalParametrix a b N z * (jacobiOuterParametrix a b z)⁻¹ - 1

/-- An almost-everywhere realization of the three physical kinds of jump
on the finite contour. -/
def RepresentsSymbol (N : ℕ) (a b : ℝ) (Ψ : ℝ → ℂ → RHMatrix) (x : ℝ)
    (D : FiniteErrorContourLInf P.length) : Prop :=
  (∀ i j, (D.1.1 i j : Chart → ℂ) =ᵐ[μC]
    fun t => leftSymbolMatrix (r := r) N a b Ψ x t i j) ∧
  (∀ i j, (D.1.2 i j : Chart → ℂ) =ᵐ[μC]
    fun t => rightSymbolMatrix (r := r) N a b t i j) ∧
  ∀ k i j, (D.2 k i j : ℝ → ℂ) =ᵐ[finiteSegmentJumpMeasure (P.length k)]
    fun s => P.lensDefect N a b k s i j

private theorem static_derivative_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {B : ℝ} (hB : 0 ≤ B) {N : ℕ} {x : ℝ} (hx : 0 ≤ x)
    {a : ℝ} (m : ℕ) (h₀ : ‖f x‖ ≤ B / (N : ℝ))
    (h₁ : ∀ k : ℕ, 0 < k → iteratedDeriv k f x = 0) :
    ‖iteratedDeriv m f x‖ ≤ B * rho a m x / (N : ℝ) := by
  have hρ := rho_one_le a m hx
  by_cases hm : m = 0
  · subst m
    rw [iteratedDeriv_zero]
    exact h₀.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hB hρ) (Nat.cast_nonneg N))
  · rw [h₁ m (Nat.pos_of_ne_zero hm), norm_zero]
    exact div_nonneg (mul_nonneg hB (zero_le_one.trans hρ)) (Nat.cast_nonneg N)

/-- The whole physical jump symbol is of order one over the rank with
all differentiated estimates on one fixed small-time interval. -/
theorem exists_physicalContourSymbol_jets {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∀ b > (-1 : ℝ), ∃ η > (0 : ℝ),
      ∀ r : ℝ, 0 < r → r < η → ∀ P : JacobiExteriorContour r,
        ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ D : ℕ → ℝ → FiniteErrorContourLInf P.length,
          (∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε, ContDiffAt ℝ ∞ (D N) x) ∧
          (∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε, P.RepresentsSymbol N a b Ψ x (D N x)) ∧
          ∀ m : ℕ, ∃ B > (0 : ℝ), ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε,
            ‖iteratedDeriv m (D N) x‖ ≤ B * rho a m x / (N : ℝ) := by
  obtain ⟨e, he, hLeft⟩ := exists_jacobiLeftCircleDefectLInf_jets (T := 2*Real.pi) ha hModel
  refine ⟨min e 1, lt_min he zero_lt_one, min_le_right _ _, ?_⟩
  intro b hb
  obtain ⟨η₁, hη₁, hL⟩ := hLeft b
  obtain ⟨η₂,hη₂, _, hR⟩ := exists_jacobiRightCircleDefectLInf_jets (T := 2*Real.pi) a hb
  obtain ⟨η₃, hη₃, hAE⟩ := exists_jacobiLeftCircle_ae_offCut_and_rays (T := 2*Real.pi)
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), ?_⟩
  intro r hr hrη P
  have hr₁ := hrη.trans_le (min_le_left _ _)
  have hr₂ := hrη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr₃ := hrη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨nL, hnL, DL, hLs, hLrep, hLB⟩ := hL r hr hr₁
  obtain ⟨nR, _, BR, hBR, DR, hRs, hRrep, hRB, hRjet⟩ := hR r hr hr₂
  obtain ⟨DE, hEs, hErep, ⟨BE, hBE, hEB⟩, hEjet⟩ := P.exists_lensDefectLInf a b
  let N₀ := max nL nR
  have hN₀ : 0 < N₀ := hnL.trans_le (le_max_left _ _)
  have hLeftRank {N : ℕ} (hN : N₀ ≤ N) : nL ≤ N := (le_max_left _ _).trans hN
  have hRightRank {N : ℕ} (hN : N₀ ≤ N) : nR ≤ N := (le_max_right _ _).trans hN
  have hTime {x : ℝ} (hx : x ∈ Ioo 0 (min e 1)) : x ∈ Ioo 0 e :=
    ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  let D N x : FiniteErrorContourLInf P.length := ((DL N x, DR N x), DE N x)
  have hSmooth (N : ℕ) (hN : N ≥ N₀) (x : ℝ) (hx : x ∈ Ioo 0 (min e 1)) :
      ContDiffAt ℝ ∞ (D N) x :=
    (((hLs N (hLeftRank hN)).contDiffAt (isOpen_Ioo.mem_nhds (hTime hx))).prodMk
      (hRs N).contDiffAt).prodMk (hEs N x)
  refine ⟨N₀,hN₀,D,hSmooth, ?_, ?_⟩
  · intro N hN x hx
    refine ⟨?_, hRrep N (hRightRank hN) x, hErep N (hN₀.trans_le hN) x⟩
    intro i j
    apply (hLrep N (hLeftRank hN) x (hTime hx) i j).trans
    filter_upwards [hAE r hr hr₃ N (hN₀.trans_le hN)] with t ht
    have hreg : t ∈ jacobiLeftCircleRegular r N := ht
    simp [jacobiLeftCircleDefect, hreg, leftSymbolMatrix]
  · intro m
    obtain ⟨BL, hBL, hLjet⟩ := hLB m
    let B := max BL (max BR BE)
    have hB : 0 < B := hBL.trans_le (le_max_left _ _)
    have hRightB : BR ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hExtB : BE ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨B,hB, ?_⟩
    intro N hN x hx
    have hDD : ContDiffAt ℝ m (D N) x := (hSmooth N hN x hx).of_le (by simp)
    have hProd (D₁ : ℝ → FiniteErrorContourLInf P.length) (h : ContDiffAt ℝ m D₁ x) :
        (iteratedDeriv m D₁ x).1 = iteratedDeriv m (fun y => (D₁ y).1) x :=
      (iteratedDeriv_clm_comp (ContinuousLinearMap.fst ℝ _ _) h).symm
    have hSnd : (iteratedDeriv m (D N) x).2 = iteratedDeriv m (DE N) x :=
      (iteratedDeriv_clm_comp (ContinuousLinearMap.snd ℝ _ _) hDD).symm
    have hPair : ContDiffAt ℝ m (fun y => (DL N y, DR N y)) x :=
      (ContinuousLinearMap.fst ℝ _ _).contDiff.contDiffAt.comp x hDD
    have hFstL : (iteratedDeriv m (fun y => (DL N y, DR N y)) x).1 =
        iteratedDeriv m (DL N) x :=
      (iteratedDeriv_clm_comp (ContinuousLinearMap.fst ℝ _ _) hPair).symm
    have hFstR : (iteratedDeriv m (fun y => (DL N y, DR N y)) x).2 =
        iteratedDeriv m (DR N) x :=
      (iteratedDeriv_clm_comp (ContinuousLinearMap.snd ℝ _ _) hPair).symm
    have hDE : ContDiffAt ℝ m (DE N) x := (hEs N x).of_le (by simp)
    have hEval (j : ℕ) (k : Piece) (hj : ContDiffAt ℝ j (DE N) x) :
        (iteratedDeriv j (DE N) x) k = iteratedDeriv j (fun y => DE N y k) x :=
      (iteratedDeriv_clm_comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun k : Piece => MatrixFiniteSegmentLInf (P.length k)) k)
        hj).symm
    have hf {B' : ℝ} (hB' : B' ≤ B) :
        B' * rho a m x / (N : ℝ) ≤ B * rho a m x / (N : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB' (rho_nonneg a m hx.1.le)) (Nat.cast_nonneg N)
    rw [Prod.norm_def, hProd _ hDD, hSnd, Prod.norm_def, hFstL, hFstR]
    refine max_le (max_le ((hLjet N (hLeftRank hN) x (hTime hx)).trans (hf (le_max_left _ _))) ?_) ?_
    · exact (static_derivative_le (DR N) hBR.le hx.1.le m (hRB N (hRightRank hN) x)
        (fun k hk => hRjet N k hk x)).trans (hf hRightB)
    · apply (pi_norm_le_iff_of_nonneg (by
        exact div_nonneg (mul_nonneg hB.le (rho_nonneg a m hx.1.le)) (Nat.cast_nonneg N))).mpr
      intro k
      change ‖(iteratedDeriv m (DE N) x) k‖ ≤ _
      rw [hEval m k hDE]
      exact (static_derivative_le (fun y => DE N y k) hBE.le hx.1.le m (hEB N (hN₀.trans_le hN) x k)
        (fun j hj => (hEval j k ((hEs N x).of_le (by simp))).symm.trans
          (congrArg (fun f => f k) (hEjet j hj N x)))).trans (hf hExtB)

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
