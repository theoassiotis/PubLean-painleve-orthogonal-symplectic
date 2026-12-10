import PainleveOrthogonalSymplectic.JacobiPhysicalSmallNorm
import Mathlib.Tactic

/-! Exact physical matrix multiplication for the finite-contour density equation. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The finite-segment multiplier is the genuine pointwise matrix right product. -/
theorem coeFn_matrixFiniteSegmentRightJump {L : ℝ} (d : MatrixFiniteSegmentLInf L)
    (g : MatrixFiniteSegmentL2 (Fin 2) L) (i j : Fin 2) :
    matrixFiniteSegmentRightJump d g i j =ᵐ[finiteSegmentJumpMeasure L]
      fun s => ∑ k : Fin 2, g i k s*d k j s := by
  rw [matrixFiniteSegmentRightJump_apply]
  have hLp := ae_all_iff.mpr (fun k : Fin 2 => Lp.coeFn_lpSMul (r := 2) (d k j) (g i k))
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin 2 => d k j • g i k),hLp]
    with s hs hProd
  rw [hs]
  apply Finset.sum_congr rfl
  intro k _
  rw [hProd k]
  change d k j s*g i k s=g i k s*d k j s
  exact mul_comm _ _

namespace JacobiExteriorContour
variable {r : ℝ} (P : JacobiExteriorContour r)
local notation "Chart" => AddCircle (2*Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) rhFiniteCircle_period_pos)
local notation "Data" => FiniteErrorContourL2 (Fin 2) Piece P.length

/-- Entrywise a.e. representatives on the two circle charts and four segment charts. -/
def RepresentsValues (g : Data) (V₀ V₁ : Chart → RHMatrix) (Vₛ : Piece → ℝ → RHMatrix) : Prop :=
  (∀ i j, (g.1.1 i j : Chart → ℂ) =ᵐ[μC] fun t => V₀ t i j) ∧
  (∀ i j, (g.1.2 i j : Chart → ℂ) =ᵐ[μC] fun t => V₁ t i j) ∧
  ∀ k i j, (g.2 k i j : ℝ → ℂ) =ᵐ[finiteSegmentJumpMeasure (P.length k)] fun s => Vₛ k s i j

/-- A physical representative determines its contour `L²` element uniquely. -/
theorem RepresentsValues.ext {g h : Data} {V₀ V₁ : Chart → RHMatrix} {Vₛ : Piece → ℝ → RHMatrix}
    (hg : P.RepresentsValues g V₀ V₁ Vₛ) (hh : P.RepresentsValues h V₀ V₁ Vₛ) : g=h := by
  apply Prod.ext
  · apply Prod.ext
    · funext i j
      exact Lp.ext ((hg.1 i j).trans (hh.1 i j).symm)
    · funext i j
      exact Lp.ext ((hg.2.1 i j).trans (hh.2.1 i j).symm)
  · funext k i j
    exact Lp.ext ((hg.2.2 k i j).trans (hh.2.2 k i j).symm)

/-- Adding the actual contour identity restores the full physical minus value. -/
theorem RepresentsValues.identity_add {u : Data} {V₀ V₁ : Chart → RHMatrix}
    {Vₛ : Piece → ℝ → RHMatrix}
    (hu : P.RepresentsValues u (fun t => V₀ t-1) (fun t => V₁ t-1) (fun k s => Vₛ k s-1)) :
    P.RepresentsValues (P.contourIdentity+u) V₀ V₁ Vₛ := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    filter_upwards [Lp.coeFn_add (P.contourIdentity.1.1 i j) (u.1.1 i j),
      coeFn_matrixCircleIdentity (T := 2*Real.pi) i j,hu.1 i j] with t hAdd hId hU
    change (P.contourIdentity.1.1 i j+u.1.1 i j) t=V₀ t i j
    rw [hAdd,Pi.add_apply]
    change matrixCircleIdentity (Fin 2) (2*Real.pi) i j t+u.1.1 i j t=V₀ t i j
    rw [hId,hU]
    simp only [Matrix.sub_apply,Matrix.one_apply]
    ring
  · intro i j
    filter_upwards [Lp.coeFn_add (P.contourIdentity.1.2 i j) (u.1.2 i j),
      coeFn_matrixCircleIdentity (T := 2*Real.pi) i j,hu.2.1 i j] with t hAdd hId hU
    change (P.contourIdentity.1.2 i j+u.1.2 i j) t=V₁ t i j
    rw [hAdd,Pi.add_apply]
    change matrixCircleIdentity (Fin 2) (2*Real.pi) i j t+u.1.2 i j t=V₁ t i j
    rw [hId,hU]
    simp only [Matrix.sub_apply,Matrix.one_apply]
    ring
  · intro k i j
    filter_upwards [Lp.coeFn_add (P.contourIdentity.2 k i j) (u.2 k i j),
      P.coeFn_contourIdentity_segment k i j,hu.2.2 k i j] with s hAdd hId hU
    change (P.contourIdentity.2 k i j+u.2 k i j) s=Vₛ k s i j
    rw [hAdd,Pi.add_apply,hId,hU]
    simp only [Matrix.sub_apply,Matrix.one_apply]
    ring

/-- The represented physical symbol acts by exactly the bounded contour right multiplier. -/
theorem RepresentsSymbol.rightJump {N : ℕ} {a b x : ℝ} {Ψ : ℝ → ℂ → RHMatrix}
    {D : FiniteErrorContourLInf P.length} (hD : P.RepresentsSymbol N a b Ψ x D)
    {g : Data} {V₀ V₁ : Chart → RHMatrix} {Vₛ : Piece → ℝ → RHMatrix}
    (hg : P.RepresentsValues g V₀ V₁ Vₛ) :
    P.RepresentsValues (finiteErrorContourRealRightJumpCLM P.length D g)
      (fun t => V₀ t*leftSymbolMatrix (r := r) N a b Ψ x t)
      (fun t => V₁ t*rightSymbolMatrix (r := r) N a b t)
      (fun k s => Vₛ k s*P.lensDefect N a b k s) := by
  rw [finiteErrorContourRealRightJumpCLM_apply]
  change P.RepresentsValues (finiteErrorContourRightJump D g) _ _ _
  rw [finiteErrorContourRightJump_apply]
  refine ⟨?_,?_,?_⟩
  · intro i j
    filter_upwards [coeFn_matrixCircleRightJump D.1.1 g.1.1 i j,
      ae_all_iff.mpr (fun k : Fin 2 => hg.1 i k),
      ae_all_iff.mpr (fun k : Fin 2 => hD.1 k j)] with t hMul hG hD
    rw [hMul,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by rw [hG k,hD k])
  · intro i j
    filter_upwards [coeFn_matrixCircleRightJump D.1.2 g.1.2 i j,
      ae_all_iff.mpr (fun k : Fin 2 => hg.2.1 i k),
      ae_all_iff.mpr (fun k : Fin 2 => hD.2.1 k j)] with t hMul hG hD
    rw [hMul,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by rw [hG k,hD k])
  · intro q i j
    filter_upwards [coeFn_matrixFiniteSegmentRightJump (D.2 q) (g.2 q) i j,
      ae_all_iff.mpr (fun k : Fin 2 => hg.2.2 q i k),
      ae_all_iff.mpr (fun k : Fin 2 => hD.2.2 q k j)] with s hMul hG hD
    rw [hMul,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by rw [hG k,hD k])

/-- Physical minus values and their represented jump density imply the actual
bounded-operator density equation on the full finite contour. -/
theorem density_eq_rightJump_of_representsSymbol {N : ℕ} {a b x : ℝ} {Ψ : ℝ → ℂ → RHMatrix}
    {D : FiniteErrorContourLInf P.length} (hD : P.RepresentsSymbol N a b Ψ x D)
    {u f : Data} {V₀ V₁ : Chart → RHMatrix} {Vₛ : Piece → ℝ → RHMatrix}
    (hu : P.RepresentsValues u (fun t => V₀ t-1) (fun t => V₁ t-1) (fun k s => Vₛ k s-1))
    (hf : P.RepresentsValues f
      (fun t => V₀ t*leftSymbolMatrix (r := r) N a b Ψ x t)
      (fun t => V₁ t*rightSymbolMatrix (r := r) N a b t)
      (fun k s => Vₛ k s*P.lensDefect N a b k s)) :
    f=finiteErrorContourRealRightJumpCLM P.length D (P.contourIdentity+u) :=
  RepresentsValues.ext P hf (RepresentsSymbol.rightJump P hD (RepresentsValues.identity_add P hu))

/-- Once the represented correction is the actual Cauchy-minus trace, its
physical density is the unique small-norm solution. -/
theorem density_eq_solutionDensity_of_representsSymbol {N : ℕ} {a b x : ℝ} {Ψ : ℝ → ℂ → RHMatrix}
    {D : FiniteErrorContourLInf P.length} (hD : P.RepresentsSymbol N a b Ψ x D)
    (hSmall : ‖((P.cauchyMinus (Fin 2)).restrictScalars ℝ).comp
      (finiteErrorContourRealRightJumpCLM P.length D)‖<1)
    {u f : Data} {V₀ V₁ : Chart → RHMatrix} {Vₛ : Piece → ℝ → RHMatrix}
    (hu : P.RepresentsValues u (fun t => V₀ t-1) (fun t => V₁ t-1) (fun k s => Vₛ k s-1))
    (hf : P.RepresentsValues f
      (fun t => V₀ t*leftSymbolMatrix (r := r) N a b Ψ x t)
      (fun t => V₁ t*rightSymbolMatrix (r := r) N a b t)
      (fun k s => Vₛ k s*P.lensDefect N a b k s))
    (hTrace : u=P.cauchyMinus (Fin 2) f) : f=P.solutionDensity D := by
  apply P.eq_solutionDensity_of_cauchyMinus D hSmall
  change f=finiteErrorContourRealRightJumpCLM P.length D (P.contourIdentity+P.cauchyMinus (Fin 2) f)
  rw [← hTrace]
  exact P.density_eq_rightJump_of_representsSymbol hD hu hf

/-- The physical jump relation converts a represented trace difference into
right multiplication of the minus value by the jump defect. -/
theorem RepresentsValues.jump_difference {N : ℕ} {a b x : ℝ} {Ψ : ℝ → ℂ → RHMatrix}
    {f : Data} {V₀ V₁ W₀ W₁ : Chart → RHMatrix} {Vₛ Wₛ : Piece → ℝ → RHMatrix}
    (hf : P.RepresentsValues f (fun t => W₀ t-V₀ t) (fun t => W₁ t-V₁ t)
      (fun k s => Wₛ k s-Vₛ k s))
    (h₀ : ∀ᵐ t ∂μC, W₀ t=V₀ t*(1+leftSymbolMatrix (r := r) N a b Ψ x t))
    (h₁ : ∀ᵐ t ∂μC, W₁ t=V₁ t*(1+rightSymbolMatrix (r := r) N a b t))
    (hₛ : ∀ k, ∀ᵐ s ∂finiteSegmentJumpMeasure (P.length k), Wₛ k s=Vₛ k s*(1+P.lensDefect N a b k s)) :
    P.RepresentsValues f
      (fun t => V₀ t*leftSymbolMatrix (r := r) N a b Ψ x t)
      (fun t => V₁ t*rightSymbolMatrix (r := r) N a b t)
      (fun k s => Vₛ k s*P.lensDefect N a b k s) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    filter_upwards [hf.1 i j,h₀] with t ht hJump
    rw [ht,hJump]
    simp only [mul_add,mul_one,add_sub_cancel_left]
  · intro i j
    filter_upwards [hf.2.1 i j,h₁] with t ht hJump
    rw [ht,hJump]
    simp only [mul_add,mul_one,add_sub_cancel_left]
  · intro k i j
    filter_upwards [hf.2.2 k i j,hₛ k] with s hs hJump
    rw [hs,hJump]
    simp only [mul_add,mul_one,add_sub_cancel_left]

/-- Ordinary minus and jump-difference traces land in the exact contour density equation. -/
theorem density_eq_rightJump_of_jump_difference {N : ℕ} {a b x : ℝ} {Ψ : ℝ → ℂ → RHMatrix}
    {D : FiniteErrorContourLInf P.length} (hD : P.RepresentsSymbol N a b Ψ x D)
    {u f : Data} {V₀ V₁ W₀ W₁ : Chart → RHMatrix} {Vₛ Wₛ : Piece → ℝ → RHMatrix}
    (hu : P.RepresentsValues u (fun t => V₀ t-1) (fun t => V₁ t-1) (fun k s => Vₛ k s-1))
    (hf : P.RepresentsValues f (fun t => W₀ t-V₀ t) (fun t => W₁ t-V₁ t)
      (fun k s => Wₛ k s-Vₛ k s))
    (h₀ : ∀ᵐ t ∂μC, W₀ t=V₀ t*(1+leftSymbolMatrix (r := r) N a b Ψ x t))
    (h₁ : ∀ᵐ t ∂μC, W₁ t=V₁ t*(1+rightSymbolMatrix (r := r) N a b t))
    (hₛ : ∀ k, ∀ᵐ s ∂finiteSegmentJumpMeasure (P.length k), Wₛ k s=Vₛ k s*(1+P.lensDefect N a b k s)) :
    f=finiteErrorContourRealRightJumpCLM P.length D (P.contourIdentity+u) :=
  P.density_eq_rightJump_of_representsSymbol hD hu (RepresentsValues.jump_difference P hf h₀ h₁ hₛ)

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
