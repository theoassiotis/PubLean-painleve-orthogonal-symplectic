module

public import SineBetaBKT.CircularFactorialTestLimit
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.FinCases



 

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction CompactlySupported NNReal

namespace SineBetaBKT

private def orderedPairEmbedding (N : ℕ) : DistinctPair N ≃ (Fin 2 ↪ Fin N) where
  toFun p := {
    toFun := ![p.val.1,p.val.2]
    inj' := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (p.property hij).elim
      · exact (p.property hij.symm).elim
      · rfl }
  invFun e := ⟨(e 0,e 1), fun h => (by decide : (0:Fin 2) ≠ 1) (e.injective h)⟩
  left_inv p := Subtype.ext rfl
  right_inv e := by
    apply Function.Embedding.ext
    intro j
    fin_cases j <;> rfl

/-- The square bound in raw coordinates uses injective choices of
two labels and compact nonnegative tests. -/
def HasRawCircularCompactPairSquareBound (β : ℝ) : Prop :=
  ∀ f : (Fin 2 → ℝ) →C_c ℝ≥0,
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N : ℕ in atTop,
      Integrable (fun θ => (∑ e : Fin 2 ↪ Fin N,
        (f (fun j => (N:ℝ)*θ (e j)):ℝ))^2) (circularAngleMeasure N β) ∧
      (∫ θ, (∑ e : Fin 2 ↪ Fin N,
        (f (fun j => (N:ℝ)*θ (e j)):ℝ))^2 ∂circularAngleMeasure N β) ≤ M

/-- Every finite raw square test is integrable. An upstream bound on
the integral can therefore be used without a separate integrability field. -/
theorem hasRawCircularCompactPairSquareBound_of_integral_bound
    {β : ℝ} (hβ : 0 < β)
    (h : ∀ f : (Fin 2 → ℝ) →C_c ℝ≥0,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N : ℕ in atTop,
        (∫ θ, (∑ e : Fin 2 ↪ Fin N,
          (f (fun j => (N:ℝ)*θ (e j)):ℝ))^2 ∂circularAngleMeasure N β) ≤ M) :
    HasRawCircularCompactPairSquareBound β := by
  intro f
  obtain ⟨M,hM,hB⟩ := h f
  refine ⟨M,hM,?_⟩
  filter_upwards [hB] with N hN
  let _ : IsProbabilityMeasure (circularAngleMeasure N β) := isProbabilityMeasure_circularAngleMeasure N hβ
  let g : (Fin 2 → ℝ) →C_c ℝ :=
    ⟨⟨fun x => (f x:ℝ), continuous_subtype_val.comp f.continuous⟩, by
      apply HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport
      intro x hx
      exact subset_tsupport _ (fun hzero => hx (by simp [hzero]))⟩
  let S (θ : Fin N → ℝ) := ∑ e : Fin 2 ↪ Fin N, g (fun j => (N:ℝ)*θ (e j))
  let H : ℝ := (Fintype.card (Fin 2 ↪ Fin N):ℝ)*‖g.toBoundedContinuousFunction‖
  have hS : Continuous S := by
    apply continuous_finsetSum
    intro e _
    exact g.continuous.comp (continuous_pi fun j => continuous_const.mul (continuous_apply (e j)))
  have hI : Integrable (fun θ => (S θ)^2) (circularAngleMeasure N β) := by
    apply (integrable_const (H^2)).mono' (hS.pow 2).aestronglyMeasurable
    exact ae_of_all _ fun θ => by
      change ‖(S θ)^2‖ ≤ H^2
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      calc
        _ ≤ ∑ e : Fin 2 ↪ Fin N, ‖g (fun j => (N:ℝ)*θ (e j))‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin 2 ↪ Fin N, ‖g.toBoundedContinuousFunction‖ := Finset.sum_le_sum fun _ _ =>
          g.toBoundedContinuousFunction.norm_coe_le_norm _
        _ = _ := by simp [H]
  exact ⟨hI,hN⟩

private def pairTestAtRawScale (f : (ℝ × ℝ) →C_c ℝ) : (Fin 2 → ℝ) →C_c ℝ≥0 := by
  let e := Homeomorph.finTwoArrow (X := ℝ)
  let L := 2*Real.pi
  let g := fun x : Fin 2 → ℝ => (f (L⁻¹ • e x)).toNNReal
  have hC : Continuous g :=
    continuous_real_toNNReal.comp (f.continuous.comp ((continuous_const_smul _).comp e.continuous))
  refine ⟨⟨g,hC⟩, ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (f.hasCompactSupport.image (e.symm.continuous.comp (continuous_const_smul L)))
  intro x hx
  have hx' : f (L⁻¹ • e x) ≠ 0 := fun h => hx (by simp [g,h])
  refine ⟨L⁻¹ • e x,subset_tsupport _ hx',?_⟩
  change e.symm (L • (L⁻¹ • e x)) = x
  rw [smul_smul,mul_inv_cancel₀ Real.two_pi_pos.ne',one_smul,e.symm_apply_apply]

/-- Exact equality of the two ordered factorial tests, with no
Jacobian in the statistic itself. -/
private theorem pairSum_eq_ordered_rawTest {N : ℕ} {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    (f : (ℝ × ℝ) →C_c ℝ) (hf : ∀ z, 0 ≤ f z) :
    pairSum f (circularConfiguration N θ) =
      ∑ e : Fin 2 ↪ Fin N, (pairTestAtRawScale f (fun j => (N:ℝ)*θ (e j)):ℝ) := by
  rw [pairSum_circularConfiguration_of_injective hθ]
  apply Fintype.sum_equiv (orderedPairEmbedding N)
  intro p
  change f (scaledPair ((N:ℝ)/(2*Real.pi)) p θ) =
    ((f ((2*Real.pi)⁻¹ • ((N:ℝ)*θ p.val.1, (N:ℝ)*θ p.val.2))).toNNReal:ℝ)
  rw [Real.coe_toNNReal _ (hf _)]
  congr 1
  change (((N:ℝ)/(2*Real.pi))*θ p.val.1,((N:ℝ)/(2*Real.pi))*θ p.val.2) =
    ((2*Real.pi)⁻¹*((N:ℝ)*θ p.val.1),(2*Real.pi)⁻¹*((N:ℝ)*θ p.val.2))
  rw [div_eq_inv_mul, mul_assoc, mul_assoc]

/-- Transfer the raw tuple-indexed square bound to the exact
unit-intensity test variable used by the BKT receiving theorem. -/
theorem hasCircularCompactPairSquareBound_of_raw {β : ℝ} (hβ : 0 < β)
    (hRaw : HasRawCircularCompactPairSquareBound β) : HasCircularCompactPairSquareBound β := by
  intro f hf
  obtain ⟨M,hM,h⟩ := hRaw (pairTestAtRawScale f)
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with N hN
  have he : (fun θ => (pairSum f (circularConfiguration N θ))^2)
      =ᵐ[circularAngleMeasure N β] fun θ =>
        (∑ e : Fin 2 ↪ Fin N, (pairTestAtRawScale f (fun j => (N:ℝ)*θ (e j)):ℝ))^2 :=
    (circularAngleMeasure_ae_injective N hβ).mono fun _ hθ =>
      congrArg (fun r : ℝ => r^2) (pairSum_eq_ordered_rawTest hθ f hf)
  exact ⟨hN.1.congr he.symm,(integral_congr_ae he).le.trans hN.2⟩

end SineBetaBKT
