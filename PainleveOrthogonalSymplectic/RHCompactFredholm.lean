module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-! Finite-rank approximation of compact Hilbert-space operators and the
compact-parametrix Fredholm step used after RH contour regularization. -/

open Set Function ContinuousLinearMap
open scoped Topology LinearMap.FiniteRangeSetoid

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- Compact operators into a complex Hilbert space are norm limits of
finite-rank operators. The approximant projects onto the span of a finite
cover of the compact image of the closed unit ball. -/
theorem exists_finiteRank_approximation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K : E →L[ℂ] F} (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : E →L[ℂ] F, A.toLinearMap.HasFiniteRange ∧ ‖K - A‖ < ε := by
  obtain ⟨S, hS, hKS⟩ := hK.image_closedBall_subset_compact (1 : ℝ)
  obtain ⟨t, _, ht, hCover⟩ := hS.finite_cover_balls (show 0 < ε / 4 by positivity)
  let P : Submodule ℂ F := Submodule.span ℂ t
  let : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite ℂ ht
  let A : E →L[ℂ] F := P.starProjection.comp K
  have hFinite : A.toLinearMap.HasFiniteRange := by
    change (P.subtypeL.toLinearMap.comp
      (P.orthogonalProjectionOnto.comp K).toLinearMap).HasFiniteRange
    exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  refine ⟨A, hFinite, ?_⟩
  have hNorm : ‖K - A‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hxS : K x ∈ S := hKS ⟨x, by simp [Metric.mem_closedBall, dist_zero_right, hx], rfl⟩
    obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (hCover hxS)
    have hyP : y ∈ P := Submodule.subset_span hyt
    have hPy : P.starProjection y = y := P.starProjection_eq_self_iff.mpr hyP
    have hDist : ‖K x - y‖ < ε / 4 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hEq : (K - A) x = (K x - y) - P.starProjection (K x - y) := by
      simp only [sub_apply, A, ContinuousLinearMap.comp_apply, map_sub, hPy]
      abel
    rw [hEq]
    calc
      _ ≤ ‖K x - y‖ + ‖P.starProjection (K x - y)‖ := norm_sub_le _ _
      _ ≤ ‖K x - y‖ + ‖K x - y‖ := add_le_add le_rfl (P.norm_starProjection_apply_le _)
      _ ≤ ε / 2 := by linarith
  exact hNorm.trans_lt (by linarith)

section ParametrixAlgebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A finite-rank correction making `BA` near the identity produces a
continuous left inverse modulo finite rank. -/
theorem exists_leftQuasiInverse_of_finiteRank_error
    (A : E →L[ℂ] F) (B : F →L[ℂ] E) (P : E →L[ℂ] E)
    (hP : P.toLinearMap.HasFiniteRange) (hSmall : ‖1 - B.comp A - P‖ < 1) :
    ∃ L : F →L[ℂ] E, L.toLinearMap.IsLeftQuasiInverse A.toLinearMap := by
  let D : (E →L[ℂ] E)ˣ := Units.oneSub (1 - B.comp A - P) hSmall
  let V : E →L[ℂ] E := ↑D⁻¹
  let L : F →L[ℂ] E := V.comp B
  have hD : (D : E →L[ℂ] E) = B.comp A + P := by
    simp only [D, Units.val_oneSub]
    abel
  have hSum : L.comp A + V.comp P = ContinuousLinearMap.id ℂ E := by
    change (V.comp B).comp A + V.comp P = _
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_add, ← hD]
    exact D.inv_val
  have hEq : L.comp A - ContinuousLinearMap.id ℂ E = -(V.comp P) := by
    rw [← hSum]
    abel
  refine ⟨L, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mpr ?_⟩
  change (L.comp A - ContinuousLinearMap.id ℂ E).toLinearMap.HasFiniteRange
  rw [hEq]
  exact (hP.comp_left V.toLinearMap).neg

omit [CompleteSpace E] in
/-- The corresponding right inverse modulo finite rank. -/
theorem exists_rightQuasiInverse_of_finiteRank_error
    (A : E →L[ℂ] F) (B : F →L[ℂ] E) (Q : F →L[ℂ] F)
    (hQ : Q.toLinearMap.HasFiniteRange) (hSmall : ‖1 - A.comp B - Q‖ < 1) :
    ∃ R : F →L[ℂ] E, R.toLinearMap.IsRightQuasiInverse A.toLinearMap := by
  let D : (F →L[ℂ] F)ˣ := Units.oneSub (1 - A.comp B - Q) hSmall
  let V : F →L[ℂ] F := ↑D⁻¹
  let R : F →L[ℂ] E := B.comp V
  have hD : (D : F →L[ℂ] F) = A.comp B + Q := by
    simp only [D, Units.val_oneSub]
    abel
  have hSum : A.comp R + Q.comp V = ContinuousLinearMap.id ℂ F := by
    change A.comp (B.comp V) + Q.comp V = _
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.add_comp, ← hD]
    exact D.val_inv
  have hEq : A.comp R - ContinuousLinearMap.id ℂ F = -(Q.comp V) := by
    rw [← hSum]
    abel
  refine ⟨R, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mpr ?_⟩
  change (A.comp R - ContinuousLinearMap.id ℂ F).toLinearMap.HasFiniteRange
  rw [hEq]
  exact (hQ.comp_right V.toLinearMap).neg

omit [CompleteSpace E] [CompleteSpace F] in
/-- Continuous one-sided quasi-inverses combine into a two-sided
quasi-inverse, using equality modulo finite rank. -/
theorem isQuasiInverse_of_left_right
    {A : E →L[ℂ] F} {L R : F →L[ℂ] E}
    (hL : L.toLinearMap.IsLeftQuasiInverse A.toLinearMap)
    (hR : R.toLinearMap.IsRightQuasiInverse A.toLinearMap) :
    L.toLinearMap.IsQuasiInverse A.toLinearMap := by
  have hLR : L.toLinearMap ≈ R.toLinearMap := by
    calc
      _ = L.toLinearMap.comp LinearMap.id := by simp
      _ ≈ L.toLinearMap.comp (A.toLinearMap.comp R.toLinearMap) := by grw [hR.equiv]
      _ = (L.toLinearMap.comp A.toLinearMap).comp R.toLinearMap := by rw [LinearMap.comp_assoc]
      _ ≈ LinearMap.id.comp R.toLinearMap := by grw [hL.equiv]
      _ = R.toLinearMap := by simp
  exact ⟨hL, hR.congr hLR (Setoid.refl _)⟩

end ParametrixAlgebra

/-- Hilbert-space Atkinson implication: a bounded operator with two
compact parametrix errors is Fredholm. Compact approximation supplies the
finite-rank errors required by Mathlib's `IsQuasiInverse`. -/
theorem isFredholm_of_compact_parametrix {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (B : F →L[ℂ] E)
    (hLeft : IsCompactOperator (1 - B.comp A : E →L[ℂ] E))
    (hRight : IsCompactOperator (1 - A.comp B : F →L[ℂ] F)) : A.IsFredholm := by
  obtain ⟨P, hP, hPL⟩ := exists_finiteRank_approximation hLeft (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Q, hQ, hQR⟩ := exists_finiteRank_approximation hRight (by norm_num : (0 : ℝ) < 1)
  obtain ⟨L, hL⟩ := exists_leftQuasiInverse_of_finiteRank_error A B P hP hPL
  obtain ⟨R, hR⟩ := exists_rightQuasiInverse_of_finiteRank_error A B Q hQ hQR
  exact ContinuousLinearMap.IsFredholm.of_isQuasiInverse (isQuasiInverse_of_left_right hL hR)

/-- Every identity-minus-compact operator on a complex Hilbert space has
index zero, by the compact-parametrix criterion and the scalar homotopy. -/
theorem index_one_sub_compact_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {K : E →L[ℂ] E} (hK : IsCompactOperator K) : (1 - K).index = 0 := by
  let A : ℝ → E →L[ℂ] E := fun t => 1 - (t : ℂ) • K
  have hA (t : ℝ) : (A t).IsFredholm := by
    apply isFredholm_of_compact_parametrix (A t) (1 : E →L[ℂ] E)
    · simpa [A, ContinuousLinearMap.one_def] using hK.smul (t : ℂ)
    · simpa [A, ContinuousLinearMap.one_def] using hK.smul (t : ℂ)
  have hCont : Continuous A := by unfold A; fun_prop
  have hIndex : Continuous (fun t : ℝ => (A t).index) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hA t).index_continuousAt.comp hCont.continuousAt
  have hEq : (A 1).index = (A 0).index :=
    isPreconnected_univ.constant hIndex.continuousOn (mem_univ _) (mem_univ _)
  have hZero : (A 0).index = 0 := by
    simp only [A, Complex.ofReal_zero, zero_smul, sub_zero]
    change (LinearMap.id : E →ₗ[ℂ] E).index = 0
    exact LinearMap.index_id
  calc
    (1 - K).index = (A 1).index := by simp only [A, Complex.ofReal_one, one_smul]
    _ = (A 0).index := hEq
    _ = 0 := hZero

/-- The final finite-dimensional algebra step: injectivity and index zero
make a Fredholm operator bijective. -/
theorem bijective_of_isFredholm_index_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : E →L[ℂ] F} (hFred : A.IsFredholm) (hIndex : A.index = 0)
    (hInj : Function.Injective A) : Function.Bijective A := by
  refine ⟨hInj, ?_⟩
  let : A.range.CoFG := hFred.finite_coker
  have hDim : Module.finrank ℂ (F ⧸ A.range) = 0 := by
    have h := LinearMap.index_of_injective (f := A.toLinearMap) hInj
    rw [hIndex] at h
    omega
  let : Subsingleton (F ⧸ A.range) := Module.finrank_zero_iff.mp hDim
  intro y
  have hy : (Submodule.Quotient.mk y : F ⧸ A.range) = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero A.range).mp hy

/-- Fredholm index is constant along an operator-norm continuous family
on a preconnected parameter set. -/
theorem index_eq_on_preconnected_fredholm_family {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S : Set ℝ} {A : ℝ → E →L[ℂ] F} (hS : IsPreconnected S)
    (hCont : ContinuousOn A S) (hFred : ∀ t ∈ S, (A t).IsFredholm)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : (A s).index = (A t).index := by
  apply hS.constant (f := fun t => (A t).index) ?_ hs ht
  intro u hu
  exact (hFred u hu).index_continuousAt.comp_continuousWithinAt (hCont u hu)

/-- An actual compact parametrix family, one invertible reference point,
and injectivity at the target suffice for existence and uniqueness. All
operator and reconstruction obligations remain explicit in this interface. -/
theorem bijective_of_compact_parametrix_family {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S : Set ℝ} {A : ℝ → E →L[ℂ] F} {B : ℝ → F →L[ℂ] E}
    (hS : IsPreconnected S) (hCont : ContinuousOn A S)
    (hLeft : ∀ t ∈ S, IsCompactOperator (1 - (B t).comp (A t) : E →L[ℂ] E))
    (hRight : ∀ t ∈ S, IsCompactOperator (1 - (A t).comp (B t) : F →L[ℂ] F))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ S) (hReference : Function.Bijective (A t₀))
    (ht : t ∈ S) (hInjective : Function.Injective (A t)) : Function.Bijective (A t) := by
  have hFred (u : ℝ) (hu : u ∈ S) : (A u).IsFredholm :=
    isFredholm_of_compact_parametrix (A u) (B u) (hLeft u hu) (hRight u hu)
  apply bijective_of_isFredholm_index_zero (hFred t ht) ?_ hInjective
  exact (index_eq_on_preconnected_fredholm_family hS hCont hFred ht ht₀).trans
    (LinearMap.index_of_bijective hReference)

end PainleveOrthogonalSymplectic
