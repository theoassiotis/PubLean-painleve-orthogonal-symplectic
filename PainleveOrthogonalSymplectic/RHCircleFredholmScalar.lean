module

public import PainleveOrthogonalSymplectic.CircleCauchy
public import PainleveOrthogonalSymplectic.RHCompactFredholm
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic

/-!
Compactness of the commutators of the clockwise circle Cauchy operators
with scalar continuous symbols. The argument uses the finite number of
Fourier modes crossing the projection boundary under a monomial shift.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic
noncomputable section

variable (T : ℝ) [hT : Fact (0 < T)]

/-- Scalar essentially bounded functions on the same normalized parameter circle. -/
abbrev CircleLInf (T : ℝ) [hT : Fact (0 < T)] :=
  Lp ℂ ∞ (@AddCircle.haarAddCircle T hT)

private def circleLInfMultiplierAt (a : CircleLInf T) : CircleL2 T →L[ℂ] CircleL2 T :=
  (show CircleL2 T →ₗ[ℂ] CircleL2 T from
    { toFun := fun f => a • f
      map_add' := Lp.add_smul (r := 2) a
      map_smul' := fun c f => (Lp.smul_comm (r := 2) c a f).symm }).mkContinuous
    ‖a‖ (fun f => Lp.norm_smul_le a f)

private theorem norm_circleLInfMultiplierAt_le (a : CircleLInf T) :
    ‖circleLInfMultiplierAt T a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

private def circleLInfMultiplierLinear :
    CircleLInf T →ₗ[ℂ] (CircleL2 T →L[ℂ] CircleL2 T) where
  toFun := circleLInfMultiplierAt T
  map_add' a b := by
    ext1 f
    exact Lp.smul_add (r := 2) a b f
  map_smul' c a := by
    ext1 f
    exact Lp.smul_assoc (r := 2) c a f

/-- The continuous linear assignment from an (L^infty) symbol to its multiplication operator. -/
@[no_expose] def circleLInfMultiplier :
    CircleLInf T →L[ℂ] (CircleL2 T →L[ℂ] CircleL2 T) :=
  (circleLInfMultiplierLinear T).mkContinuous 1 (fun a => by
    change ‖circleLInfMultiplierAt T a‖ ≤ 1 * ‖a‖
    rw [one_mul]
    exact norm_circleLInfMultiplierAt_le T a)

theorem circleLInfMultiplier_apply (a : CircleLInf T) (f : CircleL2 T) :
    circleLInfMultiplier T a f = a • f := by
  unfold circleLInfMultiplier circleLInfMultiplierLinear circleLInfMultiplierAt
  rfl

theorem norm_circleLInfMultiplier_le : ‖circleLInfMultiplier T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  rw [one_mul]
  exact norm_circleLInfMultiplierAt_le T a

/-- The multiplication operator of a scalar continuous symbol on the parameter circle. -/
def circleContinuousMultiplier :
    C(AddCircle T, ℂ) →L[ℂ] (CircleL2 T →L[ℂ] CircleL2 T) :=
  (circleLInfMultiplier T).comp (ContinuousMap.toLp ∞ (@AddCircle.haarAddCircle T hT) ℂ)

theorem coeFn_circleContinuousMultiplier (a : C(AddCircle T, ℂ)) (f : CircleL2 T) :
    circleContinuousMultiplier T a f =ᵐ[@AddCircle.haarAddCircle T hT] fun x => a x * f x := by
  let g := ContinuousMap.toLp ∞ (@AddCircle.haarAddCircle T hT) ℂ a
  change circleLInfMultiplier T g f =ᵐ[_] _
  rw [circleLInfMultiplier_apply]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) g f,
    ContinuousMap.coeFn_toLp (@AddCircle.haarAddCircle T hT) a (p := ∞) (𝕜 := ℂ)] with x hprod hg
  change (g • f : CircleL2 T) x = g x * f x at hprod
  change g x = a x at hg
  rw [← hg]
  exact hprod

theorem norm_circleContinuousMultiplier_le : ‖circleContinuousMultiplier T‖ ≤ 1 := by
  have hLp : ‖(ContinuousMap.toLp ∞ (@AddCircle.haarAddCircle T hT) ℂ :
      C(AddCircle T, ℂ) →L[ℂ] CircleLInf T)‖ ≤ 1 := by
    simpa using
      (ContinuousMap.toLp_norm_le (p := ∞) (𝕜 := ℂ) (E := ℂ)
        (@AddCircle.haarAddCircle T hT))
  calc
    _ ≤ ‖circleLInfMultiplier T‖ *
        ‖(ContinuousMap.toLp ∞ (@AddCircle.haarAddCircle T hT) ℂ :
          C(AddCircle T, ℂ) →L[ℂ] CircleLInf T)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (norm_circleLInfMultiplier_le T) hLp (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

/-- Multiplication by the monomial of mode (m) shifts the Fourier mode by (m). -/
theorem circleContinuousMultiplier_apply_fourierLp (m n : ℤ) :
    circleContinuousMultiplier T (fourier m) (fourierLp 2 n) = fourierLp 2 (m + n) := by
  apply Lp.ext
  filter_upwards [coeFn_circleContinuousMultiplier T (fourier m) (fourierLp 2 n),
    coeFn_fourierLp (T := T) 2 n, coeFn_fourierLp (T := T) 2 (m + n)] with x hp hn hmn
  rw [hp, hmn, hn, fourier_add]

/-- The commutator of the clockwise exterior Cauchy projection with multiplication.
The assignment is continuous for the uniform norm on symbols and operator norm on (L^2). -/
@[no_expose] def circleCauchyPlusCommutator :
    C(AddCircle T, ℂ) →L[ℂ] (CircleL2 T →L[ℂ] CircleL2 T) :=
  let comp := ContinuousLinearMap.compL ℂ (CircleL2 T) (CircleL2 T) (CircleL2 T)
  let P := circleCauchyPlus T
  ((comp P) - (comp.flip P)).comp (circleContinuousMultiplier T)

theorem circleCauchyPlusCommutator_apply (a : C(AddCircle T, ℂ)) :
    circleCauchyPlusCommutator T a =
      (circleCauchyPlus T).comp (circleContinuousMultiplier T a) -
        (circleContinuousMultiplier T a).comp (circleCauchyPlus T) := by
  unfold circleCauchyPlusCommutator
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]

/-- The monomial commutator is supported on the modes that cross zero. -/
theorem circleCauchyPlusCommutator_apply_fourierLp (m n : ℤ) :
    circleCauchyPlusCommutator T (fourier m) (fourierLp 2 n) =
      ((if m + n < 0 then (1 : ℂ) else 0) - (if n < 0 then 1 else 0)) •
        fourierLp 2 (m + n) := by
  simp only [circleCauchyPlusCommutator_apply, sub_apply, ContinuousLinearMap.comp_apply,
    circleContinuousMultiplier_apply_fourierLp, circleCauchyPlus_apply_fourierLp]
  by_cases hn : n < 0 <;> by_cases hmn : m + n < 0 <;>
    simp [hn, hmn, circleContinuousMultiplier_apply_fourierLp]

private theorem dense_fourierLp_span :
    Dense (Submodule.span ℂ (Set.range (fourierLp (T := T) 2)) : Set (CircleL2 T)) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    span_fourierLp_closure_eq_top (by simp), Submodule.top_coe]

/-- The range of the monomial commutator is contained in the span of the
output indices between (min(0,m)) and (max(0,m)), excluding the upper endpoint. -/
theorem range_circleCauchyPlusCommutator_fourier_le (m : ℤ) :
    (circleCauchyPlusCommutator T (fourier m)).toLinearMap.range ≤
      Submodule.span ℂ (fourierLp (T := T) 2 ''
        (↑(Finset.Ico (min 0 m) (max 0 m)) : Set ℤ)) := by
  let S : Set ℤ := ↑(Finset.Ico (min 0 m) (max 0 m))
  let U : Submodule ℂ (CircleL2 T) := Submodule.span ℂ (fourierLp (T := T) 2 '' S)
  let A := circleCauchyPlusCommutator T (fourier m)
  let _ : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _ |>.image _)
  have hModes (n : ℤ) : A (fourierLp 2 n) ∈ U := by
    change circleCauchyPlusCommutator T (fourier m) (fourierLp 2 n) ∈ U
    rw [circleCauchyPlusCommutator_apply_fourierLp]
    have hMode (hk : min 0 m ≤ m + n ∧ m + n < max 0 m) : fourierLp 2 (m + n) ∈ U := by
      apply Submodule.subset_span
      exact ⟨m + n, Finset.mem_Ico.mpr hk, rfl⟩
    by_cases hn : n < 0
    · by_cases hmn : m + n < 0
      · simp [hn, hmn]
      · exact U.smul_mem _ (hMode (by omega))
    · by_cases hmn : m + n < 0
      · exact U.smul_mem _ (hMode (by omega))
      · simp [hn, hmn]
  have hSpan : Submodule.span ℂ (Set.range (fourierLp (T := T) 2)) ≤ U.comap A.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hModes n)
  have hClosed : IsClosed (A ⁻¹' (U : Set (CircleL2 T))) :=
    U.closed_of_finiteDimensional.preimage A.continuous
  have hImage (f : CircleL2 T) : A f ∈ U :=
    closure_minimal (show (Submodule.span ℂ (Set.range (fourierLp (T := T) 2)) : Set _)
      ⊆ A ⁻¹' (U : Set (CircleL2 T)) from hSpan) hClosed (dense_fourierLp_span T f)
  rintro _ ⟨f, rfl⟩
  exact hImage f

/-- Every monomial commutator is finite rank. -/
theorem hasFiniteRange_circleCauchyPlusCommutator_fourier (m : ℤ) :
    (circleCauchyPlusCommutator T (fourier m)).toLinearMap.HasFiniteRange := by
  let S : Finset ℤ := Finset.Ico (min 0 m) (max 0 m)
  let _ : FiniteDimensional ℂ (Submodule.span ℂ (fourierLp (T := T) 2 '' (S : Set ℤ))) :=
    FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image _)
  exact LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp
    (Submodule.finiteDimensional_of_le (range_circleCauchyPlusCommutator_fourier_le T m)))

private theorem isCompactOperator_circle_of_hasFiniteRange (A : CircleL2 T →L[ℂ] CircleL2 T)
    (hA : A.toLinearMap.HasFiniteRange) : IsCompactOperator A := by
  let U := A.toLinearMap.range
  let _ : FiniteDimensional ℂ U := Module.Finite.iff_fg.mpr hA.fg_range
  let B := A.codRestrict U (fun f => ⟨f, rfl⟩)
  have hB : IsCompactOperator B := isCompactOperator_of_locallyCompactSpace_dom B
  exact hB.clm_comp U.subtypeL

theorem isCompactOperator_circleCauchyPlusCommutator_fourier (m : ℤ) :
    IsCompactOperator (circleCauchyPlusCommutator T (fourier m)) :=
  isCompactOperator_circle_of_hasFiniteRange T _ (hasFiniteRange_circleCauchyPlusCommutator_fourier T m)

private theorem dense_fourier_symbol_span :
    Dense (Submodule.span ℂ (Set.range (@fourier T)) : Set C(AddCircle T, ℂ)) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    span_fourier_closure_eq_top, Submodule.top_coe]

/-- The scalar Cauchy commutator is compact for every continuous symbol.
Trigonometric polynomials are uniformly dense and the monomial commutators
have finite rank. -/
theorem isCompactOperator_circleCauchyPlusCommutator (a : C(AddCircle T, ℂ)) :
    IsCompactOperator (circleCauchyPlusCommutator T a) := by
  let A := circleCauchyPlusCommutator T
  let K := compactOperator (RingHom.id ℂ) (CircleL2 T) (CircleL2 T)
  have hSpan : Submodule.span ℂ (Set.range (@fourier T)) ≤ K.comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    exact isCompactOperator_circleCauchyPlusCommutator_fourier T m
  have hClosed : IsClosed {a | IsCompactOperator (A a)} :=
    isClosed_setOfPred_isCompactOperator.preimage A.continuous
  exact closure_minimal (show (Submodule.span ℂ (Set.range (@fourier T)) : Set C(AddCircle T, ℂ))
    ⊆ {a | IsCompactOperator (A a)} from hSpan) hClosed (dense_fourier_symbol_span T a)

/-- The two clockwise boundary operators have the same commutator since their
difference is the identity. -/
theorem circleCauchyMinus_commutator_eq_plus (a : C(AddCircle T, ℂ)) :
    (circleCauchyMinus T).comp (circleContinuousMultiplier T a) -
      (circleContinuousMultiplier T a).comp (circleCauchyMinus T) =
      circleCauchyPlusCommutator T a := by
  have hP : circleCauchyPlus T = circleCauchyMinus T + ContinuousLinearMap.id ℂ (CircleL2 T) := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (circleCauchyPlus_sub_circleCauchyMinus T)
  rw [circleCauchyPlusCommutator_apply, hP]
  ext1 f
  simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, map_add, add_sub_add_right_eq_sub]

theorem isCompactOperator_circleCauchyMinus_commutator (a : C(AddCircle T, ℂ)) :
    IsCompactOperator ((circleCauchyMinus T).comp (circleContinuousMultiplier T a) -
      (circleContinuousMultiplier T a).comp (circleCauchyMinus T)) := by
  rw [circleCauchyMinus_commutator_eq_plus]
  exact isCompactOperator_circleCauchyPlusCommutator T a

end
end PainleveOrthogonalSymplectic
