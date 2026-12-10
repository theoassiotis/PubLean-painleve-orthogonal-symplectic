module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Order.Interval.Set.Infinite

/-! Characteristic-polynomial evaluation moments determine the law of the real coefficients
on a compact set. The evaluation products generate a point-separating algebra. -/

open MeasureTheory Set

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- Evaluate a polynomial from its coefficient vector, including its constant term. -/
def coefficientEvaluation {d : ℕ} (c : Fin (d + 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ i, c i * z ^ i.val

theorem continuous_coefficientEvaluation {d : ℕ} (z : ℝ) :
    Continuous (fun c : Fin (d + 1) → ℝ => coefficientEvaluation c z) := by
  unfold coefficientEvaluation
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

private def coefficientPolynomial {d : ℕ} (c : Fin (d + 1) → ℝ) : Polynomial ℝ :=
  ∑ i, Polynomial.monomial i.val (c i)

private theorem coefficientPolynomial_coeff {d : ℕ} (c : Fin (d + 1) → ℝ)
    (i : Fin (d + 1)) : (coefficientPolynomial c).coeff i.val = c i := by
  simp only [coefficientPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem coefficientPolynomial_eval {d : ℕ} (c : Fin (d + 1) → ℝ) (z : ℝ) :
    (coefficientPolynomial c).eval z = coefficientEvaluation c z := by
  simp [coefficientPolynomial, coefficientEvaluation, Polynomial.eval_finsetSum]

/-- Real polynomial evaluation at all positive nodes separates coefficient vectors. -/
theorem eq_of_coefficientEvaluation_eq {d : ℕ} {c e : Fin (d + 1) → ℝ}
    (h : ∀ z : ℝ, 0 < z → coefficientEvaluation c z = coefficientEvaluation e z) :
    c = e := by
  have he : coefficientPolynomial c = coefficientPolynomial e := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact (Set.Ioi_infinite 0).mono
      (fun z hz => by simpa only [Set.mem_ofPred_eq, coefficientPolynomial_eval] using h z hz)
  funext i
  simpa only [coefficientPolynomial_coeff] using congrArg (fun p : Polynomial ℝ => p.coeff i.val) he

private def compactIntegral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    C(X, ℝ) →L[ℝ] ℝ :=
  (show C(X, ℝ) →ₗ[ℝ] ℝ from
    { toFun f := ∫ x, f x ∂μ
      map_add' f g := integral_add ((BoundedContinuousFunction.mkOfCompact f).integrable μ)
        ((BoundedContinuousFunction.mkOfCompact g).integrable μ)
      map_smul' c f := integral_const_mul c f }).mkContinuous (μ.real Set.univ)
    (fun f => (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_mul_norm μ)

private theorem measure_eq_of_integral_products {X Z : Type*} [TopologicalSpace X]
    [CompactSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (eval : Z → C(X, ℝ)) (hsep : ∀ ⦃x y : X⦄, x ≠ y → ∃ z, eval z x ≠ eval z y)
    (htest : ∀ (k : ℕ) (z : Fin k → Z),
      (∫ x, ∏ i, eval (z i) x ∂μ) = ∫ x, ∏ i, eval (z i) x ∂ν) : μ = ν := by
  classical
  let A := Algebra.adjoin ℝ (Set.range eval)
  let L := compactIntegral μ - compactIntegral ν
  have hAsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨z, hz⟩ := hsep hxy
    exact ⟨eval z, ⟨eval z, Algebra.subset_adjoin (Set.mem_range_self z), rfl⟩, hz⟩
  have hker : A.toSubmodule ≤ L.toLinearMap.ker := by
    unfold A
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro g hg
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
    have hnode (i : Fin l.length) : ∃ z, eval z = l.get i :=
      hl (l.get i) (List.get_mem _ i)
    choose z hz using hnode
    have heq : l.prod = ∏ i, eval (z i) := by
      calc
        l.prod = (List.ofFn l.get).prod := by rw [List.ofFn_get]
        _ = ∏ i, l.get i := List.prod_ofFn
        _ = _ := Finset.prod_congr rfl (fun i _ => (hz i).symm)
    rw [SetLike.mem_coe, LinearMap.mem_ker, heq]
    change (∫ x, (∏ i, eval (z i)) x ∂μ) - (∫ x, (∏ i, eval (z i)) x ∂ν) = 0
    simp only [ContinuousMap.prod_apply, sub_eq_zero]
    exact htest _ z
  have hclosed : IsClosed {f : C(X, ℝ) | L f = 0} := isClosed_eq L.continuous continuous_const
  have hcl : closure (A : Set C(X, ℝ)) ⊆ {f | L f = 0} := by
    apply closure_minimal _ hclosed
    exact fun _ hf => hker hf
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf : f.toContinuousMap ∈ closure (A : Set C(X, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hAsep _
  exact sub_eq_zero.mp (hcl hf)

/-- If two finite coefficient measures on a compact set give the same integrals of
all products of evaluations at positive real nodes, the measures are equal.
The empty product tests equality of the total masses. -/
theorem measure_eq_of_integral_coefficientEvaluations {d : ℕ} {K : Set (Fin (d + 1) → ℝ)}
    (hK : IsCompact K) {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (htest : ∀ (k : ℕ) (z : Fin k → ℝ), (∀ i, 0 < z i) →
      (∫ c : K, ∏ i, coefficientEvaluation c.val (z i) ∂μ) =
        ∫ c : K, ∏ i, coefficientEvaluation c.val (z i) ∂ν) : μ = ν := by
  let _ := isCompact_iff_compactSpace.mp hK
  let eval (z : Ioi (0 : ℝ)) : C(K, ℝ) :=
    ⟨fun c => coefficientEvaluation c.val z.val,
      (continuous_coefficientEvaluation z.val).comp continuous_subtype_val⟩
  refine measure_eq_of_integral_products eval ?_ (fun k z => htest k (fun i => (z i).val) (fun i => (z i).prop))
  intro c e hce
  by_contra! he
  apply hce
  apply Subtype.ext
  exact eq_of_coefficientEvaluation_eq (fun z hz => he ⟨z, hz⟩)

/-- The pushforward laws of real characteristic coefficients agree if the coefficient maps
take values in a common compact set and agree on products of positive-node evaluations. -/
theorem map_eq_of_integral_coefficientEvaluations {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {d : ℕ} {K : Set (Fin (d + 1) → ℝ)} (hK : IsCompact K)
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → Fin (d + 1) → ℝ} {g : β → Fin (d + 1) → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfK : ∀ x, f x ∈ K) (hgK : ∀ y, g y ∈ K)
    (htest : ∀ (k : ℕ) (z : Fin k → ℝ), (∀ i, 0 < z i) →
      (∫ x, ∏ i, coefficientEvaluation (f x) (z i) ∂μ) =
        ∫ y, ∏ i, coefficientEvaluation (g y) (z i) ∂ν) :
    μ.map f = ν.map g := by
  let fK : α → K := fun x => ⟨f x, hfK x⟩
  let gK : β → K := fun y => ⟨g y, hgK y⟩
  have hfK' : Measurable fK := hf.subtype_mk
  have hgK' : Measurable gK := hg.subtype_mk
  have hmap : μ.map fK = ν.map gK := by
    apply measure_eq_of_integral_coefficientEvaluations hK
    intro k z hz
    have htestCont : Continuous (fun c : K => ∏ i, coefficientEvaluation c.val (z i)) :=
      continuous_finsetProd _ (fun i _ => (continuous_coefficientEvaluation (z i)).comp continuous_subtype_val)
    rw [integral_map hfK'.aemeasurable htestCont.aestronglyMeasurable,
      integral_map hgK'.aemeasurable htestCont.aestronglyMeasurable]
    exact htest k z hz
  calc
    μ.map f = (μ.map fK).map Subtype.val := (Measure.map_map measurable_subtype_coe hfK').symm
    _ = (ν.map gK).map Subtype.val := congrArg (Measure.map Subtype.val) hmap
    _ = ν.map g := Measure.map_map measurable_subtype_coe hgK'

/-- Complex determinant-product integrals at positive real nodes determine the
real coefficient law when both characteristic polynomials have real coefficients. -/
theorem map_eq_of_integral_characteristicProducts {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {d : ℕ} {K : Set (Fin (d + 1) → ℝ)} (hK : IsCompact K)
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → Fin (d + 1) → ℝ} {g : β → Fin (d + 1) → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfK : ∀ x, f x ∈ K) (hgK : ∀ y, g y ∈ K)
    {χ : α → ℝ → ℂ} {ψ : β → ℝ → ℂ}
    (hχ : ∀ x z, 0 < z → χ x z = (coefficientEvaluation (f x) z : ℂ))
    (hψ : ∀ y z, 0 < z → ψ y z = (coefficientEvaluation (g y) z : ℂ))
    (htest : ∀ (k : ℕ) (z : Fin k → ℝ), (∀ i, 0 < z i) →
      (∫ x, ∏ i, χ x (z i) ∂μ) = ∫ y, ∏ i, ψ y (z i) ∂ν) :
    μ.map f = ν.map g := by
  apply map_eq_of_integral_coefficientEvaluations hK hf hg hfK hgK
  intro k z hz
  have hχz (x : α) (i : Fin k) := hχ x (z i) (hz i)
  have hψz (y : β) (i : Fin k) := hψ y (z i) (hz i)
  have h := htest k z hz
  simp_rw [hχz, hψz, ← Complex.ofReal_prod, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

end SymplecticOrthogonal
