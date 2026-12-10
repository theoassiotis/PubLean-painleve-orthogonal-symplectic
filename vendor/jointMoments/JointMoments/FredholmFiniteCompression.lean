import JointMoments.FredholmFiniteRank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The finite matrix compression and exterior-mark algebra in Bufetov,
Proposition 2.7. No positivity or symmetry hypothesis enters the determinant
ratio. The transformed feature family and its signed moments are literal
finite sums and Bochner integrals. -/

open Matrix MeasureTheory Set
open scoped BigOperators Ring
namespace JointMoments
noncomputable section

/-- Factoring an invertible finite matrix from a perturbed determinant. -/
theorem det_add_div_det_eq_det_one_add_inverse_mul {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A T : Matrix ι ι ℝ) (hA : IsUnit A) :
    (A + T).det / A.det = (1 + A⁻¹ʳ * T).det := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [← Matrix.nonsing_inv_eq_ringInverse]
  have hfactor : A + T = A * (1 + A⁻¹ * T) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hdet, Matrix.one_mul]
  rw [hfactor, Matrix.det_mul]
  field_simp [hdet.ne_zero]

/-- The exterior-cut determinant ratio, with the inverse on the left. -/
theorem det_exterior_ratio_eq_det_one_add_inverse_mul {ι : Type*}
    [Fintype ι] [DecidableEq ι] (C T : Matrix ι ι ℝ) (hC : IsUnit (1 - C)) :
    (1 + T - C).det / (1 - C).det = (1 + (1 - C)⁻¹ʳ * T).det := by
  rw [show 1 + T - C = (1 - C) + T by abel]
  exact det_add_div_det_eq_det_one_add_inverse_mul (1 - C) T hC

/-- The cyclic version has the inverse on the right. -/
theorem det_exterior_ratio_eq_det_one_add_mul_inverse {ι : Type*}
    [Fintype ι] [DecidableEq ι] (C T : Matrix ι ι ℝ) (hC : IsUnit (1 - C)) :
    (1 + T - C).det / (1 - C).det = (1 + T * (1 - C)⁻¹ʳ).det := by
  rw [det_exterior_ratio_eq_det_one_add_inverse_mul C T hC]
  exact Matrix.det_one_add_mul_comm _ _

/-- A finite linear transformation of an actual feature family. -/
def finiteCompressionFeature {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (u : ι → ℝ → ℝ) (i : ι) (x : ℝ) : ℝ :=
  ∑ j, B i j * u j x

/-- The signed paired feature moment; the two feature families need not agree. -/
def finiteCompressionMomentMatrix {ι : Type*}
    (u v : ι → ℝ → ℝ) (q : ℝ → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ x, q x * (u i x * v j x)

theorem measurable_finiteCompressionFeature {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) {u : ι → ℝ → ℝ} (hu : ∀ i, Measurable (u i)) (i : ι) :
    Measurable (finiteCompressionFeature B u i) := by
  classical
  exact Finset.measurable_fun_sum _ (fun j _ => (hu j).const_mul _)

/-- Signed mixed weighted products are integrable whenever the two weighted
squares are integrable. -/
theorem integrable_marked_pair_of_weighted_sq {q f g : ℝ → ℝ}
    (hq : Measurable q) (hf : Measurable f) (hg : Measurable g)
    (hfI : Integrable (fun x => |q x| * f x ^ 2))
    (hgI : Integrable (fun x => |q x| * g x ^ 2)) :
    Integrable (fun x => q x * (f x * g x)) := by
  refine (hfI.add hgI).mono' ((hq.mul (hf.mul hg)).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hfg : |f x| * |g x| ≤ f x ^ 2 + g x ^ 2 := by
      nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x),
        sq_nonneg (f x), sq_nonneg (g x)]
    simpa only [Pi.add_apply, mul_add] using mul_le_mul_of_nonneg_left hfg (abs_nonneg (q x))

/-- The transformed family's weighted square is bounded by a finite sum
of the original weighted squares, by finite Cauchy–Schwarz. -/
theorem integrable_weighted_sq_finiteCompressionFeature {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) {u : ι → ℝ → ℝ} {q : ℝ → ℝ}
    (hq : Measurable q) (hu : ∀ i, Measurable (u i))
    (hI : ∀ i, Integrable (fun x => |q x| * u i x ^ 2)) (i : ι) :
    Integrable (fun x => |q x| * finiteCompressionFeature B u i x ^ 2) := by
  classical
  have hsum : Integrable (fun x => ∑ j, |q x| * u j x ^ 2) :=
    integrable_finsetSum _ (fun j _ => hI j)
  refine (hsum.const_mul (∑ j, B i j ^ 2)).mono'
    ((hq.norm.mul ((measurable_finiteCompressionFeature B hu i).pow_const 2)).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |q x| * finiteCompressionFeature B u i x ^ 2)]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B i j) (fun j => u j x)
    calc
      _ ≤ |q x| * ((∑ j, B i j ^ 2) * ∑ j, u j x ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (abs_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring

/-- Integration commutes with the literal finite feature transformation. -/
theorem integral_finiteCompressionFeature_pair {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (u v : ι → ℝ → ℝ) (q : ℝ → ℝ)
    (hI : ∀ a j, Integrable (fun x => q x * (u a x * v j x))) (i j : ι) :
    (∫ x, q x * (finiteCompressionFeature B u i x * v j x)) =
      (B * finiteCompressionMomentMatrix u v q) i j := by
  classical
  have he (x : ℝ) : q x * (finiteCompressionFeature B u i x * v j x) =
      ∑ a, B i a * (q x * (u a x * v j x)) := by
    unfold finiteCompressionFeature
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => (hI a j).const_mul _)]
  simp only [integral_const_mul, Matrix.mul_apply, finiteCompressionMomentMatrix]

/-- The full transformed paired moment matrix is exactly the matrix product. -/
theorem finiteCompressionMomentMatrix_transform_left {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (u v : ι → ℝ → ℝ) (q : ℝ → ℝ)
    (hI : ∀ a j, Integrable (fun x => q x * (u a x * v j x))) :
    finiteCompressionMomentMatrix (finiteCompressionFeature B u) v q =
      B * finiteCompressionMomentMatrix u v q := by
  ext i j
  exact integral_finiteCompressionFeature_pair B u v q hI i j

/-- The literal exterior mark: it kills a configuration if an exterior
point occurs and otherwise retains the interior mark. -/
def finiteExteriorMark (E : Set ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  by classical exact if x ∈ E then -1 else q x

theorem measurable_finiteExteriorMark {E : Set ℝ} (hE : MeasurableSet E)
    {q : ℝ → ℝ} (hq : Measurable q) : Measurable (finiteExteriorMark E q) := by
  classical
  exact Measurable.ite hE measurable_const hq

/-- The exterior-marked pair is genuinely Bochner integrable. -/
theorem integrable_finiteExteriorMark_pair {q f g : ℝ → ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (hqE : ∀ x ∈ E, q x = 0)
    (hqI : Integrable (fun x => q x * (f x * g x)))
    (hEI : IntegrableOn (fun x => f x * g x) E) :
    Integrable (fun x => finiteExteriorMark E q x * (f x * g x)) := by
  have he : (fun x => finiteExteriorMark E q x * (f x * g x)) =
      (fun x => q x * (f x * g x)) - E.indicator (fun x => f x * g x) := by
    funext x
    by_cases hx : x ∈ E
    · simp [finiteExteriorMark, hx, hqE x hx]
    · simp [finiteExteriorMark, hx]
  rw [he]
  exact hqI.sub ((integrable_indicator_iff hE).mpr hEI)

/-- Exterior support and interior support produce the signed difference
of the interior moment and the exterior compression. -/
theorem finiteCompressionMomentMatrix_exteriorMark {ι : Type*}
    (u : ι → ℝ → ℝ) (q : ℝ → ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (hqE : ∀ x ∈ E, q x = 0)
    (hqI : ∀ i j, Integrable (fun x => q x * (u i x * u j x)))
    (hEI : ∀ i j, IntegrableOn (fun x => u i x * u j x) E) :
    finiteCompressionMomentMatrix u u (finiteExteriorMark E q) =
      finiteCompressionMomentMatrix u u q - Matrix.of (fun i j => ∫ x in E, u i x * u j x) := by
  ext i j
  have he (x : ℝ) : finiteExteriorMark E q x * (u i x * u j x) =
      q x * (u i x * u j x) - E.indicator (fun x => u i x * u j x) x := by
    by_cases hx : x ∈ E
    · simp [finiteExteriorMark, hx, hqE x hx]
    · simp [finiteExteriorMark, hx]
  change (∫ x, finiteExteriorMark E q x * (u i x * u j x)) = _
  simp_rw [he]
  rw [integral_sub (hqI i j) ((integrable_indicator_iff hE).mpr (hEI i j)), integral_indicator hE]
  rfl

/-- In particular, the exterior void mark has moment matrix `-C`. -/
theorem finiteCompressionMomentMatrix_voidMark {ι : Type*}
    (u : ι → ℝ → ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : ∀ i j, IntegrableOn (fun x => u i x * u j x) E) :
    finiteCompressionMomentMatrix u u (finiteExteriorMark E (fun _ => 0)) =
      -Matrix.of (fun i j => ∫ x in E, u i x * u j x) := by
  rw [finiteCompressionMomentMatrix_exteriorMark u (fun _ => 0) hE
    (fun _ _ => rfl) (fun _ _ => by simp) hEI]
  have hzero : finiteCompressionMomentMatrix u u (fun _ => 0) = 0 := by
    ext i j
    simp [finiteCompressionMomentMatrix]
  rw [hzero, zero_sub]

/-- The finite exterior void series has a nonzero denominator whenever
its actual exterior compression factor is a unit. -/
theorem tsum_annularFredholmTerm_finiteVoidMark_ne_zero {n : ℕ}
    (u : Fin n → ℝ → ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : ∀ i j, IntegrableOn (fun x => u i x * u j x) E)
    (hC : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.of (fun i j => ∫ x in E, u i x * u j x))) :
    (∑' k, annularFredholmTerm (finiteFeatureKernel u) (finiteExteriorMark E (fun _ => 0)) k) ≠ 0 := by
  rw [tsum_annularFredholmTerm_finiteFeatureKernel u _
    (fun i j => integrable_finiteExteriorMark_pair hE (fun _ _ => rfl)
      (by simp) (hEI i j))]
  have hm : finiteFeatureMomentMatrix u (finiteExteriorMark E (fun _ => 0)) =
      -Matrix.of (fun i j => ∫ x in E, u i x * u j x) :=
    finiteCompressionMomentMatrix_voidMark u hE hEI
  rw [hm, ← sub_eq_add_neg]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero

/-- The literal finite signed Fredholm ratio for the exterior void mark.
The conditioned kernel on the right is the actual finite sum with inverse
compression matrix inserted in its second feature slot. -/
theorem tsum_annularFredholmTerm_finiteExteriorMark_ratio {n : ℕ}
    (u : Fin n → ℝ → ℝ) (q : ℝ → ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (hqE : ∀ x ∈ E, q x = 0)
    (hqI : ∀ i j, Integrable (fun x => q x * (u i x * u j x)))
    (hEI : ∀ i j, IntegrableOn (fun x => u i x * u j x) E)
    (hC : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.of (fun i j => ∫ x in E, u i x * u j x))) :
    (∑' k, annularFredholmTerm (finiteFeatureKernel u) (finiteExteriorMark E q) k) /
      (∑' k, annularFredholmTerm (finiteFeatureKernel u) (finiteExteriorMark E (fun _ => 0)) k) =
      ∑' k, annularFredholmTerm
        (fun p => ∑ i, u i p.1 *
          (∑ j, (((1 : Matrix (Fin n) (Fin n) ℝ) -
            Matrix.of (fun a b => ∫ x in E, u a x * u b x))⁻¹ʳ) i j * u j p.2)) q k := by
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => ∫ x in E, u i x * u j x)
  let T := finiteFeatureMomentMatrix u q
  have hmark : finiteFeatureMomentMatrix u (finiteExteriorMark E q) = T - C :=
    finiteCompressionMomentMatrix_exteriorMark u q hE hqE hqI hEI
  have hvoid : finiteFeatureMomentMatrix u (finiteExteriorMark E (fun _ => 0)) = -C :=
    finiteCompressionMomentMatrix_voidMark u hE hEI
  rw [tsum_annularFredholmTerm_finiteFeatureKernel u _
      (fun i j => integrable_finiteExteriorMark_pair hE hqE (hqI i j) (hEI i j)),
    tsum_annularFredholmTerm_finiteFeatureKernel u _
      (fun i j => integrable_finiteExteriorMark_pair hE (fun _ _ => rfl) (by simp) (hEI i j)),
    tsum_annularFredholmTerm_matrixTransformedFeature _ u q hqI, hmark, hvoid]
  simpa only [C, T, sub_eq_add_neg, add_assoc] using
    det_exterior_ratio_eq_det_one_add_inverse_mul C T hC


end
end JointMoments
