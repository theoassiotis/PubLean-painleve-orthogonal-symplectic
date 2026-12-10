import CauchyMoments.PseudoJacobiNorm
import CauchyMoments.OrthogonalEnsemble
import ExchangeableArrays.CauchyLaw
import ExchangeableArrays.PseudoJacobiNormFullRange
import ExchangeableArrays.NewtonLimits
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Finite orthogonal-polynomial covariance, proved by determinant expansion.
The hypotheses below are the actual pair integrals of the supplied measure.
-/

open MeasureTheory Matrix Finset
open scoped BigOperators

namespace ExchangeableArrays
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem real_det_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  rfl

private theorem integrable_real_det_rows {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → Fin n → X → ℝ) (hf : ∀ i j, Integrable (f i j) (μ i)) :
    Integrable (fun x : Fin n → X => Matrix.det (fun i j => f i j (x i))) (Measure.pi μ) := by
  simp only [real_det_columns]
  apply integrable_finsetSum
  intro σ _
  exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

private theorem integral_real_det_rows {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → Fin n → X → ℝ) (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ x : Fin n → X, Matrix.det (fun i j => f i j (x i)) ∂Measure.pi μ) =
      Matrix.det (fun i j => ∫ t, f i j t ∂μ i) := by
  simp only [real_det_columns]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · intro σ _
    exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

/-- Real Andréief, with explicit pair integrability. -/
theorem real_andreief {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f g : Fin n → X → ℝ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) μ) :
    (∫ x : Fin n → X,
      Matrix.det (fun i j => f j (x i)) * Matrix.det (fun i j => g j (x i))
      ∂Measure.pi (fun _ => μ)) =
      (n.factorial : ℝ) * Matrix.det (fun i j => ∫ t, f i t * g j t ∂μ) := by
  classical
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ t, f i t * g j t ∂μ
  have hm (σ : Equiv.Perm (Fin n)) (x : Fin n → X) :
      (∏ i, f (σ i) (x i)) * Matrix.det (fun i j => g j (x i)) =
        Matrix.det (fun i j => f (σ i) (x i) * g j (x i)) :=
    (Matrix.det_mul_column _ _).symm
  have hi (σ : Equiv.Perm (Fin n)) : Integrable (fun x : Fin n → X =>
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * Matrix.det (fun i j => f (σ i) (x i) * g j (x i)))
      (Measure.pi (fun _ => μ)) :=
    (integrable_real_det_rows (fun _ => μ) (fun i j t => f (σ i) t * g j t)
      (fun i j => hfg (σ i) j)).const_mul _
  have hex (x : Fin n → X) :
      Matrix.det (fun i j => f j (x i)) * Matrix.det (fun i j => g j (x i)) =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          Matrix.det (fun i j => f (σ i) (x i) * g j (x i)) := by
    rw [real_det_columns (fun i j => f j (x i)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_assoc, hm]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun σ _ => hi σ)]
  simp only [integral_const_mul]
  have ht (σ : Equiv.Perm (Fin n)) :
      (∫ x : Fin n → X, Matrix.det (fun i j => f (σ i) (x i) * g j (x i))
        ∂Measure.pi (fun _ => μ)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * G.det := by
    rw [integral_real_det_rows _ _ (fun i j => hfg (σ i) j)]
    exact Matrix.det_permute σ G
  simp_rw [ht]
  have hs (σ : Equiv.Perm (Fin n)) : ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * G.det) = G.det := by
    rw [← mul_assoc, ← Int.cast_mul]
    simp
  simp only [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rfl

/-- The determinant obtained by adding the evaluation at `z` as its first row. -/
def appendedEvaluationDet {N : ℕ} {X : Type*} (f : Fin (N+1) → X → ℝ)
    (z : X) (x : Fin N → X) : ℝ :=
  Matrix.det (fun i j : Fin (N+1) => f j ((Fin.cons z x : Fin (N+1) → X) i))

def omittedEvaluationDet {N : ℕ} {X : Type*} (f : Fin (N+1) → X → ℝ)
    (j : Fin (N+1)) (x : Fin N → X) : ℝ :=
  Matrix.det (fun i a : Fin N => f (j.succAbove a) (x i))

theorem appendedEvaluationDet_expansion {N : ℕ} {X : Type*}
    (f : Fin (N+1) → X → ℝ) (z : X) (x : Fin N → X) :
    appendedEvaluationDet f z x =
      ∑ j : Fin (N+1), (-1 : ℝ)^j.val * f j z * omittedEvaluationDet f j x := by
  rw [appendedEvaluationDet, Matrix.det_succ_row_zero]
  rfl

private theorem integrable_omitted_product {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : Fin (N+1) → X → ℝ)
    (hi : ∀ i j, Integrable (fun x => f i x * f j x) μ) (a b : Fin (N+1)) :
    Integrable (fun x : Fin N → X => omittedEvaluationDet f a x * omittedEvaluationDet f b x)
      (Measure.pi (fun _ => μ)) := by
  classical
  unfold omittedEvaluationDet
  rw [show (fun x : Fin N → X =>
      Matrix.det (fun i j : Fin N => f (a.succAbove j) (x i)) *
        Matrix.det (fun i j : Fin N => f (b.succAbove j) (x i))) =
      fun x => ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        Matrix.det (fun i j : Fin N => f (a.succAbove (σ i)) (x i) * f (b.succAbove j) (x i)) by
    funext x
    rw [real_det_columns (fun i j : Fin N => f (a.succAbove j) (x i)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_assoc, ← Matrix.det_mul_column]
    rfl]
  apply integrable_finsetSum
  intro σ _
  exact (integrable_real_det_rows (fun _ => μ) _
    (fun i j => hi (a.succAbove (σ i)) (b.succAbove j))).const_mul _

private theorem omitted_gram_det {N : ℕ} (h : Fin (N+1) → ℝ) (a b : Fin (N+1)) :
    Matrix.det (Matrix.of fun i j : Fin N => if a.succAbove i = b.succAbove j then h (a.succAbove i) else 0) =
      if a = b then ∏ i : Fin N, h (a.succAbove i) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    have hm : (Matrix.of fun i j : Fin N =>
        if a.succAbove i = a.succAbove j then h (a.succAbove i) else 0) =
        Matrix.diagonal (fun i => h (a.succAbove i)) := by
      ext i j
      simp [Matrix.diagonal, Fin.succAbove_right_injective.eq_iff]
    rw [hm, Matrix.det_diagonal]
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    change (if a.succAbove i = b.succAbove j then h (a.succAbove i) else 0) = 0
    rw [hi]
    exact ite_eq_right (Ne.symm (Fin.succAbove_ne b j))

/-- The unnormalised two-characteristic covariance identity. It uses only
the concrete pair integrals, and includes rank zero without an exceptional convention. -/
theorem integral_appendedEvaluationDet_mul {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : Fin (N+1) → X → ℝ) (h : Fin (N+1) → ℝ)
    (hi : ∀ i j, Integrable (fun x => f i x * f j x) μ)
    (ho : ∀ i j, (∫ x, f i x * f j x ∂μ) = if i = j then h i else 0) (z w : X) :
    Integrable (fun x : Fin N → X => appendedEvaluationDet f z x * appendedEvaluationDet f w x)
      (Measure.pi (fun _ => μ)) ∧
    (∫ x : Fin N → X, appendedEvaluationDet f z x * appendedEvaluationDet f w x
      ∂Measure.pi (fun _ => μ)) =
      (N.factorial : ℝ) * ∑ j : Fin (N+1), f j z * f j w *
        ∏ i : Fin N, h (j.succAbove i) := by
  classical
  have he (x : Fin N → X) : appendedEvaluationDet f z x * appendedEvaluationDet f w x =
      ∑ a : Fin (N+1), ∑ b : Fin (N+1),
        ((-1 : ℝ)^a.val * f a z * ((-1 : ℝ)^b.val * f b w)) *
          (omittedEvaluationDet f a x * omittedEvaluationDet f b x) := by
    rw [appendedEvaluationDet_expansion, appendedEvaluationDet_expansion, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hint (a b : Fin (N+1)) := (integrable_omitted_product μ f hi a b).const_mul
    ((-1 : ℝ)^a.val * f a z * ((-1 : ℝ)^b.val * f b w))
  constructor
  · simp_rw [he]
    exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))
  · simp_rw [he]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))]
    simp_rw [integral_finsetSum _ (fun b _ => hint _ b), integral_const_mul]
    have hpair (a b : Fin (N+1)) :
        (∫ x : Fin N → X, omittedEvaluationDet f a x * omittedEvaluationDet f b x
          ∂Measure.pi (fun _ => μ)) =
          (N.factorial : ℝ) * if a = b then ∏ i : Fin N, h (a.succAbove i) else 0 := by
      simp only [omittedEvaluationDet]
      rw [real_andreief μ _ _
        (fun i j => hi (a.succAbove i) (b.succAbove j))]
      simp_rw [ho]
      exact congrArg (fun r : ℝ => (N.factorial : ℝ) * r) (omitted_gram_det h a b)
    simp_rw [hpair]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp only [ite_true]
      have hs : (-1 : ℝ)^a.val * (-1 : ℝ)^a.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        _ = ((-1 : ℝ)^a.val * (-1 : ℝ)^a.val) *
          ((N.factorial : ℝ) * (f a z * f a w * ∏ i : Fin N, h (a.succAbove i))) := by ring
        _ = _ := by rw [hs, one_mul]
    · intro b _ hba
      simp [Ne.symm hba]
    · simp

/-- The appended monic evaluation determinant is the Vandermonde times the
product of the added linear factors. -/
theorem appendedEvaluationDet_monic {N : ℕ} (p : Fin (N+1) → Polynomial ℝ)
    (hd : ∀ j, (p j).natDegree = j.val) (hm : ∀ j, (p j).Monic)
    (z : ℝ) (x : Fin N → ℝ) :
    appendedEvaluationDet (fun j y => (p j).eval y) z x =
      (∏ i : Fin N, (x i - z)) * (Matrix.vandermonde x).det := by
  have he := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (Fin.cons z x : Fin (N+1) → ℝ) p hd hm
  change (Matrix.of (fun i j : Fin (N+1) =>
    (p j).eval ((Fin.cons z x : Fin (N+1) → ℝ) i))).det = _
  rw [← he, Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.prod_Ioi_succ]
  rw [Matrix.det_vandermonde]

/-- Generic real two-characteristic covariance for a monic orthogonal family.
The measure may already include the scalar weight. No normalization or moment
formula is supplied as an assumption. -/
theorem integral_two_characteristic_monic {N : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (p : Fin (N+1) → Polynomial ℝ) (h : Fin (N+1) → ℝ)
    (hd : ∀ j, (p j).natDegree = j.val) (hm : ∀ j, (p j).Monic)
    (hi : ∀ i j, Integrable (fun x => (p i).eval x * (p j).eval x) μ)
    (ho : ∀ i j, (∫ x, (p i).eval x * (p j).eval x ∂μ) = if i = j then h i else 0)
    (z w : ℝ) :
    Integrable (fun x : Fin N → ℝ =>
      (∏ i, (z - x i) * (w - x i)) * (Matrix.vandermonde x).det ^ 2)
      (Measure.pi (fun _ => μ)) ∧
    (∫ x : Fin N → ℝ, (∏ i, (z - x i) * (w - x i)) * (Matrix.vandermonde x).det ^ 2
      ∂Measure.pi (fun _ => μ)) =
      (N.factorial : ℝ) * ∑ j : Fin (N+1), (p j).eval z * (p j).eval w *
        ∏ i : Fin N, h (j.succAbove i) := by
  have he (x : Fin N → ℝ) :
      appendedEvaluationDet (fun j y => (p j).eval y) z x *
        appendedEvaluationDet (fun j y => (p j).eval y) w x =
      (∏ i, (z - x i) * (w - x i)) * (Matrix.vandermonde x).det ^ 2 := by
    rw [appendedEvaluationDet_monic p hd hm, appendedEvaluationDet_monic p hd hm]
    have hf : (∏ i : Fin N, (x i-z)) * (∏ i : Fin N, (x i-w)) =
        ∏ i : Fin N, (z-x i)*(w-x i) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      ring
    calc
      _ = ((∏ i : Fin N, (x i-z)) * (∏ i : Fin N, (x i-w))) *
        (Matrix.vandermonde x).det ^ 2 := by ring
      _ = _ := by rw [hf]
  simpa only [he] using integral_appendedEvaluationDet_mul μ
    (fun j y => (p j).eval y) h hi ho z w

/-- The normalized form, with the ordinary degree-`N` orthogonal-ensemble mass.
Its right side is the reproducing kernel multiplied by the last squared norm. -/
theorem integral_two_characteristic_monic_normalized {N : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ]
    (p : Fin (N+1) → Polynomial ℝ) (h : Fin (N+1) → ℝ)
    (hd : ∀ j, (p j).natDegree = j.val) (hm : ∀ j, (p j).Monic)
    (hi : ∀ i j, Integrable (fun x => (p i).eval x * (p j).eval x) μ)
    (ho : ∀ i j, (∫ x, (p i).eval x * (p j).eval x ∂μ) = if i = j then h i else 0)
    (hn : ∀ j, h j ≠ 0) (z w : ℝ) :
    (∫ x : Fin N → ℝ, (∏ i, (z - x i) * (w - x i)) * (Matrix.vandermonde x).det ^ 2
      ∂Measure.pi (fun _ => μ)) /
        ((N.factorial : ℝ) * ∏ i : Fin N, h i.castSucc) =
      h (Fin.last N) * ∑ j : Fin (N+1), (p j).eval z * (p j).eval w / h j := by
  rw [(integral_two_characteristic_monic μ p h hd hm hi ho z w).2]
  have hfac : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hp : (∏ i : Fin N, h i.castSucc) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn _)
  rw [mul_div_mul_left _ _ hfac, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he := Fin.prod_univ_succAbove h j
  have hl := Fin.prod_univ_castSucc h
  have heq : h j * ∏ i : Fin N, h (j.succAbove i) =
      (∏ i : Fin N, h i.castSucc) * h (Fin.last N) := he.symm.trans hl
  have hquot : (∏ i : Fin N, h (j.succAbove i)) / (∏ i : Fin N, h i.castSucc) =
      h (Fin.last N) / h j := by
    apply (div_eq_div_iff hp (hn j)).mpr
    nlinarith [heq]
  calc
    _ = ((p j).eval z * (p j).eval w) *
        ((∏ i : Fin N, h (j.succAbove i)) / ∏ i : Fin N, h i.castSucc) := by ring
    _ = _ := by rw [hquot]; ring

/-- The same covariance identity for arbitrary coefficient functionals of
the appended evaluation row. This is useful before specializing the family. -/
theorem integral_orthogonal_minor_combination_mul {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : Fin (N+1) → X → ℝ) (h : Fin (N+1) → ℝ)
    (hi : ∀ i j, Integrable (fun x => f i x * f j x) μ)
    (ho : ∀ i j, (∫ x, f i x * f j x ∂μ) = if i = j then h i else 0)
    (a b : Fin (N+1) → ℝ) :
    Integrable (fun x : Fin N → X =>
      (∑ j : Fin (N+1), (-1 : ℝ)^j.val * a j * omittedEvaluationDet f j x) *
      (∑ j : Fin (N+1), (-1 : ℝ)^j.val * b j * omittedEvaluationDet f j x))
      (Measure.pi (fun _ => μ)) ∧
    (∫ x : Fin N → X,
      (∑ j : Fin (N+1), (-1 : ℝ)^j.val * a j * omittedEvaluationDet f j x) *
      (∑ j : Fin (N+1), (-1 : ℝ)^j.val * b j * omittedEvaluationDet f j x)
      ∂Measure.pi (fun _ => μ)) =
      (N.factorial : ℝ) * ∑ j : Fin (N+1), a j * b j *
        ∏ i : Fin N, h (j.succAbove i) := by
  classical
  have he (x : Fin N → X) :
      (∑ j : Fin (N+1), (-1 : ℝ)^j.val * a j * omittedEvaluationDet f j x) *
      (∑ j : Fin (N+1), (-1 : ℝ)^j.val * b j * omittedEvaluationDet f j x) =
      ∑ c : Fin (N+1), ∑ d : Fin (N+1),
        ((-1 : ℝ)^c.val * a c * ((-1 : ℝ)^d.val * b d)) *
          (omittedEvaluationDet f c x * omittedEvaluationDet f d x) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hint (c d : Fin (N+1)) := (integrable_omitted_product μ f hi c d).const_mul
    ((-1 : ℝ)^c.val * a c * ((-1 : ℝ)^d.val * b d))
  constructor
  · simp_rw [he]
    exact integrable_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hint c d))
  · simp_rw [he]
    rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hint c d))]
    simp_rw [integral_finsetSum _ (fun d _ => hint _ d), integral_const_mul]
    have hpair (c d : Fin (N+1)) :
        (∫ x : Fin N → X, omittedEvaluationDet f c x * omittedEvaluationDet f d x
          ∂Measure.pi (fun _ => μ)) =
          (N.factorial : ℝ) * if c = d then ∏ i : Fin N, h (c.succAbove i) else 0 := by
      simp only [omittedEvaluationDet]
      rw [real_andreief μ _ _ (fun i j => hi (c.succAbove i) (d.succAbove j))]
      simp_rw [ho]
      exact congrArg (fun r : ℝ => (N.factorial : ℝ) * r) (omitted_gram_det h c d)
    simp_rw [hpair]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_eq_single c]
    · simp only [ite_true]
      have hs : (-1 : ℝ)^c.val * (-1 : ℝ)^c.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        _ = ((-1 : ℝ)^c.val * (-1 : ℝ)^c.val) *
          ((N.factorial : ℝ) * (a c * b c * ∏ i : Fin N, h (c.succAbove i))) := by ring
        _ = _ := by rw [hs, one_mul]
    · intro d _ hdc
      simp [Ne.symm hdc]
    · simp

/-- Coefficient of the characteristic polynomial, kept as a polynomial product
so that arbitrary elementary orders and complex shifts can be extracted later. -/
def finiteCharacteristicCoefficient {N : ℕ} (d : ℕ) (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, (Polynomial.X - Polynomial.C (x i))).coeff d

theorem characteristicCoefficient_minor_expansion {N : ℕ}
    (p : Fin (N+1) → Polynomial ℝ)
    (hd : ∀ j, (p j).natDegree = j.val) (hm : ∀ j, (p j).Monic)
    (d : ℕ) (x : Fin N → ℝ) :
    (∑ j : Fin (N+1), (-1 : ℝ)^j.val * (p j).coeff d *
      omittedEvaluationDet (fun j y => (p j).eval y) j x) =
      (-1 : ℝ)^N * finiteCharacteristicCoefficient d x * (Matrix.vandermonde x).det := by
  have hp : (∑ j : Fin (N+1),
      Polynomial.C ((-1 : ℝ)^j.val * omittedEvaluationDet (fun j y => (p j).eval y) j x) * p j) =
      Polynomial.C ((-1 : ℝ)^N * (Matrix.vandermonde x).det) *
        ∏ i : Fin N, (Polynomial.X - Polynomial.C (x i)) := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have he := appendedEvaluationDet_monic p hd hm z x
    rw [appendedEvaluationDet_expansion] at he
    have hf : (∏ i : Fin N, (x i-z)) = (-1 : ℝ)^N * ∏ i : Fin N, (z-x i) := by
      calc
        _ = ∏ i : Fin N, (-1 : ℝ)*(z-x i) := by
          apply Finset.prod_congr rfl
          intro i _
          ring
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    rw [hf] at he
    calc
      _ = ∑ j : Fin (N+1), (-1 : ℝ)^j.val * (p j).eval z *
        omittedEvaluationDet (fun j y => (p j).eval y) j x := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = _ := by rw [he]; ring
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff d) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hc
  dsimp [finiteCharacteristicCoefficient]
  calc
    _ = ∑ j : Fin (N+1),
      ((-1 : ℝ)^j.val * omittedEvaluationDet (fun j y => (p j).eval y) j x) * (p j).coeff d := by
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = _ := by rw [hc]; ring

/-- Exact mixed coefficient covariance, with no differentiation under an integral. -/
theorem integral_characteristicCoefficient_mul {N : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (p : Fin (N+1) → Polynomial ℝ) (h : Fin (N+1) → ℝ)
    (hd : ∀ j, (p j).natDegree = j.val) (hm : ∀ j, (p j).Monic)
    (hi : ∀ i j, Integrable (fun x => (p i).eval x * (p j).eval x) μ)
    (ho : ∀ i j, (∫ x, (p i).eval x * (p j).eval x ∂μ) = if i = j then h i else 0)
    (a b : ℕ) :
    Integrable (fun x : Fin N → ℝ =>
      finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
        (Matrix.vandermonde x).det ^ 2) (Measure.pi (fun _ => μ)) ∧
    (∫ x : Fin N → ℝ, finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
      (Matrix.vandermonde x).det ^ 2 ∂Measure.pi (fun _ => μ)) =
      (N.factorial : ℝ) * ∑ j : Fin (N+1), (p j).coeff a * (p j).coeff b *
        ∏ i : Fin N, h (j.succAbove i) := by
  have he (x : Fin N → ℝ) :
      (∑ j : Fin (N+1), (-1 : ℝ)^j.val * (p j).coeff a *
        omittedEvaluationDet (fun j y => (p j).eval y) j x) *
      (∑ j : Fin (N+1), (-1 : ℝ)^j.val * (p j).coeff b *
        omittedEvaluationDet (fun j y => (p j).eval y) j x) =
      finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
        (Matrix.vandermonde x).det ^ 2 := by
    rw [characteristicCoefficient_minor_expansion p hd hm,
      characteristicCoefficient_minor_expansion p hd hm]
    have hs : (-1 : ℝ)^N * (-1 : ℝ)^N = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      _ = ((-1 : ℝ)^N * (-1 : ℝ)^N) *
        (finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
          (Matrix.vandermonde x).det ^ 2) := by ring
      _ = _ := by rw [hs, one_mul]
  simpa only [he] using integral_orthogonal_minor_combination_mul μ
    (fun j y => (p j).eval y) h hi ho (fun j => (p j).coeff a) (fun j => (p j).coeff b)

/-- The actual one-variable Cauchy weight, viewed as a measure. -/
def pseudoJacobiScalarMeasure (A : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (CauchyMoments.cauchyWeight A x))

instance (A : ℝ) : SigmaFinite (pseudoJacobiScalarMeasure A) :=
  MeasureTheory.SigmaFinite.withDensity_ofReal _

private theorem measurable_pseudoJacobiWeight (A : ℝ) :
    Measurable (fun x => ENNReal.ofReal (CauchyMoments.cauchyWeight A x)) := by
  have hc : Continuous (CauchyMoments.cauchyWeight A) := by
    unfold CauchyMoments.cauchyWeight
    apply Continuous.rpow_const
    · fun_prop
    · intro x
      left
      positivity
  exact ENNReal.measurable_ofReal.comp hc.measurable

theorem integral_pseudoJacobiScalarMeasure (A : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂pseudoJacobiScalarMeasure A) =
      ∫ x, f x * CauchyMoments.cauchyWeight A x := by
  rw [pseudoJacobiScalarMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_pseudoJacobiWeight A) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (CauchyMoments.cauchyWeight_pos _ _).le,
    smul_eq_mul, mul_comm]

theorem integrable_pseudoJacobiScalarMeasure_iff (A : ℝ) (f : ℝ → ℝ) :
    Integrable f (pseudoJacobiScalarMeasure A) ↔
      Integrable (fun x => f x * CauchyMoments.cauchyWeight A x) := by
  rw [pseudoJacobiScalarMeasure, integrable_withDensity_iff
    (measurable_pseudoJacobiWeight A) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (CauchyMoments.cauchyWeight_pos _ _).le]

private theorem rankPseudoJacobi_L2 (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (j : Fin (N+1)) : (j.val : ℝ) < (N : ℝ)+s-1/2 := by
  have hj : (j.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  linarith

def rankPseudoJacobiPolynomial (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (j : Fin (N+1)) : Polynomial ℝ :=
  CauchyMoments.pseudoJacobiPolynomial ((N : ℝ)+s) j.val
    (by linarith [rankPseudoJacobi_L2 N s hs j])

def rankPseudoJacobiNorm (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (j : Fin (N+1)) : ℝ :=
  CauchyMoments.pseudoJacobiNorm ((N : ℝ)+s) j.val (rankPseudoJacobi_L2 N s hs j)

theorem rankPseudoJacobiPolynomial_degree (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (j : Fin (N+1)) : (rankPseudoJacobiPolynomial N s hs j).natDegree = j.val :=
  CauchyMoments.natDegree_pseudoJacobiPolynomial _ _ _

theorem rankPseudoJacobiPolynomial_monic (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (j : Fin (N+1)) : (rankPseudoJacobiPolynomial N s hs j).Monic :=
  CauchyMoments.monic_pseudoJacobiPolynomial _ _ _

theorem rankPseudoJacobi_pair_integrable (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (i j : Fin (N+1)) : Integrable
      (fun x => (rankPseudoJacobiPolynomial N s hs i).eval x *
        (rankPseudoJacobiPolynomial N s hs j).eval x)
      (pseudoJacobiScalarMeasure ((N : ℝ)+s)) := by
  rw [integrable_pseudoJacobiScalarMeasure_iff]
  exact CauchyMoments.integrable_pseudoJacobi_mul _ _ _
    (rankPseudoJacobi_L2 N s hs i) (rankPseudoJacobi_L2 N s hs j)

theorem rankPseudoJacobi_pair_integral (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (i j : Fin (N+1)) :
    (∫ x, (rankPseudoJacobiPolynomial N s hs i).eval x *
      (rankPseudoJacobiPolynomial N s hs j).eval x
      ∂pseudoJacobiScalarMeasure ((N : ℝ)+s)) =
      if i = j then rankPseudoJacobiNorm N s hs i else 0 := by
  rw [integral_pseudoJacobiScalarMeasure]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    simp only [rankPseudoJacobiNorm, CauchyMoments.pseudoJacobiNorm,
      CauchyMoments.cauchyPolynomialIntegral, Polynomial.eval_mul, rankPseudoJacobiPolynomial]
  · rw [ite_eq_right hij]
    exact CauchyMoments.integral_pseudoJacobi_mul _ _ _
      (rankPseudoJacobi_L2 N s hs i) (rankPseudoJacobi_L2 N s hs j)
      (fun he => hij (Fin.ext he))

theorem rankPseudoJacobiNorm_pos (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (j : Fin (N+1)) : 0 < rankPseudoJacobiNorm N s hs j :=
  CauchyMoments.pseudoJacobiNorm_pos _ _ _

/-- The exact finite Cauchy covariance, on the full real parameter range needed
for the second elementary moments. -/
theorem finite_pseudoJacobi_two_characteristic (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (z w : ℝ) :
    (∫ x : Fin N → ℝ, (∏ i, (z-x i)*(w-x i)) * (Matrix.vandermonde x).det ^ 2
      ∂Measure.pi (fun _ => pseudoJacobiScalarMeasure ((N : ℝ)+s))) /
        ((N.factorial : ℝ) * ∏ i : Fin N, rankPseudoJacobiNorm N s hs i.castSucc) =
      rankPseudoJacobiNorm N s hs (Fin.last N) *
        ∑ j : Fin (N+1), (rankPseudoJacobiPolynomial N s hs j).eval z *
          (rankPseudoJacobiPolynomial N s hs j).eval w / rankPseudoJacobiNorm N s hs j :=
  integral_two_characteristic_monic_normalized _ _ _
    (rankPseudoJacobiPolynomial_degree N s hs) (rankPseudoJacobiPolynomial_monic N s hs)
    (rankPseudoJacobi_pair_integrable N s hs) (rankPseudoJacobi_pair_integral N s hs)
    (fun j => (rankPseudoJacobiNorm_pos N s hs j).ne') z w

private theorem integrable_omitted_product_weight {N : ℕ}
    (f : Fin (N+1) → ℝ → ℝ) (w : ℝ → ℝ)
    (hi : ∀ i j, Integrable (fun x => f i x * f j x * w x)) (a b : Fin (N+1)) :
    Integrable (fun x : Fin N → ℝ =>
      omittedEvaluationDet f a x * omittedEvaluationDet f b x * ∏ i, w (x i)) := by
  classical
  have he (x : Fin N → ℝ) :
      omittedEvaluationDet f a x * omittedEvaluationDet f b x * ∏ i, w (x i) =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        Matrix.det (fun i j : Fin N => f (a.succAbove (σ i)) (x i) *
          f (b.succAbove j) (x i) * w (x i)) := by
    unfold omittedEvaluationDet
    rw [real_det_columns (fun i j : Fin N => f (a.succAbove j) (x i)),
      Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_assoc, mul_assoc]
    congr 1
    calc
      _ = Matrix.det (Matrix.of fun i j : Fin N => w (x i) *
          (f (a.succAbove (σ i)) (x i) * f (b.succAbove j) (x i))) := by
        rw [Matrix.det_mul_column]
        have hh : Matrix.det (Matrix.of fun i j : Fin N =>
            f (a.succAbove (σ i)) (x i) * f (b.succAbove j) (x i)) =
            (∏ i, f (a.succAbove (σ i)) (x i)) *
              Matrix.det (Matrix.of fun i j : Fin N => f (b.succAbove j) (x i)) :=
          Matrix.det_mul_column _ _
        change (∏ i, f (a.succAbove (σ i)) (x i)) *
          (Matrix.det (Matrix.of fun i j : Fin N => f (b.succAbove j) (x i)) * ∏ i, w (x i)) =
          (∏ i, w (x i)) *
          Matrix.det (Matrix.of fun i j : Fin N =>
            f (a.succAbove (σ i)) (x i) * f (b.succAbove j) (x i))
        rw [hh]
        ring
      _ = _ := by congr 1; ext i j; simp only [Matrix.of_apply]; ring
  simp_rw [he]
  apply integrable_finsetSum
  intro σ _
  exact (integrable_real_det_rows (fun _ => volume) _
    (fun i j => hi (a.succAbove (σ i)) (b.succAbove j))).const_mul _

private theorem integral_omitted_product_weight {N : ℕ}
    (f : Fin (N+1) → ℝ → ℝ) (w : ℝ → ℝ) (h : Fin (N+1) → ℝ)
    (hi : ∀ i j, Integrable (fun x => f i x * f j x * w x))
    (ho : ∀ i j, (∫ x, f i x * f j x * w x) = if i = j then h i else 0)
    (a b : Fin (N+1)) :
    (∫ x : Fin N → ℝ,
      omittedEvaluationDet f a x * omittedEvaluationDet f b x * ∏ i, w (x i)) =
      (N.factorial : ℝ) * if a = b then ∏ i : Fin N, h (a.succAbove i) else 0 := by
  have he (x : Fin N → ℝ) :
      omittedEvaluationDet f a x * omittedEvaluationDet f b x * ∏ i, w (x i) =
      Matrix.det (Matrix.of fun i j : Fin N => f (a.succAbove j) (x i)) *
        Matrix.det (Matrix.of fun i j : Fin N => f (b.succAbove j) (x i) * w (x i)) := by
    unfold omittedEvaluationDet
    rw [show Matrix.det (Matrix.of fun i j : Fin N => f (b.succAbove j) (x i) * w (x i)) =
        (∏ i : Fin N, w (x i)) * Matrix.det (Matrix.of fun i j : Fin N => f (b.succAbove j) (x i)) by
      rw [show (Matrix.of fun i j : Fin N => f (b.succAbove j) (x i) * w (x i)) =
          (Matrix.of fun i j : Fin N => w (x i) * f (b.succAbove j) (x i)) by
        ext i j; exact mul_comm _ _]
      exact Matrix.det_mul_column _ _]
    change Matrix.det (Matrix.of fun i j : Fin N => f (a.succAbove j) (x i)) *
      Matrix.det (Matrix.of fun i j : Fin N => f (b.succAbove j) (x i)) * (∏ i, w (x i)) = _
    ring
  simp_rw [he]
  change (∫ x : Fin N → ℝ,
    Matrix.det (fun i j : Fin N => f (a.succAbove j) (x i)) *
      Matrix.det (fun i j : Fin N => (fun t => f (b.succAbove j) t * w t) (x i))
      ∂Measure.pi (fun _ => volume)) = _
  have ha := real_andreief volume (fun j t => f (a.succAbove j) t)
    (fun j t => f (b.succAbove j) t * w t)
    (fun i j => by simpa only [mul_assoc] using hi (a.succAbove i) (b.succAbove j))
  have hh : (∫ x : Fin N → ℝ,
      Matrix.det (fun i j : Fin N => f (a.succAbove j) (x i)) *
        Matrix.det (fun i j : Fin N => (fun t => f (b.succAbove j) t * w t) (x i))
        ∂Measure.pi (fun _ => volume)) =
      (N.factorial : ℝ) * Matrix.det (Matrix.of fun i j : Fin N =>
        ∫ t, f (a.succAbove i) t * f (b.succAbove j) t * w t) := by
    calc
      _ = (N.factorial : ℝ) * Matrix.det (fun i j : Fin N =>
          ∫ t, f (a.succAbove i) t * (f (b.succAbove j) t * w t)) := ha
      _ = _ := by
        congr 1
        apply congrArg Matrix.det
        ext i j
        simp only [Matrix.of_apply]
        apply integral_congr_ae
        filter_upwards [] with t
        ring
  rw [hh]
  simp_rw [ho]
  exact congrArg (fun r : ℝ => (N.factorial : ℝ) * r) (omitted_gram_det h a b)

/-- Weighted mixed coefficient covariance directly against Lebesgue measure. -/
theorem integral_characteristicCoefficient_mul_weight {N : ℕ}
    (p : Fin (N+1) → Polynomial ℝ) (w : ℝ → ℝ) (h : Fin (N+1) → ℝ)
    (hd : ∀ j, (p j).natDegree = j.val) (hm : ∀ j, (p j).Monic)
    (hi : ∀ i j, Integrable (fun x => (p i).eval x * (p j).eval x * w x))
    (ho : ∀ i j, (∫ x, (p i).eval x * (p j).eval x * w x) = if i = j then h i else 0)
    (a b : ℕ) :
    Integrable (fun x : Fin N → ℝ =>
      finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
        (Matrix.vandermonde x).det ^ 2 * ∏ i, w (x i)) ∧
    (∫ x : Fin N → ℝ, finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
      (Matrix.vandermonde x).det ^ 2 * ∏ i, w (x i)) =
      (N.factorial : ℝ) * ∑ j : Fin (N+1), (p j).coeff a * (p j).coeff b *
        ∏ i : Fin N, h (j.succAbove i) := by
  classical
  let f := fun (j : Fin (N+1)) (y : ℝ) => (p j).eval y
  have he (x : Fin N → ℝ) :
      finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
        (Matrix.vandermonde x).det ^ 2 * ∏ i, w (x i) =
      ∑ c : Fin (N+1), ∑ d : Fin (N+1),
        ((-1 : ℝ)^c.val * (p c).coeff a * ((-1 : ℝ)^d.val * (p d).coeff b)) *
          (omittedEvaluationDet f c x * omittedEvaluationDet f d x * ∏ i, w (x i)) := by
    have hs : (-1 : ℝ)^N * (-1 : ℝ)^N = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hc := characteristicCoefficient_minor_expansion p hd hm a x
    have hd' := characteristicCoefficient_minor_expansion p hd hm b x
    have hh : finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
        (Matrix.vandermonde x).det ^ 2 =
        (∑ j : Fin (N+1), (-1 : ℝ)^j.val * (p j).coeff a * omittedEvaluationDet f j x) *
        (∑ j : Fin (N+1), (-1 : ℝ)^j.val * (p j).coeff b * omittedEvaluationDet f j x) := by
      dsimp [f]
      rw [hc, hd']
      calc
        _ = 1 * (finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
            (Matrix.vandermonde x).det ^ 2) := by ring
        _ = ((-1 : ℝ)^N * (-1 : ℝ)^N) *
          (finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
            (Matrix.vandermonde x).det ^ 2) := by rw [hs]
        _ = _ := by ring
    rw [hh, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hint (c d : Fin (N+1)) :=
    (integrable_omitted_product_weight f w hi c d).const_mul
      ((-1 : ℝ)^c.val * (p c).coeff a * ((-1 : ℝ)^d.val * (p d).coeff b))
  constructor
  · simp_rw [he]
    exact integrable_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hint c d))
  · simp_rw [he]
    rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hint c d))]
    simp_rw [integral_finsetSum _ (fun d _ => hint _ d), integral_const_mul,
      integral_omitted_product_weight f w h hi ho]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_eq_single c]
    · simp only [ite_true]
      have hs : (-1 : ℝ)^c.val * (-1 : ℝ)^c.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        _ = ((-1 : ℝ)^c.val * (-1 : ℝ)^c.val) *
          ((N.factorial : ℝ) * ((p c).coeff a * (p c).coeff b * ∏ i : Fin N, h (c.succAbove i))) := by ring
        _ = _ := by rw [hs, one_mul]
    · intro d _ hdc
      simp [Ne.symm hdc]
    · simp

private theorem normalized_omitted_norm_sum {N : ℕ} (h v : Fin (N+1) → ℝ)
    (hn : ∀ j, h j ≠ 0) :
    ((N.factorial : ℝ) * ∑ j : Fin (N+1), v j * ∏ i : Fin N, h (j.succAbove i)) /
        ((N.factorial : ℝ) * ∏ i : Fin N, h i.castSucc) =
      h (Fin.last N) * ∑ j : Fin (N+1), v j / h j := by
  have hfac : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hp : (∏ i : Fin N, h i.castSucc) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn _)
  rw [mul_div_mul_left _ _ hfac, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have heq : h j * ∏ i : Fin N, h (j.succAbove i) =
      (∏ i : Fin N, h i.castSucc) * h (Fin.last N) :=
    (Fin.prod_univ_succAbove h j).symm.trans (Fin.prod_univ_castSucc h)
  have hquot : (∏ i : Fin N, h (j.succAbove i)) / (∏ i : Fin N, h i.castSucc) =
      h (Fin.last N) / h j := by
    apply (div_eq_div_iff hp (hn j)).mpr
    nlinarith [heq]
  calc
    _ = v j * ((∏ i : Fin N, h (j.succAbove i)) / ∏ i : Fin N, h i.castSucc) := by ring
    _ = _ := by rw [hquot]; ring


 
theorem finite_pseudoJacobi_coefficient_covariance (N : ℕ) (s : ℝ) (hs : (1/2 : ℝ) < s)
    (a b : ℕ) :
    Integrable (fun x : Fin N → ℝ =>
      finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x)
      (CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) ∧
    (∫ x : Fin N → ℝ, finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x
      ∂CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) =
      rankPseudoJacobiNorm N s hs (Fin.last N) *
        ∑ j : Fin (N+1), (rankPseudoJacobiPolynomial N s hs j).coeff a *
          (rankPseudoJacobiPolynomial N s hs j).coeff b / rankPseudoJacobiNorm N s hs j := by
  have hi (i j : Fin (N+1)) :=
    (integrable_pseudoJacobiScalarMeasure_iff ((N : ℝ)+s) _).mp
      (rankPseudoJacobi_pair_integrable N s hs i j)
  have ho (i j : Fin (N+1)) :
      (∫ x, (rankPseudoJacobiPolynomial N s hs i).eval x *
        (rankPseudoJacobiPolynomial N s hs j).eval x *
          CauchyMoments.cauchyWeight ((N : ℝ)+s) x) =
        if i = j then rankPseudoJacobiNorm N s hs i else 0 := by
    simpa only [integral_pseudoJacobiScalarMeasure] using rankPseudoJacobi_pair_integral N s hs i j
  have hr := integral_characteristicCoefficient_mul_weight (rankPseudoJacobiPolynomial N s hs)
    (CauchyMoments.cauchyWeight ((N : ℝ)+s)) (rankPseudoJacobiNorm N s hs)
    (rankPseudoJacobiPolynomial_degree N s hs) (rankPseudoJacobiPolynomial_monic N s hs) hi ho a b
  have hw (x : Fin N → ℝ) :
      (finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x) * cauchyDensityWeight N s x =
      finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x *
        (Matrix.vandermonde x).det ^ 2 *
          ∏ i, CauchyMoments.cauchyWeight ((N : ℝ)+s) (x i) := by
    simp only [cauchyDensityWeight, squaredVandermonde, CauchyMoments.cauchyWeight]
    ring
  constructor
  · rw [integrable_generalizedCauchyEigenvalueMeasure_iff]
    simpa only [hw] using hr.1
  · rw [integral_generalizedCauchyEigenvalueMeasure_eq_ratio]
    simp_rw [hw]
    rw [hr.2, ← generalizedCauchyEigenvalueNormalizer_eq_integral s N (by linarith)]
    have hn : CauchyMoments.generalizedCauchyEigenvalueNormalizer s N (by linarith) =
        (N.factorial : ℝ) * ∏ i : Fin N, rankPseudoJacobiNorm N s hs i.castSucc := by
      unfold CauchyMoments.generalizedCauchyEigenvalueNormalizer
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      unfold rankPseudoJacobiNorm CauchyMoments.generalizedCauchyFiniteNorm
      congr 1
      ring
    rw [hn]
    exact normalized_omitted_norm_sum _ _ (fun j => (rankPseudoJacobiNorm_pos N s hs j).ne')

/-- The norm ratio needed for degree two, throughout the square-integrable range. -/
theorem rankPseudoJacobiNorm_ratio_two (N : ℕ) (hN : 2 ≤ N) (s : ℝ)
    (hs : (1/2 : ℝ) < s) :
    rankPseudoJacobiNorm N s hs (Fin.last N) /
      rankPseudoJacobiNorm N s hs ⟨N-2, by omega⟩ =
      (N : ℝ) * ((N : ℝ)-1) * ((N : ℝ)+2*s) * ((N : ℝ)+2*s+1) /
        ((2*s-1)*(2*s+1)^2*(2*s+3)) := by
  have h0 : ((N-2 : ℕ) : ℝ) < (N : ℝ)+s-1/2 := by
    have : ((N-2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 2
    linarith
  have h1 : ((N-1 : ℕ) : ℝ) < (N : ℝ)+s-1/2 := by
    have : ((N-1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    linarith
  have h2 : (N : ℝ) < (N : ℝ)+s-1/2 := by linarith
  have hr1 := pseudoJacobiNorm_recurrence_full ((N : ℝ)+s) N h2 h1 (by omega)
  have hr2 := pseudoJacobiNorm_recurrence_full ((N : ℝ)+s) (N-1) h1
    (by simpa only [Nat.sub_sub] using h0) (by omega)
  have hnn : (CauchyMoments.pseudoJacobiNorm ((N : ℝ)+s) (N-2) h0) ≠ 0 :=
    (CauchyMoments.pseudoJacobiNorm_pos _ _ _).ne'
  unfold rankPseudoJacobiNorm
  change CauchyMoments.pseudoJacobiNorm ((N : ℝ)+s) N h2 /
    CauchyMoments.pseudoJacobiNorm ((N : ℝ)+s) (N-2) h0 = _
  rw [hr1, hr2]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  rw [← mul_assoc, mul_div_cancel_right₀ _ hnn]
  have hb1 : CauchyMoments.pseudoJacobiBeta ((N : ℝ)+s) N =
      (N : ℝ)*((N : ℝ)+2*s)/((2*s-1)*(2*s+1)) := by
    unfold CauchyMoments.pseudoJacobiBeta
    congr 1 <;> ring
  have hb2 : CauchyMoments.pseudoJacobiBeta ((N : ℝ)+s) (N-1) =
      ((N : ℝ)-1)*((N : ℝ)+2*s+1)/((2*s+1)*(2*s+3)) := by
    unfold CauchyMoments.pseudoJacobiBeta
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    congr 1 <;> ring
  rw [hb1, hb2]
  have ha : 2*s-1 ≠ 0 := by linarith
  have hb : 2*s+1 ≠ 0 := by linarith
  have hc : 2*s+3 ≠ 0 := by linarith
  field_simp [ha, hb, hc]

theorem rankPseudoJacobiPolynomial_top_coeff (N : ℕ) (s : ℝ)
    (hs : (1/2 : ℝ) < s) (j : Fin (N+1)) :
    (rankPseudoJacobiPolynomial N s hs j).coeff N = if j = Fin.last N then 1 else 0 := by
  by_cases hj : j = Fin.last N
  · subst j
    rw [ite_eq_left rfl]
    exact CauchyMoments.coeff_pseudoJacobiPolynomial_top _ _ _
  · rw [ite_eq_right hj]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [rankPseudoJacobiPolynomial_degree]
    have hn : j.val ≠ N := fun h => hj (Fin.ext h)
    omega

theorem rankPseudoJacobiPolynomial_top_minus_two (N : ℕ) (hN : 2 ≤ N)
    (s : ℝ) (hs : (1/2 : ℝ) < s) :
    (rankPseudoJacobiPolynomial N s hs (Fin.last N)).coeff (N-2) =
      -(N : ℝ)*((N : ℝ)-1)/(2*(2*s+1)) := by
  unfold rankPseudoJacobiPolynomial
  simp only [Fin.val_last]
  rw [CauchyMoments.coeff_pseudoJacobiPolynomial_even _ N 1 _ (by omega)]
  simp only [CauchyMoments.pseudoJacobiCoefficient, pow_one, Nat.factorial_one,
    Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, Nat.cast_zero,
    add_zero, one_mul]
  congr 1 <;> ring

theorem finiteCharacteristicCoefficient_top (N : ℕ) (x : Fin N → ℝ) :
    finiteCharacteristicCoefficient N x = 1 := by
  have h := Polynomial.coeff_prod_of_natDegree_le (s := (Finset.univ : Finset (Fin N)))
    (fun i => Polynomial.X - Polynomial.C (x i)) 1 (by intro i _; simp)
  simpa only [finiteCharacteristicCoefficient, Finset.card_univ, Fintype.card_fin, mul_one,
    Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero,
    Finset.prod_const_one] using h

theorem rankPseudoJacobiPolynomial_coeff_two (N : ℕ) (hN : 2 ≤ N)
    (s : ℝ) (hs : (1/2 : ℝ) < s) (j : Fin (N+1)) :
    (rankPseudoJacobiPolynomial N s hs j).coeff (N-2) =
      if j = Fin.last N then -(N : ℝ)*((N : ℝ)-1)/(2*(2*s+1))
      else if j.val = N-2 then 1 else 0 := by
  by_cases hj : j = Fin.last N
  · subst j
    rw [ite_eq_left rfl]
    exact rankPseudoJacobiPolynomial_top_minus_two N hN s hs
  · rw [ite_eq_right hj]
    by_cases hk : j.val = N-2
    · rw [ite_eq_left hk, ← hk]
      exact CauchyMoments.coeff_pseudoJacobiPolynomial_top _ _ _
    · rw [ite_eq_right hk]
      by_cases hjl : j.val < N-2
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [rankPseudoJacobiPolynomial_degree]
        exact hjl
      · have hjn : j.val = N-1 := by
          have hjN : j.val ≠ N := fun h => hj (Fin.ext h)
          omega
        unfold rankPseudoJacobiPolynomial CauchyMoments.pseudoJacobiPolynomial
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro k hk'
        have hbound : 2*k ≤ j.val := by
          have := Finset.mem_range.mp hk'
          omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [ite_eq_right (by omega : N-2 ≠ j.val-2*k), mul_zero]

/-- The degree-two elementary mean, first in its literal characteristic-coefficient form. -/
theorem finite_pseudoJacobi_coefficient_two_mean (N : ℕ) (hN : 2 ≤ N)
    (s : ℝ) (hs : (1/2 : ℝ) < s) :
    Integrable (finiteCharacteristicCoefficient (N-2) : (Fin N → ℝ) → ℝ)
      (CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) ∧
    (∫ x : Fin N → ℝ, finiteCharacteristicCoefficient (N-2) x
      ∂CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) =
        -(N : ℝ)*((N : ℝ)-1)/(2*(2*s+1)) := by
  have h := finite_pseudoJacobi_coefficient_covariance N s hs (N-2) N
  simp only [finiteCharacteristicCoefficient_top, mul_one] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hsum : (∑ j : Fin (N+1),
      (rankPseudoJacobiPolynomial N s hs j).coeff (N-2) *
        (rankPseudoJacobiPolynomial N s hs j).coeff N / rankPseudoJacobiNorm N s hs j) =
      (rankPseudoJacobiPolynomial N s hs (Fin.last N)).coeff (N-2) /
        rankPseudoJacobiNorm N s hs (Fin.last N) := by
    simp [rankPseudoJacobiPolynomial_top_coeff, ite_div]
  rw [hsum, rankPseudoJacobiPolynomial_top_minus_two N hN s hs]
  field_simp [(rankPseudoJacobiNorm_pos N s hs (Fin.last N)).ne']

/-- The degree-two elementary square, throughout s > 1/2. -/
theorem finite_pseudoJacobi_coefficient_two_square (N : ℕ) (hN : 2 ≤ N)
    (s : ℝ) (hs : (1/2 : ℝ) < s) :
    Integrable (fun x : Fin N → ℝ => finiteCharacteristicCoefficient (N-2) x ^ 2)
      (CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) ∧
    (∫ x : Fin N → ℝ, finiteCharacteristicCoefficient (N-2) x ^ 2
      ∂CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) =
      (-(N : ℝ)*((N : ℝ)-1)/(2*(2*s+1)))^2 +
      (N : ℝ) * ((N : ℝ)-1) * ((N : ℝ)+2*s) * ((N : ℝ)+2*s+1) /
        ((2*s-1)*(2*s+1)^2*(2*s+3)) := by
  classical
  have h := finite_pseudoJacobi_coefficient_covariance N s hs (N-2) (N-2)
  simp only [← pow_two] at h
  refine ⟨h.1, h.2.trans ?_⟩
  let b : Fin (N+1) := ⟨N-2, by omega⟩
  let c : ℝ := -(N : ℝ)*((N : ℝ)-1)/(2*(2*s+1))
  have hb : b ≠ Fin.last N := by intro he; have := congrArg Fin.val he; dsimp [b] at this; omega
  have hterm (j : Fin (N+1)) :
      (rankPseudoJacobiPolynomial N s hs j).coeff (N-2) ^ 2 / rankPseudoJacobiNorm N s hs j =
      (if j = Fin.last N then c^2 / rankPseudoJacobiNorm N s hs (Fin.last N) else 0) +
      (if j = b then 1 / rankPseudoJacobiNorm N s hs b else 0) := by
    rw [rankPseudoJacobiPolynomial_coeff_two N hN s hs]
    by_cases hj : j = Fin.last N
    · subst j
      simp [Ne.symm hb, c]
    · by_cases hjb : j = b
      · subst j
        simp [hb, b]
      · have hjv : j.val ≠ N-2 := fun he => hjb (Fin.ext he)
        simp [hj, hjb, hjv]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_add]
  have hcan : rankPseudoJacobiNorm N s hs (Fin.last N) *
      (c^2 / rankPseudoJacobiNorm N s hs (Fin.last N)) = c^2 := by
    field_simp [(rankPseudoJacobiNorm_pos N s hs (Fin.last N)).ne']
  rw [hcan, mul_one_div, rankPseudoJacobiNorm_ratio_two N hN s hs]

/-- Vieta's identity for the coefficient convention used by the covariance API. -/
theorem finiteCharacteristicCoefficient_eq_rowElementary {N : ℕ} (d : ℕ) (hd : d ≤ N)
    (x : Fin N → ℝ) :
    finiteCharacteristicCoefficient (N-d) x = (-1 : ℝ)^d * rowElementary x d := by
  have hv := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin N))
    (fun i => -x i) (k := N-d) (by simp)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hd] at hv
  have hp : (∏ i : Fin N, (Polynomial.X + Polynomial.C (-x i))) =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (x i)) := by
    simp only [Polynomial.C_neg, sub_eq_add_neg]
  rw [hp] at hv
  unfold finiteCharacteristicCoefficient
  rw [hv]
  unfold rowElementary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hJ).2]

theorem finite_pseudoJacobi_elementary_two_mean (N : ℕ) (hN : 2 ≤ N)
    (s : ℝ) (hs : (1/2 : ℝ) < s) :
    Integrable (fun x : Fin N → ℝ => rowElementary x 2)
      (CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) ∧
    (∫ x : Fin N → ℝ, rowElementary x 2
      ∂CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) =
        -(N : ℝ)*((N : ℝ)-1)/(2*(2*s+1)) := by
  have hf : (finiteCharacteristicCoefficient (N-2) : (Fin N → ℝ) → ℝ) =
      fun x => rowElementary x 2 := by
    funext x
    simp only [finiteCharacteristicCoefficient_eq_rowElementary 2 hN, neg_one_sq, one_mul]
  simpa only [hf] using finite_pseudoJacobi_coefficient_two_mean N hN s hs

theorem finite_pseudoJacobi_elementary_two_square (N : ℕ) (hN : 2 ≤ N)
    (s : ℝ) (hs : (1/2 : ℝ) < s) :
    Integrable (fun x : Fin N → ℝ => rowElementary x 2 ^ 2)
      (CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) ∧
    (∫ x : Fin N → ℝ, rowElementary x 2 ^ 2
      ∂CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)) =
      (-(N : ℝ)*((N : ℝ)-1)/(2*(2*s+1)))^2 +
      (N : ℝ) * ((N : ℝ)-1) * ((N : ℝ)+2*s) * ((N : ℝ)+2*s+1) /
        ((2*s-1)*(2*s+1)^2*(2*s+3)) := by
  simpa only [finiteCharacteristicCoefficient_eq_rowElementary 2 hN, neg_one_sq, one_mul] using
    finite_pseudoJacobi_coefficient_two_square N hN s hs

/-- A strictly positive individual term of the exact square covariance. This
is the finite input for positivity of all limiting elementary second moments. -/
theorem finite_pseudoJacobi_coefficient_square_lower_bound (N : ℕ) (s : ℝ)
    (hs : (1/2 : ℝ) < s) (d : ℕ) (hd : d ≤ N) :
    rankPseudoJacobiNorm N s hs (Fin.last N) /
      rankPseudoJacobiNorm N s hs ⟨d, by omega⟩ ≤
    ∫ x : Fin N → ℝ, finiteCharacteristicCoefficient d x ^ 2
      ∂CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith) := by
  classical
  let j : Fin (N+1) := ⟨d, by omega⟩
  have hc : (rankPseudoJacobiPolynomial N s hs j).coeff d = 1 :=
    CauchyMoments.coeff_pseudoJacobiPolynomial_top _ _ _
  have hsum : 1 / rankPseudoJacobiNorm N s hs j ≤
      ∑ i : Fin (N+1), (rankPseudoJacobiPolynomial N s hs i).coeff d ^ 2 /
        rankPseudoJacobiNorm N s hs i := by
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (N+1))))
      (f := fun i => (rankPseudoJacobiPolynomial N s hs i).coeff d ^ 2 /
        rankPseudoJacobiNorm N s hs i)
      (fun i _ => div_nonneg (sq_nonneg _) (rankPseudoJacobiNorm_pos N s hs i).le)
      (Finset.mem_univ j)
    simpa only [hc, one_pow] using hh
  have hm := mul_le_mul_of_nonneg_left hsum (rankPseudoJacobiNorm_pos N s hs (Fin.last N)).le
  have hv := (finite_pseudoJacobi_coefficient_covariance N s hs d d).2
  simp only [← pow_two] at hv
  rw [← hv] at hm
  simpa only [mul_one_div] using hm

end
end ExchangeableArrays
