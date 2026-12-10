module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Strict determinant-moment bounds for the labelled generalized Cauchy
weight. The proof factors an integrable one-dimensional majorant. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace ExchangeableArrays

/-- The elementary pair estimate underlying the Cauchy Vandermonde bound. -/
theorem sub_sq_le_one_add_sq_mul (x y : ℝ) :
    (x - y) ^ 2 ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
  nlinarith [sq_nonneg (1 + x * y)]

/-- The squared Vandermonde, independent of the ordering convention for its sign. -/
def squaredVandermonde {N : ℕ} (x : Fin N → ℝ) : ℝ := (Matrix.vandermonde x).det ^ 2

/-- Each coordinate occurs in precisely `N-1` Vandermonde pair factors. -/
theorem squaredVandermonde_le {N : ℕ} (x : Fin N → ℝ) :
    squaredVandermonde x ≤ ∏ i, (1 + x i ^ 2) ^ (N - 1) := by
  unfold squaredVandermonde
  rw [Matrix.det_vandermonde]
  simp_rw [← Finset.prod_pow]
  calc
    _ ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 + x i ^ 2) * (1 + x j ^ 2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.prod_nonneg (fun j _ => sq_nonneg _)
      · intro i _
        apply Finset.prod_le_prod₀
        · intro j _
          exact sq_nonneg _
        · intro j _
          simpa only [mul_comm] using sub_sq_le_one_add_sq_mul (x j) (x i)
    _ = ∏ i : Fin N, (1 + x i ^ 2) ^ (N - 1) := by
      rw [Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun _ j : Fin N => 1 + x j ^ 2)]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_const]
      simp only [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- The scalar Cauchy envelope is integrable throughout its sharp strict range. -/
theorem integrable_one_add_sq_rpow {a : ℝ} (ha : 1 / 2 < a) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-a)) := by
  have h : (Module.finrank ℝ ℝ : ℝ) < 2 * a := by norm_num; linarith
  have hi := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) h
  have he : -(2 * a) / 2 = -a := by ring
  simpa only [he, Real.norm_eq_abs, sq_abs] using hi

/-- The labelled Cauchy weight before multiplication by its normalizing constant. -/
def cauchyDensityWeight (N : ℕ) (s : ℝ) (x : Fin N → ℝ) : ℝ :=
  squaredVandermonde x * ∏ i, (1 + x i ^ 2) ^ (-((N : ℝ) + s))

/-- A factorized majorant for bracket moments of the Cauchy density. -/
theorem bracket_cauchyDensityWeight_le (N : ℕ) (s p : ℝ) (x : Fin N → ℝ) :
    (∏ i, (1 + x i ^ 2) ^ (p / 2)) * cauchyDensityWeight N s x ≤
      ∏ i, (1 + x i ^ 2) ^ (-(s + 1 - p / 2)) := by
  by_cases hN : N = 0
  · subst N
    simp [cauchyDensityWeight, squaredVandermonde]
  have hN' : 1 ≤ N := Nat.pos_of_ne_zero hN
  unfold cauchyDensityWeight
  calc
    _ ≤ (∏ i, (1 + x i ^ 2) ^ (p / 2)) *
        (∏ i, (1 + x i ^ 2) ^ (N - 1)) *
        ∏ i, (1 + x i ^ 2) ^ (-((N : ℝ) + s)) := by
      have hb : 0 ≤ ∏ i : Fin N, (1 + x i ^ 2) ^ (p / 2) :=
        Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (by positivity) _)
      have hw : 0 ≤ ∏ i : Fin N, (1 + x i ^ 2) ^ (-((N : ℝ) + s)) :=
        Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (by positivity) _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (squaredVandermonde_le x) hb) hw
    _ = _ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hpos : 0 < 1 + x i ^ 2 := by positivity
      rw [← Real.rpow_natCast (1 + x i ^ 2) (N - 1),
        ← Real.rpow_add hpos, ← Real.rpow_add hpos]
      congr 1
      rw [Nat.cast_sub hN']
      simp only [Nat.cast_one]
      ring

/-- The factorized Cauchy majorant is integrable at every strict moment order. -/
theorem integrable_cauchy_envelope (N : ℕ) {s p : ℝ} (hp : p < 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ =>
      ∏ i, (1 + x i ^ 2) ^ (-(s + 1 - p / 2))) := by
  have ha : 1 / 2 < s + 1 - p / 2 := by linarith
  exact Integrable.fintype_prod (fun _ => integrable_one_add_sq_rpow ha)


/-- Polynomial absolute powers are bounded by their quadratic bracket powers. -/
theorem abs_rpow_le_one_add_sq_rpow {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    |x| ^ p ≤ (1 + x ^ 2) ^ (p / 2) := by
  calc
    |x| ^ p = (|x| ^ (2 : ℝ)) ^ (p / 2) := by
      rw [← Real.rpow_mul (abs_nonneg x)]
      congr 1
      ring
    _ = (x ^ 2) ^ (p / 2) := by simp only [Real.rpow_two, sq_abs]
    _ ≤ _ := Real.rpow_le_rpow (sq_nonneg x) (by linarith) (by linarith)

theorem cauchyDensityWeight_nonneg (N : ℕ) (s : ℝ) (x : Fin N → ℝ) :
    0 ≤ cauchyDensityWeight N s x :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (by positivity) _))

@[fun_prop]
theorem measurable_cauchyDensityWeight (N : ℕ) (s : ℝ) :
    Measurable (cauchyDensityWeight N s) := by
  unfold cauchyDensityWeight squaredVandermonde
  simp only [Matrix.det_vandermonde]
  fun_prop

/-- Absolute product moments have the same integrable factorized envelope. -/
theorem product_abs_rpow_cauchyDensityWeight_le (N : ℕ) (s : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (x : Fin N → ℝ) :
    (∏ i, |x i| ^ p) * cauchyDensityWeight N s x ≤
      ∏ i, (1 + x i ^ 2) ^ (-(s + 1 - p / 2)) := by
  apply le_trans _ (bracket_cauchyDensityWeight_le N s p x)
  apply mul_le_mul_of_nonneg_right _ (cauchyDensityWeight_nonneg N s x)
  apply Finset.prod_le_prod₀
  · intro i _
    exact Real.rpow_nonneg (abs_nonneg _) _
  · intro i _
    exact abs_rpow_le_one_add_sq_rpow hp (x i)

/-- Bracket moments of the labelled Cauchy density are integrable below the
strict moment threshold; the empty product gives the zero-dimensional case. -/
theorem integrable_bracket_cauchyDensityWeight (N : ℕ) {s p : ℝ} (hp : p < 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ =>
      (∏ i, (1 + x i ^ 2) ^ (p / 2)) * cauchyDensityWeight N s x) := by
  apply (integrable_cauchy_envelope N hp).mono'
  · exact (by fun_prop : Measurable (fun x : Fin N → ℝ =>
      (∏ i, (1 + x i ^ 2) ^ (p / 2)) * cauchyDensityWeight N s x)).aestronglyMeasurable
  · exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (by positivity) _))
        (cauchyDensityWeight_nonneg N s x))]
      exact bracket_cauchyDensityWeight_le N s p x)

/-- The strict determinant/product moment bound of Section 3.1. -/
theorem integrable_product_abs_rpow_cauchyDensityWeight (N : ℕ) {s p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ =>
      (∏ i, |x i| ^ p) * cauchyDensityWeight N s x) := by
  apply (integrable_cauchy_envelope N hp).mono'
  · exact (by fun_prop : Measurable (fun x : Fin N → ℝ =>
      (∏ i, |x i| ^ p) * cauchyDensityWeight N s x)).aestronglyMeasurable
  · exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _))
        (cauchyDensityWeight_nonneg N s x))]
      exact product_abs_rpow_cauchyDensityWeight_le N s hp0 x)

/-- A reusable vector-valued majorant for polynomial observables and parameter
derivatives in Section 4. Only the per-coordinate bracket budget matters. -/
theorem integrable_smul_cauchyDensityWeight_of_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) {s p : ℝ}
    (hp : p < 2 * s + 1) (f : (Fin N → ℝ) → E)
    (hf : AEStronglyMeasurable f volume) (C : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ C * ∏ i, (1 + x i ^ 2) ^ (p / 2)) :
    Integrable (fun x => cauchyDensityWeight N s x • f x) := by
  apply ((integrable_bracket_cauchyDensityWeight N hp).const_mul C).mono'
  · exact (measurable_cauchyDensityWeight N s).aestronglyMeasurable.smul hf
  · exact ae_of_all _ (fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cauchyDensityWeight_nonneg N s x)]
      have h := mul_le_mul_of_nonneg_left (hbound x) (cauchyDensityWeight_nonneg N s x)
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h)


/-- Product-form adapter for labelled Cauchy density conventions. -/
theorem squaredVandermonde_eq_prod {N : ℕ} (x : Fin N → ℝ) :
    squaredVandermonde x = ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2 := by
  unfold squaredVandermonde
  rw [Matrix.det_vandermonde]
  simp_rw [← Finset.prod_pow]

/-- The moment of the product itself, as used for matrix determinants. -/
theorem integrable_abs_prod_rpow_cauchyDensityWeight (N : ℕ) {s p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < 2 * s + 1) :
    Integrable (fun x : Fin N → ℝ =>
      |∏ i, x i| ^ p * cauchyDensityWeight N s x) := by
  have heq (x : Fin N → ℝ) : |∏ i, x i| ^ p = ∏ i, |x i| ^ p := by
    rw [Finset.abs_prod, ← Real.finsetProd_rpow Finset.univ _ (fun i _ => abs_nonneg _) p]
  simpa only [heq] using integrable_product_abs_rpow_cauchyDensityWeight N hp0 hp

end ExchangeableArrays
