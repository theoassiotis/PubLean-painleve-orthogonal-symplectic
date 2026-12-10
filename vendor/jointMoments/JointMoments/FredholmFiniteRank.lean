import JointMoments.MarkedFredholmSeries
import ISDE.Intertwiners.HuaPickrellFiniteCorrelations

/-! Finite-rank Fredholm integral identities for real signed marks.
This is the finite-dimensional determinant bridge underlying Bufetov,
arXiv:1409.2068v3, Proposition 2.7. The Gram-minor argument follows the
checked proof in the pinned ISDE HuaPickrellFiniteCorrelations module;
Andréief supplies the exact factorial and actual Bochner integrability. -/

open Filter Finset MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace JointMoments
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- The literal real finite-feature kernel. No orthonormality is required. -/
def finiteFeatureKernel {n : ℕ} (u : Fin n → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i, u i p.1 * u i p.2

/-- The signed marked feature moment matrix. -/
def finiteFeatureMomentMatrix {n : ℕ} (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x, m x * (u i x * u j x)

/-- The finite characteristic determinant whose coefficients are the
Fredholm integral terms. -/
def finiteFeatureFredholmPolynomial {n : ℕ} (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ) :
    Polynomial ℝ :=
  Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
    (finiteFeatureMomentMatrix u m).map Polynomial.C)

private theorem integrable_marked_feature_det_sq {k : ℕ} (f : Fin k → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (f i x * f j x))) :
    Integrable (fun x : Fin k → ℝ =>
      (∏ i, m (x i)) * (Matrix.of (fun i j => f i (x j))).det ^ 2) := by
  have hprod (i j : Fin k) : Integrable (fun x => f i x * (m x * f j x)) := by
    convert hint i j using 1
    funext x
    ring
  have h := InterlacingDiffusions.integrable_andreief volume f (fun i x => m x * f i x) hprod
  refine h.congr (Eventually.of_forall fun x => ?_)
  change (Matrix.of (fun i j => f i (x j))).det *
    (Matrix.of (fun i j => m (x j) * f i (x j))).det = _
  rw [show (Matrix.of (fun i j => m (x j) * f i (x j))).det = _ from
    Matrix.det_mul_row (fun j => m (x j)) (Matrix.of (fun i j => f i (x j)))]
  ring

private theorem det_gram_eq_sum_principal_minors {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    (A * A.transpose).det = ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((A.transpose * A).submatrix (Subtype.val : t → Fin n) Subtype.val).det := by
  have h := Matrix.det_one_add_mul_comm ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)
    (A.transpose.map Polynomial.C)
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] at h
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) h
  have htop : Polynomial.coeff (Matrix.det ((1 : Matrix (Fin k) (Fin k) (Polynomial ℝ)) +
      (Polynomial.X : Polynomial ℝ) • (A * A.transpose).map Polynomial.C)) k =
      (A * A.transpose).det := by
    simpa only [add_comm, Fintype.card_fin, Matrix.map_one _ (map_zero _) (map_one _)] using
      Polynomial.coeff_det_X_add_C_card (A * A.transpose) (1 : Matrix (Fin k) (Fin k) ℝ)
  exact htop.symm.trans (hc.trans (Matrix.coeff_det_one_add_X_smul_eq_sum_minors _ k))

private def finiteFeatureMatrix {k n : ℕ} (u : Fin n → ℝ → ℝ) (y : Fin k → ℝ) :
    Matrix (Fin k) (Fin n) ℝ := fun i j => u j (y i)

private theorem finiteFeatureKernel_det_eq_sum_minors {k n : ℕ}
    (u : Fin n → ℝ → ℝ) (y : Fin k → ℝ) :
    (Matrix.of (fun i j => finiteFeatureKernel u (y i, y j))).det =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (((finiteFeatureMatrix u y).transpose * finiteFeatureMatrix u y).submatrix
          (Subtype.val : t → Fin n) Subtype.val).det :=
  det_gram_eq_sum_principal_minors (finiteFeatureMatrix u y)

private theorem finiteFeatureMatrix_minor_eq_sq {k n : ℕ} (u : Fin n → ℝ → ℝ)
    {t : Finset (Fin n)} (e : Fin k ≃ t) (y : Fin k → ℝ) :
    (((finiteFeatureMatrix u y).transpose * finiteFeatureMatrix u y).submatrix
      (Subtype.val : t → Fin n) Subtype.val).det =
      (Matrix.of (fun i j => u (e i).val (y j))).det ^ 2 := by
  let A := finiteFeatureMatrix u y
  let F : Matrix (Fin k) (Fin k) ℝ := fun i j => u (e i).val (y j)
  calc
    _ = (((A.transpose * A).submatrix Subtype.val Subtype.val).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = (F * F.transpose).det := rfl
    _ = _ := by rw [Matrix.det_mul, Matrix.det_transpose, pow_two]; rfl

/-- The actual marked correlation integral is factorial times the sum of
principal marked moment minors. This includes zero rank and ranks above n. -/
theorem integral_finiteFeatureKernel_det {n : ℕ} (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (u i x * u j x))) (k : ℕ) :
    (∫ y : Row k, (∏ i, m (y i)) *
      (Matrix.of (fun i j => finiteFeatureKernel u (y i, y j))).det) =
      (k.factorial : ℝ) * ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ((finiteFeatureMomentMatrix u m).submatrix
          (Subtype.val : t → Fin n) Subtype.val).det := by
  let T := (Finset.univ : Finset (Fin n)).powersetCard k
  let e (t : Finset (Fin n)) (ht : t ∈ T) : Fin k ≃ t :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans (mem_powersetCard.mp ht).2)).symm
  have hInt (t : Finset (Fin n)) (ht : t ∈ T) : Integrable (fun y : Fin k → ℝ =>
      (∏ i, m (y i)) *
        (((finiteFeatureMatrix u y).transpose * finiteFeatureMatrix u y).submatrix
          (Subtype.val : t → Fin n) Subtype.val).det) := by
    simp_rw [finiteFeatureMatrix_minor_eq_sq u (e t ht)]
    exact integrable_marked_feature_det_sq _ m (fun i j => hint (e t ht i).val (e t ht j).val)
  simp_rw [finiteFeatureKernel_det_eq_sum_minors, Finset.mul_sum]
  rw [integral_finsetSum _ hInt]
  apply Finset.sum_congr rfl
  intro t ht
  simp_rw [finiteFeatureMatrix_minor_eq_sq u (e t ht)]
  rw [ISDE.integral_weighted_feature_det_sq]
  · congr 1
    exact Matrix.det_submatrix_equiv_self (e t ht)
      ((finiteFeatureMomentMatrix u m).submatrix Subtype.val Subtype.val)
  · intro i j
    exact hint (e t ht i).val (e t ht j).val



/-- Mixed marked feature products give genuine Bochner integrability of
every marked finite-kernel determinant. -/
theorem integrable_marked_finiteFeatureKernel_det {n : ℕ}
    (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (u i x * u j x))) (k : ℕ) :
    Integrable (fun y : Row k => (∏ i, m (y i)) *
      (Matrix.of (fun i j => finiteFeatureKernel u (y i, y j))).det) := by
  simp_rw [finiteFeatureKernel_det_eq_sum_minors, Finset.mul_sum]
  apply integrable_finsetSum
  intro t ht
  let e : Fin k ≃ t :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans (mem_powersetCard.mp ht).2)).symm
  simp_rw [finiteFeatureMatrix_minor_eq_sq u e]
  exact integrable_marked_feature_det_sq _ m (fun i j => hint (e i).val (e j).val)

/-- Each Fredholm integral term is precisely the corresponding coefficient
of the finite feature determinant, including the empty term 1. -/
theorem annularFredholmTerm_finiteFeatureKernel_eq_coeff {n : ℕ}
    (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (u i x * u j x))) (k : ℕ) :
    annularFredholmTerm (finiteFeatureKernel u) m k =
      (finiteFeatureFredholmPolynomial u m).coeff k := by
  cases k with
  | zero =>
    simp [annularFredholmTerm, finiteFeatureFredholmPolynomial,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  | succ k =>
    rw [annularFredholmTerm, integral_finiteFeatureKernel_det u m hint,
      finiteFeatureFredholmPolynomial, Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (k + 1)), one_mul]

/-- Terms above the number of features vanish exactly. -/
theorem annularFredholmTerm_finiteFeatureKernel_eq_zero {n : ℕ}
    (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (u i x * u j x)))
    {k : ℕ} (hk : n < k) : annularFredholmTerm (finiteFeatureKernel u) m k = 0 := by
  rw [annularFredholmTerm_finiteFeatureKernel_eq_coeff u m hint,
    finiteFeatureFredholmPolynomial, Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- The finite-rank Fredholm series is genuinely summable: only the first
n+1 terms can be nonzero. -/
theorem summable_annularFredholmTerm_finiteFeatureKernel {n : ℕ}
    (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (u i x * u j x))) :
    Summable (annularFredholmTerm (finiteFeatureKernel u) m) := by
  apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
  intro k hk
  exact annularFredholmTerm_finiteFeatureKernel_eq_zero u m hint
    (by simp only [Finset.mem_range] at hk; omega)

/-- The real signed finite-rank Fredholm integral series equals its actual
finite moment-matrix determinant. There is no positivity or boundedness
premise on the mark. -/
theorem tsum_annularFredholmTerm_finiteFeatureKernel {n : ℕ}
    (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (u i x * u j x))) :
    (∑' k, annularFredholmTerm (finiteFeatureKernel u) m k) =
      (1 + finiteFeatureMomentMatrix u m).det := by
  let p := finiteFeatureFredholmPolynomial u m
  have hdeg : p.natDegree ≤ n := by
    simpa only [p, finiteFeatureFredholmPolynomial, add_comm, Fintype.card_fin,
      Matrix.map_one _ (map_zero _) (map_one _)] using
      Polynomial.natDegree_det_X_add_C_le (finiteFeatureMomentMatrix u m)
        (1 : Matrix (Fin n) (Fin n) ℝ)
  calc
    _ = ∑ k ∈ Finset.range (n + 1), annularFredholmTerm (finiteFeatureKernel u) m k := by
      apply tsum_eq_sum
      intro k hk
      exact annularFredholmTerm_finiteFeatureKernel_eq_zero u m hint
        (by simp only [Finset.mem_range] at hk; omega)
    _ = ∑ k ∈ Finset.range (n + 1), p.coeff k := by
      apply Finset.sum_congr rfl
      intro k _
      exact annularFredholmTerm_finiteFeatureKernel_eq_coeff u m hint k
    _ = p.eval 1 := by
      rw [Polynomial.eval_eq_sum_range' (show p.natDegree < n + 1 by omega)]
      simp only [one_pow, mul_one]
    _ = _ := by
      simpa only [p, finiteFeatureFredholmPolynomial, one_smul] using
        ISDE.eval_det_one_add_X_smul (finiteFeatureMomentMatrix u m) 1


/-- For a measurable signed mark, integrability of its absolute weighted
feature squares supplies all mixed products by the elementary Young bound. -/
theorem integrable_marked_feature_products_of_abs_squares {n : ℕ}
    (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hu : ∀ i, Measurable (u i)) (hm : Measurable m)
    (hdiag : ∀ i, Integrable (fun x => |m x| * u i x ^ 2)) :
    ∀ i j, Integrable (fun x => m x * (u i x * u j x)) := by
  intro i j
  apply (((hdiag i).add (hdiag j)).div_const 2).mono'
    (hm.mul ((hu i).mul (hu j))).aestronglyMeasurable
  filter_upwards [] with x
  have hyoung : |u i x| * |u j x| ≤ (u i x ^ 2 + u j x ^ 2) / 2 := by
    nlinarith [sq_nonneg (|u i x| - |u j x|), sq_abs (u i x), sq_abs (u j x)]
  change ‖m x * (u i x * u j x)‖ ≤ (|m x| * u i x ^ 2 + |m x| * u j x ^ 2) / 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc
    _ ≤ |m x| * ((u i x ^ 2 + u j x ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hyoung (abs_nonneg _)
    _ = _ := by ring

/-- The finite-dimensional signed Fredholm identity under the literal
absolute weighted-square integrability condition. Marks may be negative,
unbounded, or vanish; the feature family need not be orthonormal. -/
theorem tsum_annularFredholmTerm_finiteFeatureKernel_of_abs_squares {n : ℕ}
    (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hu : ∀ i, Measurable (u i)) (hm : Measurable m)
    (hdiag : ∀ i, Integrable (fun x => |m x| * u i x ^ 2)) :
    (∑' k, annularFredholmTerm (fun p => ∑ i, u i p.1 * u i p.2) m k) =
      Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of (fun i j => ∫ x, m x * (u i x * u j x))) :=
  tsum_annularFredholmTerm_finiteFeatureKernel u m
    (integrable_marked_feature_products_of_abs_squares u m hu hm hdiag)


/-- A finite kernel with different left and right real feature families. -/
def finitePairedFeatureKernel {n : ℕ} (e f : Fin n → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i, e i p.1 * f i p.2

/-- The moment matrix has right features in its first slot, so its entries
are exactly the finite matrix representing the marked kernel composition. -/
def finitePairedFeatureMomentMatrix {n : ℕ} (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x, m x * (f i x * e j x)

def finitePairedFeatureFredholmPolynomial {n : ℕ} (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ) :
    Polynomial ℝ :=
  Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
    (finitePairedFeatureMomentMatrix e f m).map Polynomial.C)

private theorem marked_feature_det_product {k : ℕ} (f g : Fin k → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (f i x * g j x))) :
    Integrable (fun x : Row k => (∏ i, m (x i)) *
      ((Matrix.of (fun i j => f i (x j))).det * (Matrix.of (fun i j => g i (x j))).det)) ∧
    (∫ x : Row k, (∏ i, m (x i)) *
      ((Matrix.of (fun i j => f i (x j))).det * (Matrix.of (fun i j => g i (x j))).det)) =
      (k.factorial : ℝ) * Matrix.det (Matrix.of (fun i j => ∫ x, m x * (f i x * g j x))) := by
  have hprod (i j : Fin k) : Integrable (fun x => f i x * (m x * g j x)) := by
    convert hint i j using 1
    funext x
    ring
  have hi := InterlacingDiffusions.integrable_andreief volume f (fun i x => m x * g i x) hprod
  have he := InterlacingDiffusions.integral_andreief volume f (fun i x => m x * g i x) hprod
  have hpoint (x : Row k) :
      (Matrix.of (fun i j => f i (x j))).det *
        (Matrix.of (fun i j => m (x j) * g i (x j))).det =
      (∏ i, m (x i)) *
        ((Matrix.of (fun i j => f i (x j))).det * (Matrix.of (fun i j => g i (x j))).det) := by
    rw [show (Matrix.of (fun i j => m (x j) * g i (x j))).det = _ from
      Matrix.det_mul_row (fun j => m (x j)) (Matrix.of (fun i j => g i (x j)))]
    ring
  simp_rw [hpoint] at hi he
  refine ⟨hi, ?_⟩
  convert he using 2
  congr 1
  ext i j
  apply integral_congr_ae
  filter_upwards [] with x
  ring

private theorem det_rect_mul_eq_sum_principal_minors {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).det = ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((B * A).submatrix (Subtype.val : t → Fin n) Subtype.val).det := by
  have h := Matrix.det_one_add_mul_comm ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)
    (B.map Polynomial.C)
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] at h
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) h
  have htop : Polynomial.coeff (Matrix.det ((1 : Matrix (Fin k) (Fin k) (Polynomial ℝ)) +
      (Polynomial.X : Polynomial ℝ) • (A * B).map Polynomial.C)) k = (A * B).det := by
    simpa only [add_comm, Fintype.card_fin, Matrix.map_one _ (map_zero _) (map_one _)] using
      Polynomial.coeff_det_X_add_C_card (A * B) (1 : Matrix (Fin k) (Fin k) ℝ)
  exact htop.symm.trans (hc.trans (Matrix.coeff_det_one_add_X_smul_eq_sum_minors _ k))

private theorem finitePairedFeatureKernel_det_eq_sum_minors {k n : ℕ}
    (e f : Fin n → ℝ → ℝ) (y : Row k) :
    (Matrix.of (fun i j => finitePairedFeatureKernel e f (y i, y j))).det =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (((finiteFeatureMatrix f y).transpose * finiteFeatureMatrix e y).submatrix
          (Subtype.val : t → Fin n) Subtype.val).det :=
  det_rect_mul_eq_sum_principal_minors (finiteFeatureMatrix e y) (finiteFeatureMatrix f y).transpose

private theorem finitePairedFeatureMatrix_minor_eq {k n : ℕ} (e f : Fin n → ℝ → ℝ)
    {t : Finset (Fin n)} (a : Fin k ≃ t) (y : Row k) :
    (((finiteFeatureMatrix f y).transpose * finiteFeatureMatrix e y).submatrix
      (Subtype.val : t → Fin n) Subtype.val).det =
      (Matrix.of (fun i j => f (a i).val (y j))).det *
        (Matrix.of (fun i j => e (a i).val (y j))).det := by
  let F : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j => f (a i).val (y j))
  let E : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j => e (a i).val (y j))
  calc
    _ = ((((finiteFeatureMatrix f y).transpose * finiteFeatureMatrix e y).submatrix
        Subtype.val Subtype.val).submatrix a a).det := (Matrix.det_submatrix_equiv_self a _).symm
    _ = (F * E.transpose).det := rfl
    _ = _ := by rw [Matrix.det_mul, Matrix.det_transpose]

/-- The paired real feature integral identity, with explicit mixed-product
integrability and the exact factorial. -/
theorem integral_finitePairedFeatureKernel_det {n : ℕ}
    (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (f i x * e j x))) (k : ℕ) :
    (∫ y : Row k, (∏ i, m (y i)) *
      (Matrix.of (fun i j => finitePairedFeatureKernel e f (y i, y j))).det) =
      (k.factorial : ℝ) * ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ((finitePairedFeatureMomentMatrix e f m).submatrix
          (Subtype.val : t → Fin n) Subtype.val).det := by
  let T := (Finset.univ : Finset (Fin n)).powersetCard k
  let a (t : Finset (Fin n)) (ht : t ∈ T) : Fin k ≃ t :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans (mem_powersetCard.mp ht).2)).symm
  have hPair (t : Finset (Fin n)) (ht : t ∈ T) :=
    marked_feature_det_product (fun i x => f (a t ht i).val x)
      (fun i x => e (a t ht i).val x) m (fun i j => hint (a t ht i).val (a t ht j).val)
  simp_rw [finitePairedFeatureKernel_det_eq_sum_minors, Finset.mul_sum]
  rw [integral_finsetSum _ (fun t ht => by
    simp_rw [finitePairedFeatureMatrix_minor_eq e f (a t ht)]
    exact (hPair t ht).1)]
  apply Finset.sum_congr rfl
  intro t ht
  simp_rw [finitePairedFeatureMatrix_minor_eq e f (a t ht)]
  rw [(hPair t ht).2]
  congr 1
  exact Matrix.det_submatrix_equiv_self (a t ht)
    ((finitePairedFeatureMomentMatrix e f m).submatrix Subtype.val Subtype.val)

/-- Every paired-kernel integral is genuinely Bochner integrable. -/
theorem integrable_marked_finitePairedFeatureKernel_det {n : ℕ}
    (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (f i x * e j x))) (k : ℕ) :
    Integrable (fun y : Row k => (∏ i, m (y i)) *
      (Matrix.of (fun i j => finitePairedFeatureKernel e f (y i, y j))).det) := by
  simp_rw [finitePairedFeatureKernel_det_eq_sum_minors, Finset.mul_sum]
  apply integrable_finsetSum
  intro t ht
  let a : Fin k ≃ t :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans (mem_powersetCard.mp ht).2)).symm
  simp_rw [finitePairedFeatureMatrix_minor_eq e f a]
  exact (marked_feature_det_product (fun i x => f (a i).val x)
    (fun i x => e (a i).val x) m (fun i j => hint (a i).val (a j).val)).1

/-- The exact paired-kernel Fredholm coefficients. -/
theorem annularFredholmTerm_finitePairedFeatureKernel_eq_coeff {n : ℕ}
    (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (f i x * e j x))) (k : ℕ) :
    annularFredholmTerm (finitePairedFeatureKernel e f) m k =
      (finitePairedFeatureFredholmPolynomial e f m).coeff k := by
  cases k with
  | zero =>
    simp [annularFredholmTerm, finitePairedFeatureFredholmPolynomial,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  | succ k =>
    rw [annularFredholmTerm, integral_finitePairedFeatureKernel_det e f m hint,
      finitePairedFeatureFredholmPolynomial, Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (k + 1)), one_mul]


/-- Paired-feature Fredholm terms vanish above the finite feature count. -/
theorem annularFredholmTerm_finitePairedFeatureKernel_eq_zero {n : ℕ}
    (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (f i x * e j x)))
    {k : ℕ} (hk : n < k) : annularFredholmTerm (finitePairedFeatureKernel e f) m k = 0 := by
  rw [annularFredholmTerm_finitePairedFeatureKernel_eq_coeff e f m hint,
    finitePairedFeatureFredholmPolynomial, Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- The paired-feature Fredholm series has finite support and is summable. -/
theorem summable_annularFredholmTerm_finitePairedFeatureKernel {n : ℕ}
    (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (f i x * e j x))) :
    Summable (annularFredholmTerm (finitePairedFeatureKernel e f) m) := by
  apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
  intro k hk
  exact annularFredholmTerm_finitePairedFeatureKernel_eq_zero e f m hint
    (by simp only [Finset.mem_range] at hk; omega)

/-- The paired finite-feature Fredholm series equals det(I+M), with
M_{ij}=∫m f_i e_j and no symmetry premise on the kernel. -/
theorem tsum_annularFredholmTerm_finitePairedFeatureKernel {n : ℕ}
    (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (f i x * e j x))) :
    (∑' k, annularFredholmTerm (finitePairedFeatureKernel e f) m k) =
      (1 + finitePairedFeatureMomentMatrix e f m).det := by
  let p := finitePairedFeatureFredholmPolynomial e f m
  have hdeg : p.natDegree ≤ n := by
    simpa only [p, finitePairedFeatureFredholmPolynomial, add_comm, Fintype.card_fin,
      Matrix.map_one _ (map_zero _) (map_one _)] using
      Polynomial.natDegree_det_X_add_C_le (finitePairedFeatureMomentMatrix e f m)
        (1 : Matrix (Fin n) (Fin n) ℝ)
  have hz (k : ℕ) (hk : k ∉ Finset.range (n + 1)) :
      annularFredholmTerm (finitePairedFeatureKernel e f) m k = 0 := by
    exact annularFredholmTerm_finitePairedFeatureKernel_eq_zero e f m hint
      (by simp only [Finset.mem_range] at hk; omega)
  calc
    _ = ∑ k ∈ Finset.range (n + 1), annularFredholmTerm (finitePairedFeatureKernel e f) m k :=
      tsum_eq_sum hz
    _ = ∑ k ∈ Finset.range (n + 1), p.coeff k := by
      apply Finset.sum_congr rfl
      intro k _
      exact annularFredholmTerm_finitePairedFeatureKernel_eq_coeff e f m hint k
    _ = p.eval 1 := by
      rw [Polynomial.eval_eq_sum_range' (show p.natDegree < n + 1 by omega)]
      simp only [one_pow, mul_one]
    _ = _ := by
      simpa only [p, finitePairedFeatureFredholmPolynomial, one_smul] using
        ISDE.eval_det_one_add_X_smul (finitePairedFeatureMomentMatrix e f m) 1


/-- Absolute weighted squares of both real feature families imply every
mixed signed marked product needed in the paired determinant formula. -/
theorem integrable_marked_paired_products_of_abs_squares {n : ℕ}
    (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (he : ∀ i, Measurable (e i)) (hf : ∀ i, Measurable (f i)) (hm : Measurable m)
    (hE : ∀ i, Integrable (fun x => |m x| * e i x ^ 2))
    (hF : ∀ i, Integrable (fun x => |m x| * f i x ^ 2)) :
    ∀ i j, Integrable (fun x => m x * (f i x * e j x)) := by
  intro i j
  apply (((hF i).add (hE j)).div_const 2).mono'
    (hm.mul ((hf i).mul (he j))).aestronglyMeasurable
  filter_upwards [] with x
  have hyoung : |f i x| * |e j x| ≤ (f i x ^ 2 + e j x ^ 2) / 2 := by
    nlinarith [sq_nonneg (|f i x| - |e j x|), sq_abs (f i x), sq_abs (e j x)]
  change ‖m x * (f i x * e j x)‖ ≤ (|m x| * f i x ^ 2 + |m x| * e j x ^ 2) / 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc
    _ ≤ |m x| * ((f i x ^ 2 + e j x ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hyoung (abs_nonneg _)
    _ = _ := by ring

/-- The signed paired-feature Fredholm formula with literal square
integrability assumptions; its matrix entries are ∫m f_i e_j. -/
theorem tsum_annularFredholmTerm_finitePairedFeatureKernel_of_abs_squares {n : ℕ}
    (e f : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (he : ∀ i, Measurable (e i)) (hf : ∀ i, Measurable (f i)) (hm : Measurable m)
    (hE : ∀ i, Integrable (fun x => |m x| * e i x ^ 2))
    (hF : ∀ i, Integrable (fun x => |m x| * f i x ^ 2)) :
    (∑' k, annularFredholmTerm (fun p => ∑ i, e i p.1 * f i p.2) m k) =
      Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.of (fun i j => ∫ x, m x * (f i x * e j x))) :=
  tsum_annularFredholmTerm_finitePairedFeatureKernel e f m
    (integrable_marked_paired_products_of_abs_squares e f m he hf hm hE hF)

/-- A finite matrix acts on the feature index. -/
def matrixTransformedFeature {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ → ℝ) (i : Fin n) (x : ℝ) : ℝ := ∑ j, B i j * u j x

private theorem marked_matrixTransformedFeature {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (i j : Fin n) (x : ℝ) :
    m x * (matrixTransformedFeature B u i x * u j x) =
      ∑ l, B i l * (m x * (u l x * u j x)) := by
  simp only [matrixTransformedFeature, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- A fixed finite matrix preserves the mixed integrability requirements
when inserted into one slot of the feature kernel. -/
theorem integrable_marked_matrixTransformedFeature {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (u i x * u j x))) :
    ∀ i j, Integrable (fun x => m x * (matrixTransformedFeature B u i x * u j x)) := by
  intro i j
  simp_rw [marked_matrixTransformedFeature]
  exact integrable_finsetSum _ (fun l _ => (hint l j).const_mul (B i l))

/-- The marked paired moment matrix for u and B u is exactly B M. -/
theorem finitePairedFeatureMomentMatrix_matrixTransformedFeature {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (u i x * u j x))) :
    finitePairedFeatureMomentMatrix u (matrixTransformedFeature B u) m =
      B * finiteFeatureMomentMatrix u m := by
  ext i j
  change (∫ x, m x * (matrixTransformedFeature B u i x * u j x)) = _
  simp_rw [marked_matrixTransformedFeature]
  rw [integral_finsetSum _ (fun l _ => (hint l j).const_mul (B i l))]
  simp only [integral_const_mul, Matrix.mul_apply, finiteFeatureMomentMatrix]

/-- The finite Fredholm bridge for a matrix B inserted into the right
feature slot. No square root, symmetry, positivity or invertibility of B
is needed. This applies in particular to the actual cut inverse matrix. -/
theorem tsum_annularFredholmTerm_matrixTransformedFeature {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => m x * (u i x * u j x))) :
    (∑' k, annularFredholmTerm
      (fun p => ∑ i, u i p.1 * (∑ j, B i j * u j p.2)) m k) =
      (1 + B * finiteFeatureMomentMatrix u m).det := by
  have h := tsum_annularFredholmTerm_finitePairedFeatureKernel u
    (matrixTransformedFeature B u) m (integrable_marked_matrixTransformedFeature B u m hint)
  rw [finitePairedFeatureMomentMatrix_matrixTransformedFeature B u m hint] at h
  exact h

/-- The matrix-transformed formula under the same measurable signed-mark
and absolute weighted-square hypotheses as the ordinary Gram formula. -/
theorem tsum_annularFredholmTerm_matrixTransformedFeature_of_abs_squares {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ → ℝ) (m : ℝ → ℝ)
    (hu : ∀ i, Measurable (u i)) (hm : Measurable m)
    (hdiag : ∀ i, Integrable (fun x => |m x| * u i x ^ 2)) :
    (∑' k, annularFredholmTerm
      (fun p => ∑ i, u i p.1 * (∑ j, B i j * u j p.2)) m k) =
      (1 + B * finiteFeatureMomentMatrix u m).det :=
  tsum_annularFredholmTerm_matrixTransformedFeature B u m
    (integrable_marked_feature_products_of_abs_squares u m hu hm hdiag)

end
end JointMoments
