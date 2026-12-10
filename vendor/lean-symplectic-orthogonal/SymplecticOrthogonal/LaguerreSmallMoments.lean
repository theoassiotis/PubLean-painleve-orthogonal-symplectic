import SymplecticOrthogonal.LaguerreBoundaryStatistics
import InverseWishart.LaguerreCorrelation
import JointMoments.FiniteCharacteristicHankel
import Batteries.Tactic.OpenPrivate

/-! Finite gamma integrals for the low-order inverse elementary moments.
The usual increasing-exponent alternant convention is used throughout. -/

open Filter MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace SymplecticOrthogonal

noncomputable section

open InverseWishart
open private measurable_laguerreKernelDet laguerreKernelDet_nonneg
  from InverseWishart.LaguerreCorrelation
open private positive_monomial_moment from InverseWishart.LaguerreMoments

private def rowAlternant {n : ℕ} (p : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j => x i ^ p j)).det

private def weightedAlternant {n : ℕ} (b : ℝ) (p : Fin n → ℕ)
    (x : Fin n → InverseWishart.Positive) : ℝ :=
  (Matrix.vandermonde (positiveCoordinates x)).det * rowAlternant p (positiveCoordinates x) *
    ∏ i, laguerreWeight b (x i).val

private def gammaAlternant {n : ℕ} (b : ℝ) (p : Fin n → ℕ) : ℝ :=
  (Matrix.of (fun (i j : Fin n) => Real.Gamma (b + ((i.val + p j : ℕ) : ℝ) + 1))).det

private theorem integrable_weightedAlternant {n : ℕ} {b : ℝ} (hb : -1 < b)
    (p : Fin n → ℕ) :
    Integrable (weightedAlternant b p) (Measure.pi (fun _ : Fin n => positiveLebesgue)) := by
  classical
  have hex (x : Fin n → InverseWishart.Positive) : weightedAlternant b p x =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ i, (x i).val ^ ((τ i).val + p (σ i)) * laguerreWeight b (x i).val := by
    unfold weightedAlternant rowAlternant
    rw [← Matrix.det_transpose (Matrix.vandermonde _), ← Matrix.det_transpose (Matrix.of _)]
    simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.of_apply, positiveCoordinates, Finset.sum_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    apply sum_congr rfl
    intro τ _
    simp only [pow_add, Finset.prod_mul_distrib, mul_assoc]
    ac_rfl
  rw [funext hex]
  apply integrable_finsetSum
  intro σ _
  apply integrable_finsetSum
  intro τ _
  exact (Integrable.fintype_prod (fun i => (positive_monomial_moment b hb
    ((τ i).val + p (σ i))).1)).const_mul _

private theorem integral_weightedAlternant {n : ℕ} {b : ℝ} (hb : -1 < b) (p : Fin n → ℕ) :
    (∫ x, weightedAlternant b p x ∂Measure.pi (fun _ : Fin n => positiveLebesgue)) =
      (n.factorial : ℝ) * gammaAlternant b p := by
  let f (i : Fin n) (x : InverseWishart.Positive) : ℂ := (x.val : ℂ) ^ i.val
  let g (j : Fin n) (x : InverseWishart.Positive) : ℂ :=
    (x.val : ℂ) ^ p j * (laguerreWeight b x.val : ℂ)
  have hfg (i j : Fin n) (x : InverseWishart.Positive) :
      f i x * g j x = (x.val ^ (i.val + p j) * laguerreWeight b x.val : ℝ) := by
    simp only [f, g, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_assoc]
  have hi (i j : Fin n) : Integrable (fun x => f i x * g j x) positiveLebesgue :=
    (positive_monomial_moment b hb (i.val + p j)).1.ofReal.congr
      (Eventually.of_forall fun x => (hfg i j x).symm)
  have hA := JointMoments.complex_andreief positiveLebesgue f g hi
  have hentry (i j : Fin n) : (∫ x, f i x * g j x ∂positiveLebesgue) =
      (Real.Gamma (b + ((i.val + p j : ℕ) : ℝ) + 1) : ℂ) := by
    simp_rw [hfg, integral_complex_ofReal, (positive_monomial_moment b hb (i.val + p j)).2]
  have hdet : Matrix.det (fun i j => ∫ x, f i x * g j x ∂positiveLebesgue) =
      (gammaAlternant b p : ℂ) := by
    simp_rw [hentry]
    exact (Complex.ofRealHom.map_det (Matrix.of _)).symm
  have hIntegrand (x : Fin n → InverseWishart.Positive) :
      Matrix.det (fun i j => f j (x i)) * Matrix.det (fun i j => g j (x i)) =
        (weightedAlternant b p x : ℂ) := by
    let V := Matrix.vandermonde (positiveCoordinates x)
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => (x i).val ^ p j)
    have hf : (fun i j => f j (x i)) = V.map Complex.ofReal := by
      ext i j
      simp [f, V, positiveCoordinates, Matrix.vandermonde_apply]
    have hg : (fun i j => g j (x i)) =
        Matrix.of (fun i j => (laguerreWeight b (x i).val : ℂ) * (A.map Complex.ofReal) i j) := by
      ext i j
      simp [g, A, mul_comm]
    rw [hf, hg, Matrix.det_mul_column]
    change (Complex.ofRealHom.mapMatrix V).det *
      ((∏ i, (laguerreWeight b (x i).val : ℂ)) * (Complex.ofRealHom.mapMatrix A).det) = _
    rw [← Complex.ofRealHom.map_det V, ← Complex.ofRealHom.map_det A]
    change (V.det : ℂ) * ((∏ i, (laguerreWeight b (x i).val : ℂ)) * (A.det : ℂ)) = _
    simp only [weightedAlternant, rowAlternant, positiveCoordinates, Complex.ofReal_mul,
      Complex.ofReal_prod, V, A]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  simpa only [hIntegrand, hdet] using hA

private theorem integral_laguerre_eq_full_density {n : ℕ} {a : ℝ} (ha : -1 < a)
    (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (σ : Equiv.Perm (Fin n)) x, F (x ∘ σ) = F x)
    (hI : Integrable (fun x : Fin n → InverseWishart.Positive =>
      F (positiveCoordinates x) * ((Matrix.vandermonde (positiveCoordinates x)).det ^ 2 *
        ∏ i, laguerreWeight a (x i).val)) (Measure.pi (fun _ : Fin n => positiveLebesgue))) :
    (∫ x, F x ∂laguerreEigenvalueLaw a n) =
      (∫ x : Fin n → InverseWishart.Positive,
        F (positiveCoordinates x) * ((Matrix.vandermonde (positiveCoordinates x)).det ^ 2 *
          ∏ i, laguerreWeight a (x i).val) ∂Measure.pi (fun _ : Fin n => positiveLebesgue)) /
      ((n.factorial : ℝ) * laguerreNormProduct a n) := by
  let K := InverseWishart.Draft.laguerreKernel a n
  have hd (x : Fin n → InverseWishart.Positive) :
      (Matrix.vandermonde (positiveCoordinates x)).det ^ 2 * ∏ i, laguerreWeight a (x i).val =
        laguerreNormProduct a n * kernelDet K x := by
    rw [matrix_det_vandermonde_sq]
    exact laguerre_density_eq_norm_mul_kernelDet a ha x
  have hN : laguerreNormProduct a n ≠ 0 := (laguerreNormProduct_pos ha n).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hi : Integrable (fun x : Fin n → InverseWishart.Positive =>
      F (positiveCoordinates x) * kernelDet K x) (Measure.pi (fun _ : Fin n => positiveLebesgue)) := by
    refine (hI.div_const (laguerreNormProduct a n)).congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hd]
    field_simp
  have hChamber : (∫ x, F x ∂laguerreEigenvalueLaw a n) =
      ∫ x in {x : Fin n → InverseWishart.Positive | Antitone x},
        F (positiveCoordinates x) * kernelDet K x ∂Measure.pi (fun _ : Fin n => positiveLebesgue) := by
    rw [laguerreEigenvalueLaw_eq_projectionChamber a ha n,
      (measurableEmbedding_positiveCoordinates n).integral_map]
    unfold laguerreProjectionChamberLaw
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_laguerreKernelDet a ha n n).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (ENNReal.ofReal (kernelDet K x)).toReal * F (positiveCoordinates x) = _
      rw [ENNReal.toReal_ofReal (laguerreKernelDet_nonneg a ha n x), mul_comm]
  have h := integral_eq_factorial_mul_integral_antitone _ hi
    (fun σ x => by
      change F (positiveCoordinates x ∘ σ) * kernelDet K (x ∘ σ) = _
      rw [kernelDet_permute, hF])
    (fun x hx => by rw [kernelDet_eq_zero_of_not_injective K x hx, mul_zero])
  simp_rw [hd, mul_left_comm _ (laguerreNormProduct a n), integral_const_mul]
  rw [h, ← hChamber]
  field_simp

private theorem integral_laguerre_alt_sum {n m : ℕ} {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) (p : Fin m → Fin n → ℕ) (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (σ : Equiv.Perm (Fin n)) x, F (x ∘ σ) = F x)
    (he : ∀ x : Fin n → InverseWishart.Positive,
      F (positiveCoordinates x) * ((Matrix.vandermonde (positiveCoordinates x)).det ^ 2 *
        ∏ i, laguerreWeight a (x i).val) = ∑ k, weightedAlternant b (p k) x) :
    (∫ x, F x ∂laguerreEigenvalueLaw a n) =
      (∑ k, gammaAlternant b (p k)) / laguerreNormProduct a n := by
  have hI (k : Fin m) := integrable_weightedAlternant hb (p k)
  have hI' := integrable_finsetSum Finset.univ (fun k _ => hI k)
  rw [integral_laguerre_eq_full_density ha F hF
      (hI'.congr (Eventually.of_forall fun x => (he x).symm))]
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => hI k)]
  simp_rw [integral_weightedAlternant hb]
  rw [← Finset.mul_sum]
  field_simp

private theorem gamma_add_nat (x : ℝ) (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + (k : ℝ)) = Real.Gamma x * (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]
    ring

private theorem gammaAlternant_eq {n : ℕ} {b : ℝ} (hb : -1 < b) (p : Fin n → ℕ) :
    gammaAlternant b p = (∏ j, Real.Gamma (b + 1 + (p j : ℝ))) *
      (Matrix.vandermonde (fun j => (p j : ℝ))).det := by
  let v (j : Fin n) := b + 1 + (p j : ℝ)
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j => (ascPochhammer ℝ i.val).eval (v j))
  have he : gammaAlternant b p = (Matrix.of (fun i j => Real.Gamma (v j) * M i j)).det := by
    unfold gammaAlternant
    congr 1
    ext i j
    simp only [Matrix.of_apply, M, v, Nat.cast_add]
    rw [show b + ((i.val : ℝ) + (p j : ℝ)) + 1 =
      b + 1 + (p j : ℝ) + (i.val : ℝ) by ring,
      gamma_add_nat _ (by linarith [Nat.cast_nonneg (α := ℝ) (p j)])]
  have hM : M.det = (Matrix.vandermonde v).det := by
    rw [← Matrix.det_transpose M]
    symm
    exact Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
      (fun i => ascPochhammer ℝ i.val) (fun i => ascPochhammer_natDegree ℝ i.val)
      (fun i => monic_ascPochhammer ℝ i.val)
  rw [he, Matrix.det_mul_row, hM]
  congr 1
  simpa only [v, add_comm (b + 1)] using
    Matrix.det_vandermonde_add (fun j => (p j : ℝ)) (b + 1)

private theorem gammaAlternant_div_normProduct {n : ℕ} {a : ℝ} (ha : 1 < a)
    (p : Fin n → ℕ) :
    gammaAlternant (a - 2) p / laguerreNormProduct a n =
      ((∏ j, (ascPochhammer ℝ (p j)).eval (a - 1)) *
        (Matrix.vandermonde (fun j => (p j : ℝ))).det) /
        ∏ i : Fin n, (i.val.factorial : ℝ) * (ascPochhammer ℝ (i.val + 2)).eval (a - 1) := by
  have ha' : 0 < a - 1 := by linarith
  rw [gammaAlternant_eq (by linarith)]
  have h1 (j : Fin n) : Real.Gamma (a - 2 + 1 + (p j : ℝ)) =
      Real.Gamma (a - 1) * (ascPochhammer ℝ (p j)).eval (a - 1) := by
    rw [show a - 2 + 1 = a - 1 by ring, gamma_add_nat _ ha']
  have h2 (i : Fin n) : InverseWishart.Draft.laguerreNormSq a i =
      Real.Gamma (a - 1) * ((i.val.factorial : ℝ) * (ascPochhammer ℝ (i.val + 2)).eval (a - 1)) := by
    unfold InverseWishart.Draft.laguerreNormSq
    rw [show (i.val : ℝ) + a + 1 = a - 1 + (↑(i.val + 2) : ℝ) by push_cast; ring,
      gamma_add_nat _ ha']
    ring
  simp only [h1, laguerreNormProduct, h2, Finset.prod_mul_distrib]
  rw [mul_assoc, mul_div_mul_left]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => (Real.Gamma_pos_of_pos ha').ne'

private def inverseElementaryPair {n : ℕ} (r s : ℕ) (x : Fin n → ℝ) : ℝ :=
  finiteElementary r (fun j => (x j)⁻¹) * finiteElementary s (fun j => (x j)⁻¹)

private theorem integral_inverseElementaryPair {n m : ℕ} {a : ℝ} (ha : 1 < a)
    (r s : ℕ) (p : Fin m → Fin n → ℕ)
    (he : ∀ x : Fin n → ℝ, (∀ j, 0 < x j) →
      inverseElementaryPair r s x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
        ∑ k, rowAlternant (p k) x) :
    (∫ x, inverseElementaryPair r s x ∂laguerreEigenvalueLaw a n) =
      ∑ k, gammaAlternant (a - 2) (p k) / laguerreNormProduct a n := by
  rw [← Finset.sum_div]
  refine integral_laguerre_alt_sum (by linarith) (by linarith) p _ ?_ ?_
  · intro σ x
    unfold inverseElementaryPair
    rw [show (fun j => ((x ∘ σ) j)⁻¹) = (fun j => (x j)⁻¹) ∘ σ by rfl,
      finiteElementary_comp_equiv, finiteElementary_comp_equiv]
  · intro x
    have hx (j : Fin n) : 0 < positiveCoordinates x j := (x j).property
    have hw (j : Fin n) : laguerreWeight a (x j).val =
        (x j).val ^ 2 * laguerreWeight (a - 2) (x j).val := by
      have h := Real.rpow_add (x j).property 2 (a - 2)
      rw [show (2 : ℝ) + (a - 2) = a by ring, Real.rpow_two] at h
      unfold laguerreWeight
      exact (congrArg (fun u : ℝ => u * Real.exp (-(x j).val)) h).trans (mul_assoc ..)
    simp only [weightedAlternant, ← Finset.sum_mul, ← Finset.mul_sum, ← he _ hx]
    simp_rw [hw, Finset.prod_mul_distrib, Finset.prod_pow, positiveCoordinates]
    ring

private theorem inverseElementary_mul_prod {n r : ℕ} (hr : r ≤ n) {x : Fin n → ℝ}
    (hx : ∀ j, 0 < x j) :
    finiteElementary r (fun j => (x j)⁻¹) * (∏ j, x j) = finiteElementary (n - r) x := by
  classical
  unfold finiteElementary
  rw [Finset.sum_mul]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp [Finset.mem_powersetCard, Finset.card_compl, (Finset.mem_powersetCard.mp hS).2]
  · intro S hS
    simp [Finset.mem_powersetCard, Finset.card_compl, (Finset.mem_powersetCard.mp hS).2]
    omega
  · intro S _
    simp
  · intro S _
    simp
  · intro S _
    rw [← Finset.prod_mul_prod_compl S x, ← mul_assoc, ← Finset.prod_mul_distrib]
    simp [inv_mul_cancel₀ (hx _).ne']

private theorem inverseElementaryPair_mul_prod_sq {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    inverseElementaryPair r s x * (∏ j, x j) ^ 2 =
      finiteElementary (n - r) x * finiteElementary (n - s) x := by
  rw [← inverseElementary_mul_prod hr hx, ← inverseElementary_mul_prod hs hx]
  unfold inverseElementaryPair
  ring

private theorem finiteElementary_zero {n : ℕ} (x : Fin n → ℝ) : finiteElementary 0 x = 1 := by
  simp [finiteElementary]

private theorem finiteElementary_one {n : ℕ} (x : Fin n → ℝ) :
    finiteElementary 1 x = ∑ j, x j := by
  simp [finiteElementary, Finset.powersetCard_one]

private theorem finiteElementary_full {n : ℕ} (x : Fin n → ℝ) :
    finiteElementary n x = ∏ j, x j := by
  have h : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  simp [finiteElementary, h]

private theorem finiteElementary_two_three (x : Fin 3 → ℝ) :
    finiteElementary 2 x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  have h : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  rw [finiteElementary, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]
  ring

private theorem finiteElementary_two_four (x : Fin 4 → ℝ) : finiteElementary 2 x =
    x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := by
  have h : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  rw [finiteElementary, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]
  ring

private theorem sum_fin_four (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change f 0 + (f 1 + f 2 + f 3) = _
  ring

private theorem prod_fin_four (f : Fin 4 → ℝ) : ∏ i, f i = f 0 * f 1 * f 2 * f 3 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_three]
  change f 0 * (f 1 * f 2 * f 3) = _
  ring

private theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
    A 0 0 * (!![A 1 1, A 1 2, A 1 3; A 2 1, A 2 2, A 2 3; A 3 1, A 3 2, A 3 3]).det -
    A 0 1 * (!![A 1 0, A 1 2, A 1 3; A 2 0, A 2 2, A 2 3; A 3 0, A 3 2, A 3 3]).det +
    A 0 2 * (!![A 1 0, A 1 1, A 1 3; A 2 0, A 2 1, A 2 3; A 3 0, A 3 1, A 3 3]).det -
    A 0 3 * (!![A 1 0, A 1 1, A 1 2; A 2 0, A 2 1, A 2 2; A 3 0, A 3 1, A 3 2]).det := by
  have h0 : A.submatrix Fin.succ (0 : Fin 4).succAbove =
      !![A 1 1, A 1 2, A 1 3; A 2 1, A 2 2, A 2 3; A 3 1, A 3 2, A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : A.submatrix Fin.succ (1 : Fin 4).succAbove =
      !![A 1 0, A 1 2, A 1 3; A 2 0, A 2 2, A 2 3; A 3 0, A 3 2, A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : A.submatrix Fin.succ (2 : Fin 4).succAbove =
      !![A 1 0, A 1 1, A 1 3; A 2 0, A 2 1, A 2 3; A 3 0, A 3 1, A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h3 : A.submatrix Fin.succ (3 : Fin 4).succAbove =
      !![A 1 0, A 1 1, A 1 2; A 2 0, A 2 1, A 2 2; A 3 0, A 3 1, A 3 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, sum_fin_four, h0, h1, h2, h3]
  norm_num
  ring

private theorem inverseElementaryPair_10_rank1 (x : Fin 1 → ℝ) (hx : ∀ j, 0 < x j) :
    inverseElementaryPair 1 0 x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
      ∑ k : Fin 1, rowAlternant (![![1]] k) x := by
  rw [inverseElementaryPair_mul_prod_sq (by decide) (by decide) hx]
  norm_num [finiteElementary_zero, finiteElementary_one, rowAlternant,
    Matrix.det_fin_one, Matrix.vandermonde_apply]

private theorem inverseElementaryPair_20_rank2 (x : Fin 2 → ℝ) (hx : ∀ j, 0 < x j) :
    inverseElementaryPair 2 0 x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
      ∑ k : Fin 1, rowAlternant (![![1, 2]] k) x := by
  rw [inverseElementaryPair_mul_prod_sq (by decide) (by decide) hx]
  norm_num [finiteElementary_zero, finiteElementary_full, Fin.prod_univ_two, rowAlternant,
    Matrix.det_fin_two, Matrix.vandermonde_apply]
  ring

private theorem inverseElementaryPair_11_rank1 (x : Fin 1 → ℝ) (hx : ∀ j, 0 < x j) :
    inverseElementaryPair 1 1 x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
      ∑ k : Fin 1, rowAlternant (![![0]] k) x := by
  rw [inverseElementaryPair_mul_prod_sq (by decide) (by decide) hx]
  norm_num [finiteElementary_zero, rowAlternant, Matrix.det_fin_one, Matrix.vandermonde_apply]

private theorem inverseElementaryPair_11_rank2 (x : Fin 2 → ℝ) (hx : ∀ j, 0 < x j) :
    inverseElementaryPair 1 1 x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
      ∑ k : Fin 2, rowAlternant (![![0, 3], ![1, 2]] k) x := by
  rw [inverseElementaryPair_mul_prod_sq (by decide) (by decide) hx]
  norm_num [finiteElementary_one, Fin.sum_univ_two, rowAlternant, Matrix.det_fin_two,
    Matrix.vandermonde_apply]
  ring

private theorem inverseElementaryPair_12_rank2 (x : Fin 2 → ℝ) (hx : ∀ j, 0 < x j) :
    inverseElementaryPair 1 2 x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
      ∑ k : Fin 1, rowAlternant (![![0, 2]] k) x := by
  rw [inverseElementaryPair_mul_prod_sq (by decide) (by decide) hx]
  norm_num [finiteElementary_zero, finiteElementary_one, Fin.sum_univ_two, rowAlternant,
    Matrix.det_fin_two, Matrix.vandermonde_apply]
  ring

private theorem inverseElementaryPair_12_rank3 (x : Fin 3 → ℝ) (hx : ∀ j, 0 < x j) :
    inverseElementaryPair 1 2 x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
      ∑ k : Fin 2, rowAlternant (![![0, 2, 4], ![1, 2, 3]] k) x := by
  rw [inverseElementaryPair_mul_prod_sq (by decide) (by decide) hx]
  norm_num [finiteElementary_one, finiteElementary_two_three, Fin.sum_univ_two, Fin.sum_univ_three,
    rowAlternant, Matrix.det_fin_three, Matrix.vandermonde_apply]
  ring

private theorem inverseElementaryPair_22_rank2 (x : Fin 2 → ℝ) (hx : ∀ j, 0 < x j) :
    inverseElementaryPair 2 2 x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
      ∑ k : Fin 1, rowAlternant (![![0, 1]] k) x := by
  rw [inverseElementaryPair_mul_prod_sq (by decide) (by decide) hx]
  norm_num [finiteElementary_zero, rowAlternant, Matrix.det_fin_two, Matrix.vandermonde_apply]

private theorem inverseElementaryPair_22_rank3 (x : Fin 3 → ℝ) (hx : ∀ j, 0 < x j) :
    inverseElementaryPair 2 2 x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
      ∑ k : Fin 2, rowAlternant (![![0, 1, 4], ![0, 2, 3]] k) x := by
  rw [inverseElementaryPair_mul_prod_sq (by decide) (by decide) hx]
  norm_num [finiteElementary_one, Fin.sum_univ_two, Fin.sum_univ_three,
    rowAlternant, Matrix.det_fin_three, Matrix.vandermonde_apply]
  ring

private theorem inverseElementaryPair_22_rank4 (x : Fin 4 → ℝ) (hx : ∀ j, 0 < x j) :
    inverseElementaryPair 2 2 x * (∏ j, x j) ^ 2 * (Matrix.vandermonde x).det =
      ∑ k : Fin 3, rowAlternant (![![0, 1, 4, 5], ![0, 2, 3, 5], ![1, 2, 3, 4]] k) x := by
  rw [inverseElementaryPair_mul_prod_sq (by decide) (by decide) hx]
  norm_num [finiteElementary_two_four, Fin.sum_univ_three, rowAlternant, det_fin_four,
    Matrix.det_fin_three, Matrix.vandermonde_apply]
  ring

local macro "evaluate_gamma_alternants" ha:term : tactic => `(tactic|
  (norm_num [gammaAlternant_div_normProduct $ha, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.sum_univ_three, Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_three,
      prod_fin_four, det_fin_four, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.det_fin_one,
      Matrix.vandermonde_apply, ascPochhammer_succ_eval 4, ascPochhammer_succ_eval 3,
      ascPochhammer_succ_eval 2, ascPochhammer_succ_eval 1, ascPochhammer_succ_eval 0,
      ascPochhammer_zero] <;>
    field_simp (disch := first | positivity | linarith) <;> ring))

/-- The rank-one inverse first elementary moment. -/
theorem integral_laguerre_rankOne_e1 {a : ℝ} (ha : 1 < a) :
    (∫ x : Fin 1 → ℝ, finiteElementary 1 (fun j => (x j)⁻¹) ∂laguerreEigenvalueLaw a 1) =
      1 / a := by
  have he := integral_inverseElementaryPair ha 1 0 _ inverseElementaryPair_10_rank1
  simp only [inverseElementaryPair, finiteElementary_zero, mul_one] at he
  rw [he]
  evaluate_gamma_alternants ha

/-- The rank-two inverse second elementary moment. -/
theorem integral_laguerre_rankTwo_e2 {a : ℝ} (ha : 1 < a) :
    (∫ x : Fin 2 → ℝ, finiteElementary 2 (fun j => (x j)⁻¹) ∂laguerreEigenvalueLaw a 2) =
      1 / (a * (a + 1)) := by
  have he := integral_inverseElementaryPair ha 2 0 _ inverseElementaryPair_20_rank2
  simp only [inverseElementaryPair, finiteElementary_zero, mul_one] at he
  rw [he]
  evaluate_gamma_alternants ha

theorem integral_laguerre_rankOne_e1_sq {a : ℝ} (ha : 1 < a) :
    (∫ x : Fin 1 → ℝ, finiteElementary 1 (fun j => (x j)⁻¹) ^ 2 ∂laguerreEigenvalueLaw a 1) =
      1 / (a * (a - 1)) := by
  simp only [pow_two]
  change (∫ x, inverseElementaryPair 1 1 x ∂laguerreEigenvalueLaw a 1) = _
  rw [integral_inverseElementaryPair ha 1 1 _ inverseElementaryPair_11_rank1]
  evaluate_gamma_alternants ha

theorem integral_laguerre_rankTwo_e1_sq {a : ℝ} (ha : 1 < a) :
    (∫ x : Fin 2 → ℝ, finiteElementary 1 (fun j => (x j)⁻¹) ^ 2 ∂laguerreEigenvalueLaw a 2) =
      2 * (2 * a + 1) / (a * (a - 1) * (a + 1)) := by
  simp only [pow_two]
  change (∫ x, inverseElementaryPair 1 1 x ∂laguerreEigenvalueLaw a 2) = _
  rw [integral_inverseElementaryPair ha 1 1 _ inverseElementaryPair_11_rank2]
  evaluate_gamma_alternants ha

theorem integral_laguerre_rankTwo_e1_mul_e2 {a : ℝ} (ha : 1 < a) :
    (∫ x : Fin 2 → ℝ, finiteElementary 1 (fun j => (x j)⁻¹) *
      finiteElementary 2 (fun j => (x j)⁻¹) ∂laguerreEigenvalueLaw a 2) =
      2 / (a * (a - 1) * (a + 1)) := by
  change (∫ x, inverseElementaryPair 1 2 x ∂laguerreEigenvalueLaw a 2) = _
  rw [integral_inverseElementaryPair ha 1 2 _ inverseElementaryPair_12_rank2]
  evaluate_gamma_alternants ha

theorem integral_laguerre_rankThree_e1_mul_e2 {a : ℝ} (ha : 1 < a) :
    (∫ x : Fin 3 → ℝ, finiteElementary 1 (fun j => (x j)⁻¹) *
      finiteElementary 2 (fun j => (x j)⁻¹) ∂laguerreEigenvalueLaw a 3) =
      3 * (3 * a + 5) / (a * (a - 1) * (a + 1) * (a + 2)) := by
  change (∫ x, inverseElementaryPair 1 2 x ∂laguerreEigenvalueLaw a 3) = _
  rw [integral_inverseElementaryPair ha 1 2 _ inverseElementaryPair_12_rank3]
  evaluate_gamma_alternants ha

theorem integral_laguerre_rankTwo_e2_sq {a : ℝ} (ha : 1 < a) :
    (∫ x : Fin 2 → ℝ, finiteElementary 2 (fun j => (x j)⁻¹) ^ 2 ∂laguerreEigenvalueLaw a 2) =
      1 / (a ^ 2 * (a - 1) * (a + 1)) := by
  simp only [pow_two]
  change (∫ x, inverseElementaryPair 2 2 x ∂laguerreEigenvalueLaw a 2) = _
  rw [integral_inverseElementaryPair ha 2 2 _ inverseElementaryPair_22_rank2]
  evaluate_gamma_alternants ha

theorem integral_laguerre_rankThree_e2_sq {a : ℝ} (ha : 1 < a) :
    (∫ x : Fin 3 → ℝ, finiteElementary 2 (fun j => (x j)⁻¹) ^ 2 ∂laguerreEigenvalueLaw a 3) =
      3 * (3 * a + 4) / (a ^ 2 * (a - 1) * (a + 1) * (a + 2)) := by
  simp only [pow_two]
  change (∫ x, inverseElementaryPair 2 2 x ∂laguerreEigenvalueLaw a 3) = _
  rw [integral_inverseElementaryPair ha 2 2 _ inverseElementaryPair_22_rank3]
  evaluate_gamma_alternants ha

theorem integral_laguerre_rankFour_e2_sq {a : ℝ} (ha : 1 < a) :
    (∫ x : Fin 4 → ℝ, finiteElementary 2 (fun j => (x j)⁻¹) ^ 2 ∂laguerreEigenvalueLaw a 4) =
      12 * (3 * a ^ 2 + 12 * a + 10) / (a ^ 2 * (a - 1) * (a + 1) * (a + 2) * (a + 3)) := by
  simp only [pow_two]
  change (∫ x, inverseElementaryPair 2 2 x ∂laguerreEigenvalueLaw a 4) = _
  rw [integral_inverseElementaryPair ha 2 2 _ inverseElementaryPair_22_rank4]
  evaluate_gamma_alternants ha

end
end SymplecticOrthogonal
