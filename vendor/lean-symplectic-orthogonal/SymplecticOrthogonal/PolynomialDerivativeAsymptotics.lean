import SymplecticOrthogonal.BarnesPortfolio
import SymplecticOrthogonal.HaarAngularMoments
import SymplecticOrthogonal.PolynomialDerivativeMoments
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.MeanInequalities

/-! Polynomial derivatives at one in the Jacobi eigenangle coordinates. -/

open Filter Finset MeasureTheory
open scoped Topology

noncomputable section

namespace SymplecticOrthogonal

private def jacobiPolynomialPair (x z : ℝ) : ℝ :=
  z + (z - 1) ^ 2 / (4 * x)

private def jacobiPolynomialProduct {N : ℕ} (x : Fin N → ℝ) (z : ℝ) : ℝ :=
  ∏ i, jacobiPolynomialPair (x i) z

private theorem jacobiPolynomialProduct_expansion {N : ℕ} (x : Fin N → ℝ) (z : ℝ) :
    jacobiPolynomialProduct x z =
      ∑ j ∈ range (N + 1), ((z - 1) ^ (2 * j) * z ^ (N - j)) *
        (finiteElementary j (fun i => (x i)⁻¹) / 4 ^ j) := by
  classical
  let u := (z - 1) ^ 2 / 4
  let f (i : Fin N) := u * (x i)⁻¹
  let g (_ : Fin N) := z
  calc
    _ = ∏ i : Fin N, (f i + g i) := by
      apply prod_congr rfl
      intro i _
      simp only [f, g, u, jacobiPolynomialPair, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = ∑ S ∈ (univ : Finset (Fin N)).powerset, (∏ i ∈ S, f i) * ∏ i ∈ univ \ S, g i :=
      Finset.prod_add f g univ
    _ = _ := by
      rw [Finset.sum_powerset]
      simp only [card_univ, Fintype.card_fin]
      apply sum_congr rfl
      intro j _
      unfold finiteElementary
      rw [sum_div, mul_sum]
      apply sum_congr rfl
      intro S hS
      have hcard := (mem_powersetCard.mp hS).2
      simp only [f, g, u, prod_mul_distrib, prod_const,
        card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hcard, div_pow, ← pow_mul]
      ring

private theorem iteratedDeriv_shifted_pow_one (i j : ℕ) :
    iteratedDeriv i (fun z : ℝ => (z - 1) ^ j) 1 =
      if i = j then (j.factorial : ℝ) else 0 := by
  rw [iteratedDeriv_comp_sub_const i (fun z : ℝ => z ^ j) (1 : ℝ)]
  simp only [sub_self]
  simpa only [Nat.cast_ite, Nat.cast_zero] using
    (iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := i) (m := j))

private theorem iteratedDeriv_polynomialProductTerm (N k j : ℕ) :
    iteratedDeriv k (fun z : ℝ => (z - 1) ^ (2 * j) * z ^ (N - j)) 1 =
      if 2 * j ≤ k then (k.factorial : ℝ) * ((N - j).choose (k - 2 * j) : ℝ) else 0 := by
  have h₁ : ContDiff ℝ k (fun z : ℝ => (z - 1) ^ (2 * j)) := by fun_prop
  have h₂ : ContDiff ℝ k (fun z : ℝ => z ^ (N - j)) := by fun_prop
  rw [iteratedDeriv_fun_mul h₁.contDiffAt h₂.contDiffAt]
  simp_rw [iteratedDeriv_shifted_pow_one, iteratedDeriv_pow, one_pow, mul_one]
  by_cases h : 2 * j ≤ k
  · rw [ite_eq_left h]
    rw [sum_eq_single (2 * j)]
    · simp only [ite_true]
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      have hK := Nat.choose_mul_factorial_mul_factorial h
      have hR : (k.choose (2 * j) : ℝ) * ((2 * j).factorial : ℝ) *
          ((k - 2 * j).factorial : ℝ) = k.factorial := by exact_mod_cast hK
      rw [← hR]
      ring
    · intro i _ hi
      simp [hi]
    · exact fun hi => (hi (mem_range.mpr (Nat.lt_succ_of_le h))).elim
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i hi
    have hi' : i ≠ 2 * j := fun he => h (he ▸ Nat.le_of_lt_succ (mem_range.mp hi))
    simp [hi']

/-- The normalized coefficient of the order-(j) elementary statistic in
the polynomial derivative of order (k). -/
def scaledPolynomialDerivativeCoeff (N k j : ℕ) : ℝ :=
  ((k.factorial : ℝ) * ((N - j).choose (k - 2 * j) : ℝ)) /
    (4 ^ j * (N : ℝ) ^ (k - 2 * j))

private theorem iteratedDeriv_jacobiPolynomialProduct (N k : ℕ)
    (hN : k / 2 ≤ N) (x : Fin N → ℝ) :
    iteratedDeriv k (jacobiPolynomialProduct x) 1 =
      ∑ j ∈ range (k / 2 + 1), (k.factorial : ℝ) * ((N - j).choose (k - 2 * j) : ℝ) *
        (finiteElementary j (fun i => (x i)⁻¹) / 4 ^ j) := by
  rw [funext (jacobiPolynomialProduct_expansion x)]
  have hd (j : ℕ) : ContDiff ℝ k (fun z : ℝ => (z - 1) ^ (2 * j) * z ^ (N - j)) := by
    fun_prop
  rw [iteratedDeriv_fun_sum (fun j _ => ((hd j).mul contDiff_const).contDiffAt)]
  simp_rw [iteratedDeriv_mul_const_field, iteratedDeriv_polynomialProductTerm]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hN)) (fun j hj hj' => by
    have hn : ¬ 2 * j ≤ k := by
      simp only [mem_range] at hj'
      omega
    simp [hn])]
  apply sum_congr rfl
  intro j hj
  have h : 2 * j ≤ k := by
    have hj' := mem_range.mp hj
    omega
  rw [ite_eq_left h]

/-- The rank-normalized polynomial derivative on the Jacobi side. -/
def scaledJacobiPolynomialDerivative {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin (k / 2 + 1), scaledPolynomialDerivativeCoeff N k j.val *
    scaledJacobiElementary j.val x

theorem scaledJacobiPolynomialDerivative_eq_iteratedDeriv (N k : ℕ)
    (hN : 0 < N) (hk : k / 2 ≤ N) (x : Fin N → ℝ) :
    scaledJacobiPolynomialDerivative k x = iteratedDeriv k (jacobiPolynomialProduct x) 1 / (N : ℝ) ^ k := by
  rw [iteratedDeriv_jacobiPolynomialProduct N k hk, sum_div]
  unfold scaledJacobiPolynomialDerivative
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    scaledPolynomialDerivativeCoeff N k j * scaledJacobiElementary j x)]
  apply sum_congr rfl
  intro j hj
  have h : 2 * j ≤ k := by
    have hj' := mem_range.mp hj
    omega
  rw [scaledPolynomialDerivativeCoeff, scaledJacobiElementary_eq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show (N : ℝ) ^ k = (N : ℝ) ^ (k - 2 * j) * (N : ℝ) ^ (2 * j) by
    rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

private theorem tendsto_shifted_descFactorial (j d : ℕ) :
    Tendsto (fun N : ℕ => ((N - j).descFactorial d : ℝ) / (N : ℝ) ^ d) atTop (𝓝 1) := by
  have hn : ∀ᶠ (N : ℕ) in atTop, (N : ℝ) ^ d ≠ 0 :=
    (eventually_gt_atTop (0 : ℕ)).mono fun N hN => pow_ne_zero _ (by exact_mod_cast hN.ne')
  have h₁ := ((Asymptotics.isEquivalent_iff_tendsto_one hn).mp (isEquivalent_descFactorial d)).comp
    (tendsto_sub_atTop_nat j)
  have h₂ : Tendsto (fun N : ℕ => ((N - j : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat j]
    simpa only [Nat.add_sub_cancel, Nat.cast_add] using (tendsto_natCast_div_add_atTop (j : ℝ))
  have h₃ := h₁.mul (h₂.pow d)
  simp only [one_pow, mul_one, Function.comp_apply, Pi.div_apply] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_gt_atTop j] with N hN
  have hNj : ((N - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt hN
  have hNp : 0 < N := (Nat.zero_le j).trans_lt hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hNp.ne'
  rw [div_pow]
  field_simp

theorem tendsto_scaledPolynomialDerivativeCoeff (k j : ℕ) :
    Tendsto (fun N => scaledPolynomialDerivativeCoeff N k j) atTop
      (𝓝 ((k.factorial : ℝ) / (4 ^ j * ((k - 2 * j).factorial : ℝ)))) := by
  let d := k - 2 * j
  have h := (tendsto_shifted_descFactorial j d).const_mul
    ((k.factorial : ℝ) / (4 ^ j * (d.factorial : ℝ)))
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  change _ = ((k.factorial : ℝ) * ((N - j).choose d : ℝ)) /
    (4 ^ j * (N : ℝ) ^ d)
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hd : (d.factorial : ℝ) ≠ 0 := by positivity
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hd, hN']

private theorem polynomialEigenvaluePair (φ z : ℝ) :
    (1 - (z : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        (1 - (z : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) =
      (((z - 1) ^ 2 + 4 * eigenangleToJacobi φ * z : ℝ) : ℂ) := by
  have hsum : Complex.exp (Complex.I * (φ : ℂ)) +
      Complex.exp (-Complex.I * (φ : ℂ)) = 2 * (Real.cos φ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      show -Complex.I * (φ : ℂ) = -((φ : ℂ) * Complex.I) by ring]
    ring_nf
  have hprod : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    _ = 1 - (z : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) +
          Complex.exp (-Complex.I * (φ : ℂ))) +
          (z : ℂ) ^ 2 * (Complex.exp (Complex.I * (φ : ℂ)) *
            Complex.exp (-Complex.I * (φ : ℂ))) := by ring
    _ = _ := by
      rw [hsum, hprod, eigenangleToJacobi]
      push_cast
      ring

private theorem polynomialCharacteristic_diagonal {N : ℕ} (φ : Fin N → ℝ)
    (hx : ∀ i, 0 < eigenangleCoordinates φ i) :
    polynomialCharacteristic (diagonalEigenangleMatrix φ) = fun z =>
      (∏ i, 4 * eigenangleCoordinates φ i) * jacobiPolynomialProduct (eigenangleCoordinates φ) z := by
  funext z
  unfold polynomialCharacteristic
  rw [diagonalEigenangleMatrix, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
    Matrix.diagonal_sub, Matrix.det_diagonal, Fintype.prod_sum_type, ← prod_mul_distrib]
  simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
  simp_rw [polynomialEigenvaluePair]
  simp only [← Complex.ofReal_prod, Complex.ofReal_re, jacobiPolynomialProduct, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hi : eigenangleToJacobi (φ i) ≠ 0 := (hx i).ne'
  change _ = 4 * eigenangleToJacobi (φ i) * jacobiPolynomialPair (eigenangleToJacobi (φ i)) z
  unfold jacobiPolynomialPair
  field_simp [hi]
  ring

private def polynomialMomentFromCoefficients {d : ℕ} (s k : ℕ) (c : Fin (d + 1) → ℝ) : ℝ :=
  (∑ i, c i * iteratedDeriv k (fun z : ℝ => z ^ i.val) 1) ^ s

private theorem continuous_polynomialMomentFromCoefficients (d s k : ℕ) :
    Continuous (polynomialMomentFromCoefficients (d := d) s k) := by
  unfold polynomialMomentFromCoefficients
  exact (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).pow s

private theorem polynomialMoment_eq_coefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (d : ℕ) (hd : Fintype.card ι ≤ d)
    (hA : ∀ j, (((A.charpolyRev.coeff j).re : ℝ) : ℂ) = A.charpolyRev.coeff j)
    (s k : ℕ) :
    iteratedDeriv k (polynomialCharacteristic A) 1 ^ s =
      polynomialMomentFromCoefficients s k (matrixRealCoefficients d A) := by
  have h (z : ℝ) := congrArg Complex.re (matrix_eval_eq_realCoefficients A d hd hA z)
  have hfun : polynomialCharacteristic A = coefficientEvaluation (matrixRealCoefficients d A) :=
    funext fun z => by simpa only [polynomialCharacteristic, Complex.ofReal_re] using h z
  rw [hfun]
  unfold coefficientEvaluation polynomialMomentFromCoefficients
  have hd' (i : Fin (d + 1)) : ContDiff ℝ k (fun z : ℝ => z ^ i.val) := by fun_prop
  rw [iteratedDeriv_fun_sum (fun i _ => (contDiff_const.mul (hd' i)).contDiffAt)]
  simp_rw [iteratedDeriv_const_mul_field]

private theorem integral_polynomialMoment_eq_of_coefficientLaw
    {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [Fintype ι] [DecidableEq ι] {N : ℕ}
    (M : X → Matrix ι ι ℂ) (hM : Continuous M) (hd : Fintype.card ι ≤ 2 * N)
    (hreal : ∀ A j, ((((M A).charpolyRev.coeff j).re : ℝ) : ℂ) = (M A).charpolyRev.coeff j)
    {μ : Measure X} {ν : Measure (Fin N → ℝ)}
    (hlaw : μ.map (matrixRealCoefficients (2 * N) ∘ M) =
      ν.map (matrixRealCoefficients (2 * N) ∘ @diagonalEigenangleMatrix N))
    (s k : ℕ) :
    (∫ A, iteratedDeriv k (polynomialCharacteristic (M A)) 1 ^ s ∂μ) =
      ∫ φ, iteratedDeriv k (polynomialCharacteristic (diagonalEigenangleMatrix φ)) 1 ^ s ∂ν := by
  let f : X → Fin (2 * N + 1) → ℝ := matrixRealCoefficients (2 * N) ∘ M
  let g : (Fin N → ℝ) → Fin (2 * N + 1) → ℝ :=
    matrixRealCoefficients (2 * N) ∘ @diagonalEigenangleMatrix N
  have hf : Continuous f := (continuous_matrixRealCoefficients _).comp hM
  have hg : Continuous g :=
    (continuous_matrixRealCoefficients _).comp (continuous_diagonalEigenangleMatrix N)
  have hcard : Fintype.card (SpIndex N) ≤ 2 * N := (card_spIndex N).le
  have hΦ : Measurable (polynomialMomentFromCoefficients (d := 2 * N) s k) :=
    (continuous_polynomialMomentFromCoefficients (2 * N) s k).measurable
  simp_rw [fun A => polynomialMoment_eq_coefficients (M A) (2 * N) hd (hreal A) s k,
    fun φ => polynomialMoment_eq_coefficients (diagonalEigenangleMatrix φ) (2 * N) hcard
      (torus_charpolyRev_coeff_real φ) s k]
  change (∫ A, polynomialMomentFromCoefficients s k (f A) ∂μ) =
    ∫ φ, polynomialMomentFromCoefficients s k (g φ) ∂ν
  rw [← integral_map hf.measurable.aemeasurable hΦ.aestronglyMeasurable,
    ← integral_map hg.measurable.aemeasurable hΦ.aestronglyMeasurable, hlaw]

theorem uspPolynomialMoment_eq_torus (hTests : USpCharacteristicProductTests) (N s k : ℕ) :
    uspPolynomialMoment N s k =
      ∫ φ, iteratedDeriv k (polynomialCharacteristic (diagonalEigenangleMatrix φ)) 1 ^ s
        ∂eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ)) :=
  integral_polynomialMoment_eq_of_coefficientLaw spMatrix (continuous_spMatrix N)
    (card_spIndex N).le (fun A j => spMatrix_charpolyRev_coeff_real A j)
    (uspCharacteristicCoefficients_map_eq_torus hTests N) s k

theorem soPolynomialMoment_eq_torus (hTests : SOCharacteristicProductTests) (N s k : ℕ) :
    soPolynomialMoment N s k =
      ∫ φ, iteratedDeriv k (polynomialCharacteristic (diagonalEigenangleMatrix φ)) 1 ^ s
        ∂eigenangleLaw N (fun _ => 1) :=
  integral_polynomialMoment_eq_of_coefficientLaw soComplexMatrix (continuous_soComplexMatrix N)
    (card_soIndex N).le (fun A j => soMatrix_charpolyRev_coeff_real A j)
    (soCharacteristicCoefficients_map_eq_torus hTests N) s k

private theorem measurable_scaledJacobiPolynomialDerivative (N k : ℕ) :
    Measurable (@scaledJacobiPolynomialDerivative N k) := by
  unfold scaledJacobiPolynomialDerivative
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_scaledJacobiElementary _ _).const_mul _

private theorem ae_torusPolynomialDerivative_eq_scaled {N s k : ℕ}
    (hN : 0 < N) (hk : k / 2 ≤ N) (w : ℝ → ℝ) :
    (fun φ => iteratedDeriv k (polynomialCharacteristic (diagonalEigenangleMatrix φ)) 1 ^ s) =ᵐ[eigenangleLaw N w]
      fun φ => jacobiCharacteristicPower s (eigenangleCoordinates φ) *
        ((N : ℝ) ^ (k * s) * scaledJacobiPolynomialDerivative k (eigenangleCoordinates φ) ^ s) := by
  filter_upwards [ae_eigenangleLaw_mem N w] with φ hφ
  let x := eigenangleCoordinates φ
  have hx i : 0 < x i := (mapsTo_eigenangleToJacobi (hφ.2 i)).1
  have hD : ContDiff ℝ k (jacobiPolynomialProduct x) := by
    unfold jacobiPolynomialProduct jacobiPolynomialPair
    fun_prop
  have hScaled := (eq_div_iff (pow_ne_zero k (by exact_mod_cast hN.ne'))).mp
    (scaledJacobiPolynomialDerivative_eq_iteratedDeriv N k hN hk x)
  rw [polynomialCharacteristic_diagonal φ hx, iteratedDeriv_const_mul _ hD.contDiffAt,
    ← hScaled, mul_pow, mul_pow, ← pow_mul, jacobiCharacteristicPower, Real.rpow_natCast]
  ring

theorem uspPolynomialMoment_eq_pure_mul_scaledJacobi (hTests : USpCharacteristicProductTests)
    (N s k : ℕ) (hN : 0 < N) (hk : k / 2 ≤ N) :
    uspPolynomialMoment N s k = uspTorusPureMoment N s *
      ((N : ℝ) ^ (k * s) *
        ∫ x, scaledJacobiPolynomialDerivative k x ^ s ∂jacobiLaw N ((s : ℝ) + 1 / 2) (1 / 2)) := by
  rw [uspPolynomialMoment_eq_torus hTests, integral_congr_ae (ae_torusPolynomialDerivative_eq_scaled hN hk _)]
  rw [integral_usp_eigenangle_tilt N (s : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    _ (((measurable_scaledJacobiPolynomialDerivative N k).pow_const s).const_mul _),
    integral_const_mul]
  rfl

theorem soPolynomialMoment_eq_pure_mul_scaledJacobi (hTests : SOCharacteristicProductTests)
    (N s k : ℕ) (hN : 0 < N) (hk : k / 2 ≤ N) :
    soPolynomialMoment N s k = soTorusPureMoment N s *
      ((N : ℝ) ^ (k * s) *
        ∫ x, scaledJacobiPolynomialDerivative k x ^ s ∂jacobiLaw N ((s : ℝ) - 1 / 2) (-1 / 2)) := by
  rw [soPolynomialMoment_eq_torus hTests, integral_congr_ae (ae_torusPolynomialDerivative_eq_scaled hN hk _)]
  rw [integral_so_eigenangle_tilt N (s : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    _ (((measurable_scaledJacobiPolynomialDerivative N k).pow_const s).const_mul _),
    integral_const_mul]
  rfl

private def clipPolynomialCoeff (M x : ℝ) : ℝ := max (-M) (min M x)

private theorem abs_clipPolynomialCoeff_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |clipPolynomialCoeff M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_left _ _)⟩

private theorem clipPolynomialCoeff_eq {M x : ℝ} (h : |x| ≤ M) :
    clipPolynomialCoeff M x = x := by
  rw [clipPolynomialCoeff, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

private def polynomialLinearValue {m : ℕ} (x : Fin m → ℝ) (c : Fin (m + 1) → ℝ) : ℝ :=
  c 0 + ∑ j : Fin m, c j.succ * x j

private def polynomialMomentTest {m : ℕ} (s : ℕ) (M : ℝ)
    (w : (Fin m → ℝ) × (Fin (m + 1) → ℝ)) : ℝ :=
  |polynomialLinearValue w.1 (clipPolynomialCoeff M ∘ w.2)| ^ s

private theorem continuous_polynomialMomentTest (m s : ℕ) (M : ℝ) :
    Continuous (polynomialMomentTest (m := m) s M) := by
  unfold polynomialMomentTest polynomialLinearValue
  apply Continuous.pow
  apply Continuous.abs
  have hc (j : Fin (m + 1)) : Continuous (fun w : (Fin m → ℝ) × (Fin (m + 1) → ℝ) =>
      clipPolynomialCoeff M (w.2 j)) := by
    unfold clipPolynomialCoeff
    exact continuous_const.max (continuous_const.min ((continuous_apply j).comp continuous_snd))
  apply (hc 0).add
  exact continuous_finsetSum _ (fun j _ => (hc j.succ).mul ((continuous_apply j).comp continuous_fst))

private theorem polynomialMomentTest_growth {m s : ℕ} {M p q : ℝ}
    (hM : 1 ≤ M) (hp : 1 ≤ p) (hsq : (s : ℝ) * q = p)
    (w : (Fin m → ℝ) × (Fin (m + 1) → ℝ)) :
    (polynomialMomentTest s M w) ^ q ≤
      M ^ p * ((m + 1 : ℕ) : ℝ) ^ (p - 1) * (1 + ∑ j, |w.1 j| ^ p) := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let B := M * (1 + ∑ j, |w.1 j|)
  have hlin : |polynomialLinearValue w.1 (clipPolynomialCoeff M ∘ w.2)| ≤ B := by
    unfold polynomialLinearValue
    calc
      _ ≤ |clipPolynomialCoeff M (w.2 0)| + |∑ j : Fin m, clipPolynomialCoeff M (w.2 j.succ) * w.1 j| :=
        abs_add_le _ _
      _ ≤ M + ∑ j, M * |w.1 j| := by
        apply add_le_add (abs_clipPolynomialCoeff_le hM₀ _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_clipPolynomialCoeff_le hM₀ _) (abs_nonneg _)
      _ = B := by rw [← Finset.mul_sum]; unfold B; ring
  let v : Fin (m + 1) → ℝ := Fin.cons 1 (fun i => |w.1 i|)
  have hsum := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (univ : Finset (Fin (m + 1)))) (f := v) hp
    (fun i _ => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [v]
      · exact abs_nonneg _)
  simp only [card_univ, Fintype.card_fin, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ,
    Real.one_rpow] at hsum
  unfold polynomialMomentTest
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), hsq]
  refine (Real.rpow_le_rpow (abs_nonneg _) hlin (zero_le_one.trans hp)).trans ?_
  unfold B
  rw [Real.mul_rpow hM₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hM₀ _)

private def polynomialCoefficients (k N : ℕ) (j : Fin (k / 2 + 1)) : ℝ :=
  scaledPolynomialDerivativeCoeff N k j.val

private def polynomialLimitCoefficients (k : ℕ) (j : Fin (k / 2 + 1)) : ℝ :=
  (k.factorial : ℝ) / (4 ^ j.val * ((k - 2 * j.val).factorial : ℝ))

private theorem tendsto_polynomialCoefficients (k : ℕ) :
    Tendsto (polynomialCoefficients k) atTop (𝓝 (polynomialLimitCoefficients k)) :=
  tendsto_pi_nhds.mpr fun j => tendsto_scaledPolynomialDerivativeCoeff k j.val

private theorem polynomialLinearValue_jacobi {k N : ℕ} (x : Fin N → ℝ) :
    polynomialLinearValue (fun j : Fin (k / 2) => scaledJacobiElementary (j.val + 1) x)
      (polynomialCoefficients k N) = scaledJacobiPolynomialDerivative k x := by
  rw [scaledJacobiPolynomialDerivative, Fin.sum_univ_succ]
  simp only [polynomialLinearValue, polynomialCoefficients, Fin.val_zero, Fin.val_succ,
    scaledJacobiElementary_zero, mul_one]

private theorem polynomialLinearValue_bessel (k : ℕ) (ω : InverseWishart.Omega) :
    polynomialLinearValue (fun j : Fin (k / 2) => besselElementary (j.val + 1) ω)
      (polynomialLimitCoefficients k) = derivativeLimit k ω := by
  unfold derivativeLimit
  rw [← Fin.sum_univ_eq_sum_range (fun j =>
    (k.factorial : ℝ) / (4 ^ j * ((k - 2 * j).factorial : ℝ)) * besselElementary j ω),
    Fin.sum_univ_succ]
  simp only [polynomialLinearValue, polynomialLimitCoefficients, Fin.val_zero, Fin.val_succ,
    besselElementary_zero, mul_one]

/-- The normalized polynomial derivative moment converges for real Jacobi
shape (a>0) and integer exponent (s<a+1). -/
theorem tendsto_jacobiPolynomialDerivativeMoment (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) {s : ℕ}
    (hs : 0 < s) (hsa : (s : ℝ) < a + 1) (k : ℕ) :
    Tendsto (fun N : ℕ => ∫ x, scaledJacobiPolynomialDerivative k x ^ s ∂jacobiLaw N a b)
      atTop (𝓝 (∫ ω, derivativeLimit k ω ^ s ∂ν.toMeasure)) := by
  let p : ℝ := ((s : ℝ) + a + 1) / 2
  let q : ℝ := p / s
  have hsp : (s : ℝ) < p := by dsimp [p]; linarith
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hp : 1 ≤ p := hsR.trans hsp.le
  have hpa : p < a + 1 := by dsimp [p]; linarith
  have hq : 1 < q := (lt_div_iff₀ hs₀).mpr (by simpa using hsp)
  have hsq : (s : ℝ) * q = p := by dsimp [q]; rw [mul_div_cancel₀ _ hs₀.ne']
  have hc := tendsto_polynomialCoefficients k
  obtain ⟨M₀, hM₀⟩ := ((Metric.isBounded_range_of_tendsto _ hc).insert
    (polynomialLimitCoefficients k)).exists_norm_le
  let M : ℝ := max 1 M₀
  have hM : 1 ≤ M := le_max_left _ _
  have hclip (c : Fin (k / 2 + 1) → ℝ)
      (h : c ∈ Set.insert (polynomialLimitCoefficients k) (Set.range (polynomialCoefficients k))) :
      clipPolynomialCoeff M ∘ c = c := by
    funext j
    apply clipPolynomialCoeff_eq
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm c j).trans ((hM₀ _ h).trans (le_max_right _ _))
  obtain ⟨_, _, hL⟩ := tendsto_integral_jacobiElementary_with_parameter_of_real_growth
    a b ha hb hν hp hpa hc (continuous_polynomialMomentTest _ s M)
    (fun w => pow_nonneg (abs_nonneg _) s) hq (by positivity)
    (polynomialMomentTest_growth hM hp hsq)
  have hBessel :
      (fun ω => polynomialMomentTest s M
        ((fun j => besselElementary (j.val + 1) ω), polynomialLimitCoefficients k))
          =ᵐ[ν.toMeasure] fun ω => derivativeLimit k ω ^ s := by
    filter_upwards [(bessel_orderedLaw a ν (by linarith) hν).1] with ω hω
    unfold polynomialMomentTest
    rw [hclip _ (Set.mem_insert _ _), polynomialLinearValue_bessel]
    have hnon : 0 ≤ derivativeLimit k ω :=
      sum_nonneg fun j _ => mul_nonneg (by positivity) (besselElementary_nonneg hω.2.1 j)
    rw [abs_of_nonneg hnon]
  rw [integral_congr_ae hBessel] at hL
  refine hL.congr' (Eventually.of_forall fun N => ?_)
  apply integral_congr_ae
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  unfold polynomialMomentTest
  rw [hclip _ (Set.mem_insert_of_mem _ (Set.mem_range_self N)), polynomialLinearValue_jacobi]
  have hnon : 0 ≤ scaledJacobiPolynomialDerivative k x := by
    unfold scaledJacobiPolynomialDerivative
    refine sum_nonneg fun j _ => mul_nonneg (by unfold scaledPolynomialDerivativeCoeff; positivity) ?_
    unfold scaledJacobiElementary finiteElementary
    exact sum_nonneg fun S _ => prod_nonneg fun i _ =>
      inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (hx.2 i).le)
  rw [abs_of_nonneg hnon]

private theorem tendsto_polynomialMoment_of_factorization (s k : ℕ) (F P D : ℕ → ℝ)
    (u c d : ℝ)
    (hfactor : ∀ N, 0 < N → k / 2 ≤ N → F N = P N * ((N : ℝ) ^ (k * s) * D N))
    (hP : Tendsto (fun N => P N / (N : ℝ) ^ u) atTop (𝓝 c))
    (hD : Tendsto D atTop (𝓝 d)) :
    Tendsto (fun N => F N / (N : ℝ) ^ (u + (k : ℝ) * s)) atTop (𝓝 (c * d)) := by
  refine (hP.mul hD).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop (k / 2)] with N hN hk
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [hfactor N hN hk, Real.rpow_add hN', ← Nat.cast_mul, Real.rpow_natCast]
  field_simp

/-- Corollary 1.12 follows from the exact normalized Haar characteristic
product tests, with the checked Barnes and real-order Jacobi bounds. -/
theorem corollary1_12_of_characteristicProducts (hUSp : USpCharacteristicProductTests)
    (hSO : SOCharacteristicProductTests) : Corollary1_12 := by
  intro s k hs hk
  obtain ⟨hIU, hIS⟩ := polynomialDerivativeConstant_integrable s k hs
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  constructor <;> intro ν hν
  · refine ⟨hIU ν hν, ?_⟩
    rw [polynomialDerivativeConstant_eq_integral s k ν (hIU ν hν)]
    exact tendsto_polynomialMoment_of_factorization s k _ _ _ _ _ _
      (fun N => uspPolynomialMoment_eq_pure_mul_scaledJacobi hUSp N s k)
      (tendsto_uspTorusPureMoment_of_unitaryBarnes unitaryPureBarnesLimit (Nat.cast_nonneg s))
      (tendsto_jacobiPolynomialDerivativeMoment _ _ (by linarith) (by norm_num) hν hs (by linarith) k)
  · refine ⟨hIS ν hν, ?_⟩
    rw [polynomialDerivativeConstant_eq_integral s k ν (hIS ν hν)]
    exact tendsto_polynomialMoment_of_factorization s k _ _ _ _ _ _
      (fun N => soPolynomialMoment_eq_pure_mul_scaledJacobi hSO N s k)
      (tendsto_soTorusPureMoment_of_unitaryBarnes unitaryPureBarnesLimit (Nat.cast_nonneg s))
      (tendsto_jacobiPolynomialDerivativeMoment _ _ (by linarith) (by norm_num) hν hs (by linarith) k)

end SymplecticOrthogonal
