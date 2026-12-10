module

public import SymplecticOrthogonal.TorusCharacteristic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import InterlacingDiffusions.Analysis.KarlinMcGregor
import InverseWishart.ReciprocalDensity

/-! The scalar and ordered determinant orthogonality used for the paired classical tori. -/

open MeasureTheory Set
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem integral_cos_int_frequency (k : ℤ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * x)) =
      if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [ite_eq_right hk, intervalIntegral.integral_comp_mul_left _ hkR, mul_zero, integral_cos]
    simp [Real.sin_int_mul_pi]

theorem integral_sin_natFrequency_mul (m n : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin ((m + 1 : ℕ) * x) * Real.sin ((n + 1 : ℕ) * x)) =
      if m = n then Real.pi / 2 else 0 := by
  let u : ℤ := (m : ℤ) + 1
  let v : ℤ := (n : ℤ) + 1
  have hpoint (x : ℝ) :
      Real.sin ((m + 1 : ℕ) * x) * Real.sin ((n + 1 : ℕ) * x) =
        (1 / 2 : ℝ) * (Real.cos (((u - v : ℤ) : ℝ) * x) -
          Real.cos (((u + v : ℤ) : ℝ) * x)) := by
    have he := Real.two_mul_sin_mul_sin ((m + 1 : ℕ) * (x : ℝ)) ((n + 1 : ℕ) * (x : ℝ))
    push_cast at he ⊢
    dsimp [u, v]
    push_cast
    ring_nf at he ⊢
    linarith
  have hsum : u + v ≠ 0 := by dsimp [u, v]; omega
  have hdiff : u - v = 0 ↔ m = n := by dsimp [u, v]; omega
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => Real.cos (((u - v : ℤ) : ℝ) * x)) by fun_prop).intervalIntegrable 0 Real.pi)
      ((show Continuous (fun x : ℝ => Real.cos (((u + v : ℤ) : ℝ) * x)) by fun_prop).intervalIntegrable 0 Real.pi),
    integral_cos_int_frequency, integral_cos_int_frequency, ite_eq_right hsum]
  by_cases h : m = n <;> simp [hdiff, h, div_eq_mul_inv, mul_comm]

theorem integral_cos_natFrequency_mul (m n : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos (m * x) * Real.cos (n * x)) =
      if m = n then (if m = 0 then Real.pi else Real.pi / 2) else 0 := by
  open Polynomial.Chebyshev in
  have hgo :
      (∫ x in (0 : ℝ)..Real.pi, Real.cos (m * x) * Real.cos (n * x)) =
        ∫ x, (T ℝ (m : ℤ)).eval x * (T ℝ (n : ℤ)).eval x ∂measureT := by
    rw [integral_measureT_eq_integral_cos]
    simp [T_real_cos]
  rw [hgo]
  by_cases h : m = n
  · subst n
    rw [ite_eq_left rfl]
    by_cases hz : m = 0
    · subst m
      exact Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero
    · rw [ite_eq_right hz]
      exact Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hz
  · rw [ite_eq_right h]
    exact Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne h


/-- Integrate two determinants with columns indexed by the ordered eigenangles. -/
theorem integral_eigenangle_det_mul_det {N : ℕ} (f g : Fin N → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    (∫ θ in eigenangleChamber N,
      (Matrix.of (fun i j => f i (θ j))).det * (Matrix.of (fun i j => g i (θ j))).det) =
      (Matrix.of fun i j => ∫ t in (0 : ℝ)..Real.pi, f i t * g j t).det := by
  let box : Set (Fin N → ℝ) := (univ : Set (Fin N)).pi fun _ => Ioo 0 Real.pi
  let strict := InterlacingDiffusions.strictChamber N ∩ box
  let detProd (θ : Fin N → ℝ) :=
    (Matrix.of (fun i j => f i (θ j))).det * (Matrix.of (fun i j => g i (θ j))).det
  have hs : MeasurableSet strict :=
    (InterlacingDiffusions.measurableSet_strictChamber N).inter
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  have hrestrict : (∫ θ in eigenangleChamber N, detProd θ) = ∫ θ in strict, detProd θ := by
    rw [← integral_indicator (measurableSet_eigenangleChamber N), ← integral_indicator hs]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun θ => by
      by_cases hθ : θ ∈ eigenangleChamber N
      · by_cases hθ' : θ ∈ strict
        · rw [indicator_of_mem hθ, indicator_of_mem hθ']
        · have hmono : Monotone θ := hθ.1
          have hstrict : ¬ StrictMono θ := fun h => hθ' ⟨h, by simpa [box] using hθ.2⟩
          unfold StrictMono at hstrict
          push Not at hstrict
          obtain ⟨i, j, hij, hle⟩ := hstrict
          have heq : θ i = θ j := (hmono hij.le).antisymm hle
          have hzero : detProd θ = 0 := by
            unfold detProd
            rw [Matrix.det_zero_of_column_eq hij.ne (fun k => congrArg (f k) heq), zero_mul]
          rw [indicator_of_mem hθ, indicator_of_notMem hθ', hzero]
      · have hθ' : θ ∉ strict := fun h => hθ ⟨(show StrictMono θ from h.1).monotone,
          by simpa [box] using h.2⟩
        rw [indicator_of_notMem hθ, indicator_of_notMem hθ']
  let μ : Measure ℝ := volume.restrict (Ioo 0 Real.pi)
  have hint (i j : Fin N) : Integrable (fun t => f i t * g j t) μ :=
    (((hf i).mul (hg j)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  change (∫ θ in eigenangleChamber N, detProd θ) = _
  rw [hrestrict]
  have hvol : (Measure.pi fun _ : Fin N => μ).restrict (InterlacingDiffusions.strictChamber N) =
      volume.restrict strict := by
    rw [← Measure.restrict_pi_pi, ← volume_pi,
      Measure.restrict_restrict (InterlacingDiffusions.measurableSet_strictChamber N)]
  rw [← hvol]
  change (∫ θ in InterlacingDiffusions.strictChamber N, detProd θ
    ∂Measure.pi (fun _ : Fin N => μ)) = _
  rw [show (∫ θ in InterlacingDiffusions.strictChamber N, detProd θ
    ∂Measure.pi (fun _ : Fin N => μ)) = _ from
      InterlacingDiffusions.integral_ordered_andreief μ f g hint]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  unfold μ
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

/-- Two cosine alternants have zero inner product if one row frequency
of the first alternant is absent from the second. -/
theorem integral_eigenangle_cosineAlternants_eq_zero {N : ℕ} (d e : Fin N → ℕ)
    (h : ∃ i, ∀ j, d i ≠ e j) :
    (∫ θ in eigenangleChamber N,
      (Matrix.of (fun i j => Real.cos (d i * θ j))).det *
        (Matrix.of (fun i j => Real.cos (e i * θ j))).det) = 0 := by
  rw [integral_eigenangle_det_mul_det (fun i t => Real.cos (d i * t))
    (fun i t => Real.cos (e i * t)) (fun _ => by fun_prop) (fun _ => by fun_prop)]
  obtain ⟨i, hi⟩ := h
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp [integral_cos_natFrequency_mul, hi j]

/-- Two positive sine-frequency alternants have zero inner product if one row
frequency of the first alternant is absent from the second. -/
theorem integral_eigenangle_sineAlternants_eq_zero {N : ℕ} (d e : Fin N → ℕ)
    (h : ∃ i, ∀ j, d i ≠ e j) :
    (∫ θ in eigenangleChamber N,
      (Matrix.of (fun i j => Real.sin ((d i + 1 : ℕ) * θ j))).det *
        (Matrix.of (fun i j => Real.sin ((e i + 1 : ℕ) * θ j))).det) = 0 := by
  rw [integral_eigenangle_det_mul_det (fun i t => Real.sin ((d i + 1 : ℕ) * t))
    (fun i t => Real.sin ((e i + 1 : ℕ) * t)) (fun _ => by fun_prop) (fun _ => by fun_prop)]
  obtain ⟨i, hi⟩ := h
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simpa only [Matrix.of_apply, Nat.cast_add, Nat.cast_one, ite_eq_right (hi j)] using
    integral_sin_natFrequency_mul (d i) (e j)


private theorem det_polynomial_eval {N : ℕ} (p : Fin N → Polynomial ℝ)
    (hdegree : ∀ i, (p i).natDegree = i.val) (v : Fin N → ℝ) :
    (Matrix.of (fun i j => (p i).eval (v j))).det =
      (Matrix.vandermonde v).det * ∏ i, (p i).leadingCoeff := by
  rw [← Matrix.det_transpose]
  change (Matrix.of (fun i j => (p j).eval (v i))).det = _
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v p
    (fun i => (hdegree i).le), Matrix.det_mul]
  have hupper : Matrix.IsUpperTriangular (Matrix.of fun i j : Fin N => (p j).coeff i.val) := by
    intro i j hij
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdegree j ▸ hij)
  rw [Matrix.det_of_isUpperTriangular hupper]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (p i).coeff i.val = (p i).leadingCoeff
  rw [Polynomial.leadingCoeff, hdegree i]

/-- The squared baseline cosine alternant is a positive multiple of the even
orthogonal angular density. -/
theorem eigenangle_cosineBaseline_sq {N : ℕ} (θ : Fin N → ℝ) :
    (Matrix.of (fun i j : Fin N => Real.cos ((i.val : ℝ) * θ j))).det ^ 2 =
      (∏ i : Fin N, (Polynomial.Chebyshev.T ℝ (i.val : ℤ)).leadingCoeff) ^ 2 *
        realEigenangleDensity N (fun _ => 1) θ := by
  let p (i : Fin N) := Polynomial.Chebyshev.T ℝ (i.val : ℤ)
  have hM : Matrix.of (fun i j : Fin N => Real.cos ((i.val : ℝ) * θ j)) =
      Matrix.of (fun i j => (p i).eval (Real.cos (θ j))) := by
    ext i j
    simp [p]
  have hdegree (i : Fin N) : (p i).natDegree = i.val := by
    simp [p, Polynomial.Chebyshev.natDegree_T]
  rw [hM, det_polynomial_eval p hdegree, mul_pow, InverseWishart.matrix_det_vandermonde_sq]
  simp only [realEigenangleDensity, Finset.prod_const_one, mul_one, p]
  ring

/-- The squared baseline sine alternant is a positive multiple of the
symplectic angular density. -/
theorem eigenangle_sineBaseline_sq {N : ℕ} (θ : Fin N → ℝ) :
    (Matrix.of (fun i j : Fin N => Real.sin ((i.val + 1 : ℕ) * θ j))).det ^ 2 =
      (∏ i : Fin N, (Polynomial.Chebyshev.U ℝ (i.val : ℤ)).leadingCoeff) ^ 2 *
        realEigenangleDensity N (fun t => Real.sin t ^ (2 : ℕ)) θ := by
  let p (i : Fin N) := Polynomial.Chebyshev.U ℝ (i.val : ℤ)
  let A := Matrix.of (fun i j : Fin N => (p i).eval (Real.cos (θ j)))
  have hM : Matrix.of (fun i j : Fin N => Real.sin ((i.val + 1 : ℕ) * θ j)) =
      Matrix.of (fun i j : Fin N => Real.sin (θ j) * A i j) := by
    ext i j
    simp [p, A, mul_comm (Real.sin (θ j))]
  have hdegree (i : Fin N) : (p i).natDegree = i.val :=
    Polynomial.Chebyshev.natDegree_U_natCast ℝ i.val
  rw [hM, Matrix.det_mul_row, mul_pow]
  change (∏ i, Real.sin (θ i)) ^ 2 * A.det ^ 2 = _
  rw [show A.det = _ from det_polynomial_eval p hdegree (fun j => Real.cos (θ j)),
    mul_pow, InverseWishart.matrix_det_vandermonde_sq, ← Finset.prod_pow]
  unfold realEigenangleDensity p
  ring


private theorem integral_eigenangleLaw_eq_zero_of_alternants {N : ℕ}
    (w : ℝ → ℝ) (hw : Measurable w) (hwn : ∀ t, 0 ≤ w t)
    (F B A : (Fin N → ℝ) → ℝ) (c q : ℝ) (hc : 0 < c)
    (hB : ∀ θ, B θ ^ 2 = c * realEigenangleDensity N w θ)
    (hF : ∀ θ, F θ * B θ = q * A θ)
    (hA : (∫ θ in eigenangleChamber N, A θ * B θ) = 0) :
    (∫ θ, F θ ∂eigenangleLaw N w) = 0 := by
  have hnonneg (θ : Fin N → ℝ) : 0 ≤ realEigenangleDensity N w θ :=
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => hwn _)
  have hFB : c * (∫ θ in eigenangleChamber N, realEigenangleDensity N w θ * F θ) = 0 := by
    rw [← integral_const_mul]
    calc
      _ = ∫ θ in eigenangleChamber N, q * (A θ * B θ) := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun θ => ?_
        change c * (realEigenangleDensity N w θ * F θ) = q * (A θ * B θ)
        rw [← mul_assoc, ← hB, mul_comm (B θ ^ 2), pow_two, ← mul_assoc, hF, mul_assoc]
      _ = 0 := by rw [integral_const_mul, hA, mul_zero]
  have hFB' := (mul_eq_zero.mp hFB).resolve_left hc.ne'
  rw [eigenangleLaw, InverseWishart.normalize, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_realEigenangleDensity N hw).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul, hFB', mul_zero]

/-- A real test satisfying the cosine alternant identity has zero even
orthogonal torus expectation when a row frequency exceeds the baseline. -/
theorem integral_so_eigenangleLaw_eq_zero_of_cosineAlternant {N : ℕ}
    (F : (Fin N → ℝ) → ℝ) (d : Fin N → ℕ) (q : ℝ)
    (hd : ∃ i, N ≤ d i)
    (hF : ∀ θ, F θ * (Matrix.of (fun i j : Fin N => Real.cos ((i.val : ℝ) * θ j))).det =
      q * (Matrix.of (fun i j => Real.cos (d i * θ j))).det) :
    (∫ θ, F θ ∂eigenangleLaw N (fun _ => 1)) = 0 := by
  refine integral_eigenangleLaw_eq_zero_of_alternants _ measurable_const (fun _ => zero_le_one)
    F _ _ _ q ?_ eigenangle_cosineBaseline_sq hF ?_
  · simp only [Polynomial.Chebyshev.leadingCoeff_T]
    positivity
  · refine integral_eigenangle_cosineAlternants_eq_zero d Fin.val ?_
    obtain ⟨i, hi⟩ := hd
    exact ⟨i, fun j => ne_of_gt (j.isLt.trans_le hi)⟩

/-- A real test satisfying the sine alternant identity has zero symplectic
torus expectation when a row frequency exceeds the baseline. -/
theorem integral_usp_eigenangleLaw_eq_zero_of_sineAlternant {N : ℕ}
    (F : (Fin N → ℝ) → ℝ) (d : Fin N → ℕ) (q : ℝ)
    (hd : ∃ i, N ≤ d i)
    (hF : ∀ θ, F θ *
      (Matrix.of (fun i j : Fin N => Real.sin ((i.val + 1 : ℕ) * θ j))).det =
      q * (Matrix.of (fun i j => Real.sin ((d i + 1 : ℕ) * θ j))).det) :
    (∫ θ, F θ ∂eigenangleLaw N (fun t => Real.sin t ^ (2 : ℕ))) = 0 := by
  refine integral_eigenangleLaw_eq_zero_of_alternants _ (by fun_prop) (fun t => sq_nonneg _)
    F _ _ _ q ?_ eigenangle_sineBaseline_sq hF ?_
  · simp only [Polynomial.Chebyshev.leadingCoeff_U_natCast]
    positivity
  · refine integral_eigenangle_sineAlternants_eq_zero d Fin.val ?_
    obtain ⟨i, hi⟩ := hd
    exact ⟨i, fun j => ne_of_gt (j.isLt.trans_le hi)⟩


private theorem integral_complex_eq_zero_of_alternants {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (F : X → ℂ) (A B : X → ℝ) (q : ℂ)
    (h : ∀ x, F x * (B x : ℂ) = q * (A x : ℂ))
    (hreal : ∀ (f : X → ℝ) (r : ℝ), (∀ x, f x * B x = r * A x) → (∫ x, f x ∂μ) = 0) :
    (∫ x, F x ∂μ) = 0 := by
  by_cases hI : Integrable F μ
  · apply Complex.ext
    · calc
        (∫ x, F x ∂μ).re = ∫ x, (F x).re ∂μ := (integral_re hI).symm
        _ = 0 := hreal (fun x => (F x).re) q.re fun x => by
          simpa [Complex.mul_re] using congrArg Complex.re (h x)
    · calc
        (∫ x, F x ∂μ).im = ∫ x, (F x).im ∂μ := (integral_im hI).symm
        _ = 0 := hreal (fun x => (F x).im) q.im fun x => by
          simpa [Complex.mul_im] using congrArg Complex.im (h x)
  · exact integral_undef hI

/-- The complex form of the even orthogonal torus vanishing needed by the
spectral-polynomial alternant identity. -/
theorem integral_so_eigenangleLaw_complex_eq_zero_of_cosineAlternant {N : ℕ}
    (F : (Fin N → ℝ) → ℂ) (d : Fin N → ℕ) (q : ℂ) (hd : ∃ i, N ≤ d i)
    (hF : ∀ θ, F θ * (↑(Matrix.of (fun i j : Fin N => Real.cos ((i.val : ℝ) * θ j))).det : ℂ) =
      q * (↑(Matrix.of (fun i j : Fin N => Real.cos (d i * θ j))).det : ℂ)) :
    (∫ θ, F θ ∂eigenangleLaw N (fun _ => 1)) = 0 :=
  integral_complex_eq_zero_of_alternants F _ _ q hF fun f r =>
    integral_so_eigenangleLaw_eq_zero_of_cosineAlternant f d r hd

/-- The complex form of the symplectic torus vanishing needed by the
spectral-polynomial alternant identity. -/
theorem integral_usp_eigenangleLaw_complex_eq_zero_of_sineAlternant {N : ℕ}
    (F : (Fin N → ℝ) → ℂ) (d : Fin N → ℕ) (q : ℂ) (hd : ∃ i, N ≤ d i)
    (hF : ∀ θ, F θ *
      (↑(Matrix.of (fun i j : Fin N => Real.sin ((i.val + 1 : ℕ) * θ j))).det : ℂ) =
      q * (↑(Matrix.of (fun i j : Fin N => Real.sin ((d i + 1 : ℕ) * θ j))).det : ℂ)) :
    (∫ θ, F θ ∂eigenangleLaw N (fun t => Real.sin t ^ (2 : ℕ))) = 0 :=
  integral_complex_eq_zero_of_alternants F _ _ q hF fun f r =>
    integral_usp_eigenangleLaw_eq_zero_of_sineAlternant f d r hd


/-- The determinant in each Haar product test gives exactly the two
reciprocal phase factors used in the Type C and D dual Cauchy identities. -/
theorem determinant_diagonalEigenangleMatrix_eq_phase_factors {N : ℕ}
    (θ : Fin N → ℝ) (z : ℂ) :
    (1 - z • diagonalEigenangleMatrix θ).det =
      ∏ j, (1 - z * Complex.exp (Complex.I * (θ j : ℂ))) *
        (1 - z * (Complex.exp (Complex.I * (θ j : ℂ)))⁻¹) := by
  classical
  rw [diagonalEigenangleMatrix, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
    Matrix.diagonal_sub, Matrix.det_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
  rw [← Complex.exp_neg, neg_mul]

/-- The spectral coordinate of a unit phase is twice the real cosine. -/
theorem phase_add_inv_eq_two_cos (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      2 * (Real.cos θ : ℂ) := by
  rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.two_cos,
    mul_comm Complex.I (θ : ℂ), neg_mul]

/-- The paired characteristic polynomial in the Jacobi coordinate. -/
theorem determinant_diagonalEigenangleMatrix_eq_jacobi {N : ℕ} (θ : Fin N → ℝ) (z : ℂ) :
    (1 - z • diagonalEigenangleMatrix θ).det =
      ∏ j, ((1 - z) ^ 2 + 4 * z * (eigenangleCoordinates θ j : ℂ)) := by
  rw [determinant_diagonalEigenangleMatrix_eq_phase_factors]
  apply Finset.prod_congr rfl
  intro j _
  let u := Complex.exp (Complex.I * (θ j : ℂ))
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hus : u + u⁻¹ = 2 * (Real.cos (θ j) : ℂ) := phase_add_inv_eq_two_cos (θ j)
  change (1 - z * u) * (1 - z * u⁻¹) = _
  calc
    _ = 1 - z * (u + u⁻¹) + z ^ 2 * (u * u⁻¹) := by ring
    _ = _ := by
      rw [hus, mul_inv_cancel₀ hu]
      simp only [eigenangleCoordinates, eigenangleToJacobi, Complex.ofReal_div,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring

end SymplecticOrthogonal
