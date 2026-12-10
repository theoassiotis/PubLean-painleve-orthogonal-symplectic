import DistinguishedPainleve.Section2LaguerreLadder
import DistinguishedPainleve.Section2LaguerreParameter
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The log-norm derivative in Chen–McKay (238) for the weight (48).
The basis of monic orthogonal polynomials is held fixed at the
point of differentiation, so its parameter derivatives are unnecessary. -/

open Filter MeasureTheory Set Polynomial
open scoped BigOperators Topology Matrix

namespace DistinguishedPainleve

noncomputable section

private theorem exists_moved_off_index {ι : Type*} [DecidableEq ι]
    {σ : Equiv.Perm ι} (hσ : σ ≠ 1) (i : ι) : ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hσ
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    have eq := h (σ i) hi
    exact hi (σ.injective eq)
  · exact h j hj

/-- Jacobi's derivative formula at a diagonal matrix with nonzero entries. -/
private theorem hasDerivAt_det_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {d : ι → ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun u => A u i j) (B i j) t)
    (hdiag : A t = Matrix.diagonal d) (hd : ∀ i, d i ≠ 0) :
    HasDerivAt (fun u => (A u).det) ((∏ i, d i) * ∑ i, B i i / d i) t := by
  let D (σ : Equiv.Perm ι) := ∑ i : ι, (∏ j ∈ Finset.univ.erase i, A t (σ j) j) * B (σ i) i
  have hD (σ : Equiv.Perm ι) :
      HasDerivAt (fun u => (↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A u (σ i) i)
        ((↑(Equiv.Perm.sign σ) : ℤ) * D σ) t := by
    have hp := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι)) fun i _ => hA (σ i) i
    simpa only [D, smul_eq_mul] using hp.const_mul ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ)
  have hdet : HasDerivAt (fun u => (A u).det)
      (∑ σ : Equiv.Perm ι, ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * D σ) t := by
    simp only [Matrix.det_apply']
    exact HasDerivAt.fun_sum (fun σ _ => hD σ)
  convert hdet using 1
  have hz (σ : Equiv.Perm ι) (hσ : σ ≠ 1) : D σ = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j, hji, hj⟩ := exists_moved_off_index hσ i
    rw [Finset.prod_eq_zero (f := fun k => A t (σ k) k)
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      (show A t (σ j) j = 0 by rw [hdiag, Matrix.diagonal_apply_ne _ hj]), zero_mul]
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, D,
      Equiv.Perm.one_apply, hdiag, Matrix.diagonal_apply_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
    field_simp [hd i]
  · intro σ _ hσ
    rw [hz σ hσ, mul_zero]
  · simp

theorem hasDerivAt_deformedLaguerreMoment_shift (k : ℕ) (tilt : ℝ) {α t : ℝ}
    (hα : -1 < α) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => ∫ x in Ioi (0 : ℝ), x ^ k * deformedLaguerreWeight α tilt u x)
      (tilt * ∫ x in Ioi (0 : ℝ), x ^ k * deformedLaguerreWeight α (tilt - 1) t x) t := by
  have h := hasDerivAt_laguerreComplexMoment_shift k tilt (α := (α : ℂ))
    (by rwa [Complex.ofReal_re]) ht
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  simp only [Function.comp_def, laguerreComplexMoment_ofReal, Complex.reCLM_apply,
    Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  simpa only [deformedLaguerreWeight, mul_assoc] using hre

private theorem deformedLaguerrePairing_eq_sum {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (P Q : ℝ[X]) :
    deformedLaguerrePairing α tilt t P Q =
      ∑ i ∈ Finset.range ((P * Q).natDegree + 1),
        (P * Q).coeff i * ∫ x in Ioi (0 : ℝ), x ^ i * deformedLaguerreWeight α tilt t x := by
  unfold deformedLaguerrePairing
  simp_rw [← Polynomial.eval_mul, Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun i _ =>
      (integrableOn_deformedLaguerreWeight_monomial i hα ht).const_mul _

/-- With the polynomials fixed, their pairing differentiates by lowering the
tilt. This identity supplies the derivatives of the Gram entries. -/
theorem hasDerivAt_deformedLaguerrePairing_shift (P Q : ℝ[X]) (tilt : ℝ) {α t : ℝ}
    (hα : -1 < α) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => deformedLaguerrePairing α tilt u P Q)
      (tilt * deformedLaguerrePairing α (tilt - 1) t P Q) t := by
  have h := HasDerivAt.fun_sum (u := Finset.range ((P * Q).natDegree + 1))
    (fun i _ => (hasDerivAt_deformedLaguerreMoment_shift i tilt hα ht).const_mul ((P * Q).coeff i))
  have hnear : (fun u : ℝ => deformedLaguerrePairing α tilt u P Q) =ᶠ[𝓝 t]
      fun u => ∑ i ∈ Finset.range ((P * Q).natDegree + 1),
        (P * Q).coeff i * ∫ x in Ioi (0 : ℝ), x ^ i * deformedLaguerreWeight α tilt u x := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact deformedLaguerrePairing_eq_sum hα hu P Q
  convert h.congr_of_eventuallyEq hnear using 1
  rw [deformedLaguerrePairing_eq_sum hα ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem hasDerivAt_deformedLaguerreHankel_of_orthogonal {N : ℕ} {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (P : Fin N → ℝ[X])
    (hDegree : ∀ i, (P i).natDegree = i.val) (hMonic : ∀ i, (P i).Monic)
    (hOrth : ∀ i j, i ≠ j → deformedLaguerrePairing α tilt t (P i) (P j) = 0)
    (hNorm : ∀ i, deformedLaguerrePairing α tilt t (P i) (P i) ≠ 0) :
    HasDerivAt (deformedLaguerreHankel N α tilt)
      (deformedLaguerreHankel N α tilt t *
        ∑ i, (tilt * deformedLaguerrePairing α (tilt - 1) t (P i) (P i)) /
          deformedLaguerrePairing α tilt t (P i) (P i)) t := by
  let A (u : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of (fun i j => deformedLaguerrePairing α tilt u (P i) (P j))
  let B : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of (fun i j => tilt * deformedLaguerrePairing α (tilt - 1) t (P i) (P j))
  let d : Fin N → ℝ := fun i => deformedLaguerrePairing α tilt t (P i) (P i)
  have hdiag : A t = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [A, d]
    · simp [A, Matrix.diagonal_apply_ne _ hij, hOrth i j hij]
  have hA (i j : Fin N) : HasDerivAt (fun u => A u i j) (B i j) t :=
    hasDerivAt_deformedLaguerrePairing_shift (P i) (P j) tilt hα ht
  have hd := hasDerivAt_det_of_diagonal hA hdiag hNorm
  have hnear : deformedLaguerreHankel N α tilt =ᶠ[𝓝 t] fun u => (A u).det := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact deformedLaguerreHankel_eq_det_pairing N hα hu P hDegree hMonic
  have hvalue : deformedLaguerreHankel N α tilt t = ∏ i, d i := by
    rw [hnear.eq_of_nhds, hdiag, Matrix.det_diagonal]
  simpa only [hvalue, B, Matrix.of_apply, d] using hd.congr_of_eventuallyEq hnear

/-- The residue (R_n) in Chen–McKay (224), written as the lowered-tilt
Gram entry divided by its positive norm. -/
def deformedLaguerreR {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) (n : ℕ) : ℝ :=
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht n
  tilt * deformedLaguerrePairing α (tilt - 1) t P P / deformedLaguerreNorm (tilt := tilt) hα ht n

theorem hasDerivAt_deformedLaguerreHankel_sum_R (N : ℕ) {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) :
    HasDerivAt (deformedLaguerreHankel N α tilt)
      (deformedLaguerreHankel N α tilt t *
        ∑ i : Fin N, deformedLaguerreR (tilt := tilt) hα ht i.val) t := by
  let P (i : Fin N) := deformedLaguerrePolynomial (tilt := tilt) hα ht i.val
  exact hasDerivAt_deformedLaguerreHankel_of_orthogonal hα ht P
    (fun i => (deformedLaguerrePolynomial_monic_natDegree hα ht i.val).2)
    (fun i => (deformedLaguerrePolynomial_monic_natDegree hα ht i.val).1)
    (fun i j hij => deformedLaguerrePolynomial_orthogonal hα ht (Fin.val_injective.ne hij))
    (fun i => (deformedLaguerreNorm_pos hα ht i.val).ne')

/-- The log-norm sum (238) in the positive deformation variable. -/
theorem deformedLaguerreSigma_eq_sum_R (N : ℕ) {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    deformedLaguerreSigma N α tilt t = t * ∑ i : Fin N, deformedLaguerreR (tilt := tilt) hα ht i.val := by
  have hne := (deformedLaguerreHankel_pos (tilt := tilt) N hα ht).ne'
  unfold deformedLaguerreSigma
  rw [((hasDerivAt_deformedLaguerreHankel_sum_R N hα ht).log hne).deriv,
    mul_div_cancel_left₀ _ hne]

/-- The recurrence coefficient at rank (n+1), expressed through
three adjacent Hankel determinants as in (242). -/
def deformedLaguerreBeta (n : ℕ) (α tilt t : ℝ) : ℝ :=
  deformedLaguerreHankel (n + 2) α tilt t * deformedLaguerreHankel n α tilt t /
    deformedLaguerreHankel (n + 1) α tilt t ^ 2

theorem deformedLaguerreBeta_eq_norm_ratio (n : ℕ) {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    deformedLaguerreBeta n α tilt t =
      deformedLaguerreNorm (tilt := tilt) hα ht (n + 1) / deformedLaguerreNorm (tilt := tilt) hα ht n := by
  let d := deformedLaguerreNorm (tilt := tilt) hα ht
  have hProd (m : ℕ) : deformedLaguerreHankel (m + 1) α tilt t =
      deformedLaguerreHankel m α tilt t * d m := by
    rw [deformedLaguerreHankel_eq_prod_norm (m + 1) hα ht, deformedLaguerreHankel_eq_prod_norm m hα ht,
      Fin.prod_univ_castSucc]
    rfl
  unfold deformedLaguerreBeta
  change _ = d (n + 1) / d n
  rw [hProd (n + 1), hProd n]
  field_simp [(deformedLaguerreHankel_pos (tilt := tilt) n hα ht).ne',
    (show d n ≠ 0 from (deformedLaguerreNorm_pos (tilt := tilt) hα ht n).ne')]

/-- The recurrence-coefficient derivative (245), via the determinant
ratio and telescoping of the log-norm sums. -/
theorem hasDerivAt_deformedLaguerreBeta (n : ℕ) {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    HasDerivAt (deformedLaguerreBeta n α tilt)
      (deformedLaguerreBeta n α tilt t *
        (deformedLaguerreR (tilt := tilt) hα ht (n + 1) - deformedLaguerreR (tilt := tilt) hα ht n)) t := by
  let D (m : ℕ) := deformedLaguerreHankel m α tilt
  let R := deformedLaguerreR (tilt := tilt) hα ht
  let S (m : ℕ) := ∑ i : Fin m, R i.val
  have hD (m : ℕ) : HasDerivAt (D m) (D m t * S m) t :=
    hasDerivAt_deformedLaguerreHankel_sum_R m hα ht
  have hne : D (n + 1) t ≠ 0 := (deformedLaguerreHankel_pos (tilt := tilt) (n + 1) hα ht).ne'
  have hS (m : ℕ) : S (m + 1) = S m + R m := Fin.sum_univ_castSucc (fun i : Fin (m + 1) => R i.val)
  have hd := ((hD (n + 2)).mul (hD n)).div ((hD (n + 1)).pow 2) (pow_ne_zero 2 hne)
  convert hd using 1
  · rfl
  · change D (n + 2) t * D n t / D (n + 1) t ^ 2 * (R (n + 1) - R n) = _
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [hS (n + 1), hS n]
    field_simp [hne]
    ring

end

end DistinguishedPainleve
