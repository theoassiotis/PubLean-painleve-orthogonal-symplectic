import DistinguishedPainleve.Section2LaguerreNormEvolution
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Parameter dependence of the monic coefficients in Chen–McKay (241)
and (243), using Cramer's rule on the actual moment matrices. -/

open Filter MeasureTheory Set Polynomial
open scoped BigOperators Matrix Topology

namespace DistinguishedPainleve

noncomputable section

/-- The degree-`n` monic polynomial as a function of the deformation
parameter, used only on the open positive axis. -/
def deformedLaguerrePolynomialAt {α : ℝ} (hα : -1 < α) (tilt : ℝ) (n : ℕ) (t : ℝ) : ℝ[X] :=
  if ht : 0 < t then deformedLaguerrePolynomial (tilt := tilt) hα ht n else 0

private def deformedLaguerreRealMoment (k : ℕ) (α tilt t : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x ^ k * deformedLaguerreWeight α tilt t x

private def deformedLaguerreMomentMatrix (n : ℕ) (α tilt t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => deformedLaguerreRealMoment (i.val + j.val) α tilt t

private theorem det_deformedLaguerreMomentMatrix (n : ℕ) (α tilt t : ℝ) :
    (deformedLaguerreMomentMatrix n α tilt t).det = deformedLaguerreHankel n α tilt t := by
  simp only [deformedLaguerreMomentMatrix, deformedLaguerreHankel, deformedLaguerreRealMoment,
    deformedLaguerreWeight, mul_assoc]

private theorem polynomial_eval_eq_fin_sum_of_degree_le {n : ℕ} {P : ℝ[X]}
    (hP : P.natDegree = n) (hm : P.Monic) (x : ℝ) :
    P.eval x = (∑ j : Fin n, P.coeff j.val * x ^ j.val) + x ^ n := by
  have h : P.eval x = ∑ j : Fin (n + 1), P.coeff j.val * x ^ j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => P.coeff j * x ^ j)]
    exact Polynomial.eval_eq_sum_range' (hP.trans_lt (Nat.lt_succ_self n)) x
  have hcoeff : P.coeff n = 1 := by rw [← hP]; exact hm
  rw [h, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, hcoeff, one_mul]

private theorem moment_matrix_mulVec_coefficients {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (n : ℕ)
    (hOrth : ∀ (i : Fin n),
      deformedLaguerrePairing α tilt t (deformedLaguerrePolynomial (tilt := tilt) hα ht n)
        (X ^ i.val) = 0) :
    let P := deformedLaguerrePolynomial (tilt := tilt) hα ht n
    (deformedLaguerreMomentMatrix n α tilt t) *ᵥ (fun j => P.coeff j.val) =
      fun i => -deformedLaguerreRealMoment (i.val + n) α tilt t := by
  dsimp only
  funext i
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht n
  have hP := deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα ht n
  have h0 := hOrth i
  change deformedLaguerrePairing α tilt t P (X ^ i.val) = _ at h0
  unfold deformedLaguerrePairing at h0
  have hI (j : Fin n) :=
    (integrableOn_deformedLaguerreWeight_monomial (i.val + j.val) (tilt := tilt) hα ht).const_mul
      (P.coeff j.val)
  have hExp (x : ℝ) : P.eval x * (X ^ i.val : ℝ[X]).eval x * deformedLaguerreWeight α tilt t x =
      (∑ j : Fin n, (P.coeff j.val) * (x ^ (i.val + j.val) * deformedLaguerreWeight α tilt t x)) +
        x ^ (i.val + n) * deformedLaguerreWeight α tilt t x := by
    rw [polynomial_eval_eq_fin_sum_of_degree_le hP.2 hP.1, Polynomial.eval_pow, Polynomial.eval_X,
      add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [pow_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  simp_rw [hExp] at h0
  rw [integral_add (integrable_finsetSum _ fun j _ => hI j)
    (integrableOn_deformedLaguerreWeight_monomial (i.val + n) hα ht),
    integral_finsetSum _ (fun j _ => hI j)] at h0
  simp only [integral_const_mul] at h0
  simp only [Matrix.mulVec, dotProduct, deformedLaguerreMomentMatrix, Matrix.of_apply,
    deformedLaguerreRealMoment]
  change (∑ j : Fin n, (∫ x in Ioi (0 : ℝ), x ^ (i.val + j.val) *
    deformedLaguerreWeight α tilt t x) * P.coeff j.val) = _
  have heq : (∑ j : Fin n, (∫ x in Ioi (0 : ℝ), x ^ (i.val + j.val) *
    deformedLaguerreWeight α tilt t x) * P.coeff j.val) =
      ∑ j : Fin n, P.coeff j.val * (∫ x in Ioi (0 : ℝ), x ^ (i.val + j.val) *
        deformedLaguerreWeight α tilt t x) :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [heq]
  linarith

private theorem coefficient_eq_cramer {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (n : ℕ) (i : Fin n)
    (hOrth : ∀ j : Fin n,
      deformedLaguerrePairing α tilt t (deformedLaguerrePolynomial (tilt := tilt) hα ht n)
        (X ^ j.val) = 0) :
    (deformedLaguerrePolynomial (tilt := tilt) hα ht n).coeff i.val =
      ((deformedLaguerreMomentMatrix n α tilt t).updateCol i
        (fun j => -deformedLaguerreRealMoment (j.val + n) α tilt t)).det /
        deformedLaguerreHankel n α tilt t := by
  let A := deformedLaguerreMomentMatrix n α tilt t
  let v : Fin n → ℝ := fun j => (deformedLaguerrePolynomial (tilt := tilt) hα ht n).coeff j.val
  let b : Fin n → ℝ := fun j => -deformedLaguerreRealMoment (j.val + n) α tilt t
  have hsys : A *ᵥ v = b := moment_matrix_mulVec_coefficients hα ht n hOrth
  have hC : (A.updateCol i b).det = A.det * v i := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, ← hsys,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
  change v i = (A.updateCol i b).det / deformedLaguerreHankel n α tilt t
  rw [hC, det_deformedLaguerreMomentMatrix, mul_div_cancel_left₀ _
    (deformedLaguerreHankel_pos (tilt := tilt) n hα ht).ne']

/-- Each non-leading coefficient is differentiable in the positive
deformation parameter. Cramer's denominator is the positive determinant. -/
theorem differentiableAt_deformedLaguerrePolynomial_coeff {α tilt t : ℝ} (hα : -1 < α)
    (ht : 0 < t) (n : ℕ) (i : Fin n) :
    DifferentiableAt ℝ (fun u => (deformedLaguerrePolynomialAt hα tilt n u).coeff i.val) t := by
  let A (u : ℝ) := deformedLaguerreMomentMatrix n α tilt u
  let b (u : ℝ) (j : Fin n) := -deformedLaguerreRealMoment (j.val + n) α tilt u
  have hnear : (fun u => (deformedLaguerrePolynomialAt hα tilt n u).coeff i.val) =ᶠ[𝓝 t]
      fun u => ((A u).updateCol i (b u)).det / deformedLaguerreHankel n α tilt u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu' : 0 < u := hu
    simpa only [deformedLaguerrePolynomialAt, dite_true, hu'] using
      coefficient_eq_cramer (tilt := tilt) hα hu' n i (fun j =>
        deformedLaguerrePolynomial_orthogonal_of_natDegree_lt hα hu' n
          (X ^ j.val) (by simp))
  have hMom (k : ℕ) : DifferentiableAt ℝ (deformedLaguerreRealMoment k α tilt) t :=
    (hasDerivAt_deformedLaguerreMoment_shift k tilt hα ht).differentiableAt
  have hE (j k : Fin n) : DifferentiableAt ℝ (fun u => (A u).updateCol i (b u) j k) t := by
    by_cases hk : k = i
    · subst k
      simp only [Matrix.updateCol_self, b]
      change DifferentiableAt ℝ (-deformedLaguerreRealMoment (j.val + n) α tilt) t
      exact (hMom (j.val + n)).neg
    · simpa only [Matrix.updateCol_ne hk, A, deformedLaguerreMomentMatrix, Matrix.of_apply] using
        hMom (j.val + k.val)
  have hNum : DifferentiableAt ℝ (fun u => ((A u).updateCol i (b u)).det) t := by
    simp only [Matrix.det_apply']
    exact (HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd fun j _ => (hE (σ j) j).hasDerivAt).const_mul
        ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ)).differentiableAt
  exact (hNum.div (hasDerivAt_deformedLaguerreHankel_sum_R n hα ht).differentiableAt
    (deformedLaguerreHankel_pos (tilt := tilt) n hα ht).ne').congr_of_eventuallyEq hnear

private theorem pairing_comm (α tilt t : ℝ) (P Q : ℝ[X]) :
    deformedLaguerrePairing α tilt t P Q = deformedLaguerrePairing α tilt t Q P := by
  unfold deformedLaguerrePairing
  simp only [mul_comm (P.eval _) (Q.eval _)]

private theorem deformedLaguerrePairing_eq_coeffFinSum {α tilt t : ℝ} {m : ℕ}
    (hα : -1 < α) (ht : 0 < t) {P : ℝ[X]} (hP : P.natDegree < m) (Q : ℝ[X]) :
    deformedLaguerrePairing α tilt t P Q =
      ∑ i : Fin m, P.coeff i.val * deformedLaguerrePairing α tilt t (X ^ i.val) Q := by
  have he (x : ℝ) : P.eval x = ∑ i : Fin m, P.coeff i.val * x ^ i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => P.coeff i * x ^ i)]
    exact Polynomial.eval_eq_sum_range' hP x
  unfold deformedLaguerrePairing
  simp_rw [he, Finset.sum_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [integral_finsetSum]
  · simp only [mul_assoc, integral_const_mul]
  · intro i _
    have hI := (integrableOn_deformedLaguerrePairing (tilt := tilt) hα ht (X ^ i.val) Q).const_mul
      (P.coeff i.val)
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, mul_assoc] using hI

/-- Pairing a polynomial of degree at most `n` with the monic polynomial
of degree `n` selects its leading coefficient times the squared norm. -/
theorem deformedLaguerrePairing_eq_coeff_mul_norm {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (n : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ n) :
    deformedLaguerrePairing α tilt t P (deformedLaguerrePolynomial (tilt := tilt) hα ht n) =
      P.coeff n * deformedLaguerreNorm (tilt := tilt) hα ht n := by
  let Q := deformedLaguerrePolynomial (tilt := tilt) hα ht n
  have hQ := deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα ht n
  have hreduce (U : ℝ[X]) (hU : U.natDegree ≤ n) :
      deformedLaguerrePairing α tilt t U Q = U.coeff n *
        deformedLaguerrePairing α tilt t (X ^ n) Q := by
    rw [deformedLaguerrePairing_eq_coeffFinSum (m := n + 1) hα ht
      (hU.trans_lt (Nat.lt_succ_self n)) Q, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Finset.sum_eq_zero, zero_add]
    intro i _
    rw [pairing_comm α tilt t (X ^ i.val) Q]
    have h := deformedLaguerrePolynomial_orthogonal_of_natDegree_lt (tilt := tilt) hα ht n
      (X ^ i.val) (by simpa using i.isLt)
    change deformedLaguerrePairing α tilt t Q (X ^ i.val) = 0 at h
    rw [h, mul_zero]
  have hLead : Q.coeff n = 1 := by
    have hdeg : Q.natDegree = n := hQ.2
    rw [← hdeg]
    exact hQ.1
  have hNorm : deformedLaguerreNorm (tilt := tilt) hα ht n =
      deformedLaguerrePairing α tilt t (X ^ n) Q := by
    change deformedLaguerrePairing α tilt t Q Q = _
    rw [hreduce Q hQ.2.le, hLead, one_mul]
  rw [hNorm]
  exact hreduce P hP

/-- The derivative of the subleading coefficient in Chen–McKay (243).
Only one term survives differentiation against the fixed adjacent
polynomial, by orthogonality and the constant leading coefficient. -/
theorem hasDerivAt_deformedLaguerreSubleadingCoeff (n : ℕ) {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) :
    let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
    HasDerivAt (fun u => (deformedLaguerrePolynomialAt hα tilt (n + 1) u).coeff n)
      (-(tilt * deformedLaguerrePairing α (tilt - 1) t (P (n + 1)) (P n) /
        deformedLaguerreNorm (tilt := tilt) hα ht n)) t := by
  let Q := deformedLaguerrePolynomial (tilt := tilt) hα ht n
  let P (u : ℝ) := deformedLaguerrePolynomialAt hα tilt (n + 1) u
  let c (i : Fin (n + 2)) (u : ℝ) := (P u).coeff i.val
  let a (i : Fin (n + 2)) (u : ℝ) := deformedLaguerrePairing α tilt u (X ^ i.val) Q
  let b (i : Fin (n + 2)) := tilt * deformedLaguerrePairing α (tilt - 1) t (X ^ i.val) Q
  let mid : Fin (n + 2) := ⟨n, by omega⟩
  let top : Fin (n + 2) := Fin.last (n + 1)
  have hP (u : ℝ) (hu : 0 < u) :
      P u = deformedLaguerrePolynomial (tilt := tilt) hα hu (n + 1) := by
    simp [P, deformedLaguerrePolynomialAt, hu]
  have hdeg (u : ℝ) (hu : 0 < u) : (P u).natDegree = n + 1 := by
    rw [hP u hu]
    exact (deformedLaguerrePolynomial_monic_natDegree hα hu (n + 1)).2
  have hQdeg : Q.natDegree = n :=
    (deformedLaguerrePolynomial_monic_natDegree hα ht n).2
  have hTop : c top =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    change (P u).coeff (n + 1) = 1
    rw [← hdeg u hu, hP u hu]
    exact (deformedLaguerrePolynomial_monic_natDegree hα hu (n + 1)).1
  have hc (i : Fin (n + 2)) : DifferentiableAt ℝ (c i) t := by
    by_cases hi : i = top
    · subst i
      exact (differentiableAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hTop
    · have hi' : i.val < n + 1 := by
        have hv : i.val ≠ n + 1 := fun h => hi (Fin.ext h)
        omega
      exact differentiableAt_deformedLaguerrePolynomial_coeff (tilt := tilt) hα ht (n + 1) ⟨i.val, hi'⟩
  have ha (i : Fin (n + 2)) : HasDerivAt (a i) (b i) t :=
    hasDerivAt_deformedLaguerrePairing_shift (X ^ i.val) Q tilt hα ht
  have hNear : (fun u => ∑ i : Fin (n + 2), c i u * a i u) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    change (∑ i : Fin (n + 2), (P u).coeff i.val *
      deformedLaguerrePairing α tilt u (X ^ i.val) Q) = 0
    rw [← deformedLaguerrePairing_eq_coeffFinSum hα hu ((hdeg u hu).trans_lt (by omega)) Q,
      hP u hu]
    exact deformedLaguerrePolynomial_orthogonal_of_natDegree_lt hα hu (n + 1) Q (by omega)
  have hDer := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 2)))) fun i _ =>
    ((hc i).hasDerivAt.mul (ha i))
  have hZero : (∑ i : Fin (n + 2), (deriv (c i) t * a i t + c i t * b i)) = 0 :=
    (hDer.congr_of_eventuallyEq hNear.symm).unique (hasDerivAt_const t 0)
  rw [Finset.sum_add_distrib] at hZero
  have hsmall {i : Fin (n + 2)} (hi : i.val < n) : a i t = 0 := by
    unfold a
    rw [pairing_comm]
    exact deformedLaguerrePolynomial_orthogonal_of_natDegree_lt hα ht n (X ^ i.val)
      (by simpa using hi)
  have hsumDer : (∑ i : Fin (n + 2), deriv (c i) t * a i t) = deriv (c mid) t * a mid t := by
    apply Finset.sum_eq_single mid
    · intro i _ hi
      by_cases htop : i = top
      · subst i
        rw [hTop.deriv_eq, deriv_const, zero_mul]
      · have hv₀ : i.val ≠ n := fun h => hi (Fin.ext h)
        have hv₁ : i.val ≠ n + 1 := fun h => htop (Fin.ext h)
        rw [hsmall (by omega), mul_zero]
    · simp
  have hn : a mid t = deformedLaguerreNorm (tilt := tilt) hα ht n := by
    change deformedLaguerrePairing α tilt t (X ^ n) Q = _
    simpa only [Polynomial.coeff_X_pow_self, one_mul] using
      deformedLaguerrePairing_eq_coeff_mul_norm (tilt := tilt) hα ht n (X ^ n) (by simp)
  have hSum : (∑ i : Fin (n + 2), c i t * b i) =
      tilt * deformedLaguerrePairing α (tilt - 1) t (P t) Q := by
    rw [deformedLaguerrePairing_eq_coeffFinSum (m := n + 2) hα ht ((hdeg t ht).trans_lt (by omega)) Q,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [c, b]
    ring
  rw [hsumDer, hn, hSum, hP t ht] at hZero
  have hi : deriv (c mid) t =
      -(tilt * deformedLaguerrePairing α (tilt - 1) t
        (deformedLaguerrePolynomial (tilt := tilt) hα ht (n + 1)) Q /
        deformedLaguerreNorm (tilt := tilt) hα ht n) := by
    rw [← neg_div, eq_div_iff (deformedLaguerreNorm_pos (tilt := tilt) hα ht n).ne']
    linarith
  change HasDerivAt (c mid) _ t
  rw [← hi]
  exact (hc mid).hasDerivAt

/-- The subleading coefficient is the negative sum of the diagonal
recurrence coefficients, as used in (241). -/
theorem deformedLaguerreSubleadingCoeff_eq_neg_sum_alpha (n : ℕ) {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) :
    (deformedLaguerrePolynomial (tilt := tilt) hα ht (n + 1)).coeff n =
      -(∑ i : Fin (n + 1), deformedLaguerreRecurrenceAlpha (tilt := tilt) hα ht i.val) := by
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
  let A := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα ht
  have hM (i : ℕ) := deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα ht i
  have h₀ : P 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hM 0).1 (hM 0).2
  have hA₀ : A 0 = deformedLaguerrePairing α tilt t (P 0) X /
      deformedLaguerreNorm (tilt := tilt) hα ht 0 := by
    change deformedLaguerrePairing α tilt t (X * P 0) (P 0) / _ = _
    rw [h₀, mul_one, pairing_comm]
  have hBase : (P 1).coeff 0 = -A 0 := by
    have h := deformedLaguerrePolynomial_gramSchmidt (tilt := tilt) hα ht 1
    change P 1 = X ^ 1 - ∑ j ∈ Finset.range 1,
      (deformedLaguerrePairing α tilt t (P j) (X ^ (1 : ℕ)) /
        deformedLaguerreNorm (tilt := tilt) hα ht j) • P j at h
    simp only [pow_one, Finset.sum_range_one, ← hA₀] at h
    rw [h, h₀, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_smul]
    simp
  have hStep (m : ℕ) : (P (m + 2)).coeff (m + 1) + A (m + 1) =
      (P (m + 1)).coeff m := by
    have h := congrArg (fun p : ℝ[X] => p.coeff (m + 1))
      (deformedLaguerrePolynomial_recurrence (tilt := tilt) hα ht m)
    have hLead : (P (m + 1)).coeff (m + 1) = 1 := by
      have hh := (hM (m + 1)).1
      change (P (m + 1)).coeff (P (m + 1)).natDegree = 1 at hh
      rwa [show (P (m + 1)).natDegree = m + 1 from (hM (m + 1)).2] at hh
    have hSmall : (P m).coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hM m).2.trans_lt (Nat.lt_succ_self m))
    change (X * P (m + 1)).coeff (m + 1) =
      (P (m + 2) + A (m + 1) • P (m + 1) +
        (deformedLaguerreNorm (tilt := tilt) hα ht (m + 1) /
          deformedLaguerreNorm (tilt := tilt) hα ht m) • P m).coeff (m + 1) at h
    simpa only [Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_smul, hLead, hSmall,
      smul_eq_mul, mul_one, mul_zero, add_zero] using h.symm
  change (P (n + 1)).coeff n = -(∑ i : Fin (n + 1), A i.val)
  induction n with
  | zero =>
    change (P 1).coeff 0 = -(∑ i : Fin 1, A i.val)
    simpa using hBase
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith [hStep n, ih]

end

end DistinguishedPainleve
