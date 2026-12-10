module

public import SymplecticOrthogonal.BesselLaplaceRightDerivatives
public import SymplecticOrthogonal.LaguerreTodaDeterminant
public import InverseWishart.LaguerreJointDensity
import SymplecticOrthogonal.LaguerreTodaGram
import ExchangeableArrays.ShiftedHankel
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Complex.RealDeriv

/-! The finite singular Laguerre determinant identity for Proposition 4.2.

The two border indices have exponents zero and one. Retaining only index one
gives the center Hankel determinant at shape `a`. The other three bordered
minors are its derivative determinants at the same deformation time. -/

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The positive Laguerre monomial integral with the inverse deformation. -/
def laguerreTodaEntry (a : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-t * x⁻¹) * (x ^ k * InverseWishart.laguerreWeight a x)

/-- The unnormalized singular Laguerre Hankel determinant. -/
def laguerreTodaHankel (n : ℕ) (a t : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n => laguerreTodaEntry a (i.val + j.val) t).det

private theorem integrable_laguerreMonomial (a : ℝ) (ha : -1 < a) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * InverseWishart.laguerreWeight a x) (Ioi 0) := by
  have hγ : 0 < a + (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  apply (Real.GammaIntegral_convergent hγ).congr_fun ?_ measurableSet_Ioi
  intro x hx
  change Real.exp (-x) * x ^ (a + (k : ℝ) + 1 - 1) =
    x ^ k * (x ^ a * Real.exp (-x))
  rw [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]
  ring

/-- The singular Laguerre moment determinant is positive at nonnegative time. -/
theorem laguerreTodaHankel_pos (n : ℕ) {a t : ℝ} (ha : -1 < a) (ht : 0 ≤ t) :
    0 < laguerreTodaHankel n a t := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let w (x : ℝ) := Real.exp (-t * x⁻¹) * InverseWishart.laguerreWeight a x
  have hpos : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hw : ∀ᵐ x ∂μ, 0 < w x := by
    filter_upwards [hpos] with x hx
    exact mul_pos (Real.exp_pos _) (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))
  have hI (i j : Fin n) : IntegrableOn (fun x => x ^ (i.val + j.val) * w x) (Ioi 0) := by
    apply (integrable_exp_neg_mul_weight (p := fun x : ℝ => x⁻¹) measurable_id.inv
      (hpos.mono fun _ hx => inv_nonneg.mpr hx.le)
      (integrable_laguerreMonomial a ha (i.val + j.val)) ht).congr
    exact ae_of_all _ fun x => by dsimp only [w]; ring
  have hMat : (Matrix.of fun i j : Fin n => laguerreTodaEntry a (i.val + j.val) t) =
      positiveMonomialGram n w := by
    ext i j
    change laguerreTodaEntry a (i.val + j.val) t = _
    unfold laguerreTodaEntry positiveMonomialGram
    simp only [Matrix.of_apply]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [w]; ring
  rw [laguerreTodaHankel, hMat]
  exact positiveMonomialGram_det_pos hw hI

private theorem hasDerivAt_laguerreTodaEntry_succ (a : ℝ) (ha : -1 < a) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (laguerreTodaEntry a (k + 1)) (-laguerreTodaEntry a k t) t := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let w (x : ℝ) := x ^ (k + 1) * InverseWishart.laguerreWeight a x
  let v (x : ℝ) := x ^ k * InverseWishart.laguerreWeight a x
  have hpos : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hD : (fun x : ℝ => -x⁻¹ * w x) =ᵐ[μ] (fun x => -v x) := by
    filter_upwards [hpos] with x hx
    dsimp only [w, v]
    rw [pow_succ]
    field_simp
  have hw : Integrable w μ := integrable_laguerreMonomial a ha _
  have hdw : Integrable (fun x : ℝ => -x⁻¹ * w x) μ :=
    (integrable_laguerreMonomial a ha k).neg.congr hD.symm
  have h := (hasDerivWithinAt_exp_neg_mul_weight_integral
    (p := fun x : ℝ => x⁻¹) measurable_id.inv
    (hpos.mono fun _ hx => inv_nonneg.mpr hx.le) hw hdw ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hInt : (∫ x, Real.exp (-t * x⁻¹) * (-x⁻¹ * w x) ∂μ) = -laguerreTodaEntry a k t := by
    rw [laguerreTodaEntry, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hD] with x hx
    change -x⁻¹ * w x = -v x at hx
    change Real.exp (-t * x⁻¹) * (-x⁻¹ * w x) = -(Real.exp (-t * x⁻¹) * v x)
    rw [hx, mul_neg]
  rw [hInt] at h
  exact h

private theorem laguerreTodaEntry_shape_add (a : ℝ) (j k : ℕ) (t : ℝ) :
    laguerreTodaEntry (a + (j : ℝ)) k t = laguerreTodaEntry a (j + k) t := by
  unfold laguerreTodaEntry
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change Real.exp (-t * x⁻¹) * (x ^ k * (x ^ (a + (j : ℝ)) * Real.exp (-x))) =
    Real.exp (-t * x⁻¹) * (x ^ (j + k) * (x ^ a * Real.exp (-x)))
  rw [Real.rpow_add hx, Real.rpow_natCast, pow_add]
  ring

private theorem hasDerivAt_det_sum_updateCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun u => A u i j) (B i j) t) :
    HasDerivAt (fun u => (A u).det) (∑ j, ((A t).updateCol j (fun i => B i j)).det) t := by
  let c := Complex.ofRealHom
  have hC (i j : ι) : HasDerivAt (fun u => (A u).map c i j) (B.map c i j) t :=
    (hA i j).ofReal_comp
  have h := ExchangeableArrays.hasDerivAt_matrix_det_of_entry_jets (fun u => (A u).map c)
    (B.map c) t hC
  have hTrace : (((A t).map c).adjugate * B.map c).trace =
      c (((A t).adjugate * B).trace) := by
    have hAdj : (A t).adjugate.map c = ((A t).map c).adjugate := c.map_adjugate (A t)
    rw [AddMonoidHom.map_trace, Matrix.map_mul, hAdj]
  have hRDet (u : ℝ) : Complex.reCLM (((A u).map c).det) = (A u).det := by
    have hDet : ((A u).map c).det = c ((A u).det) := (c.map_det (A u)).symm
    rw [hDet]
    exact Complex.ofReal_re _
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun u => Complex.reCLM (((A u).map c).det))
    (Complex.reCLM ((((A t).map c).adjugate * B.map c).trace)) t at hr
  rw [hTrace, show Complex.reCLM (c (((A t).adjugate * B).trace)) = ((A t).adjugate * B).trace
    from Complex.ofReal_re _, ExchangeableArrays.trace_adjugate_mul_eq_sum_det_updateCol] at hr
  simpa only [hRDet] using hr

private def borderExponent {n : ℕ} (i : Fin 2) (j : Fin (n + 1)) : ℕ :=
  Fin.cases i.val (fun j => j.val + 2) j

private theorem borderExponent_one {n : ℕ} (j : Fin (n + 1)) :
    borderExponent 1 j = j.val + 1 := by
  refine Fin.cases rfl (fun k => ?_) j
  rfl

private theorem borderExponent_zero_of_ne_zero {n : ℕ} (j : Fin (n + 1)) (h : j ≠ 0) :
    borderExponent 0 j = borderExponent 1 j := by
  revert h
  exact Fin.cases (by simp) (fun _ _ => rfl) j

private def laguerreBorderMatrix (n : ℕ) (a t : ℝ) (i j : Fin 2) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r s => laguerreTodaEntry a (borderExponent i r + borderExponent j s) t

private def laguerreBorderDet (n : ℕ) (a t : ℝ) (i j : Fin 2) : ℝ :=
  (laguerreBorderMatrix n a t i j).det

private theorem laguerreBorderDet_comm (n : ℕ) (a t : ℝ) (i j : Fin 2) :
    laguerreBorderDet n a t i j = laguerreBorderDet n a t j i := by
  have h : (laguerreBorderMatrix n a t i j).transpose = laguerreBorderMatrix n a t j i := by
    ext r s
    simp [laguerreBorderMatrix, add_comm]
  rw [laguerreBorderDet, ← det_transpose, h, laguerreBorderDet]

private theorem laguerreBorderDet_one_one (n : ℕ) (a t : ℝ) :
    laguerreBorderDet n (a - 2) t 1 1 = laguerreTodaHankel (n + 1) a t := by
  unfold laguerreBorderDet laguerreTodaHankel
  congr 1
  ext i j
  simp only [laguerreBorderMatrix, of_apply, borderExponent_one]
  have h := laguerreTodaEntry_shape_add (a - 2) 2 (i.val + j.val) t
  simp only [Nat.cast_ofNat, sub_add_cancel] at h
  rw [h]
  congr 1
  omega

private theorem hasDerivAt_laguerreBorderDet (n : ℕ) (a : ℝ) (ha : -1 < a) (i : Fin 2)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => laguerreBorderDet n a u i 1) (-laguerreBorderDet n a t i 0) t := by
  let A (u : ℝ) := laguerreBorderMatrix n a u i 1
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r s => -laguerreTodaEntry a (borderExponent i r + s.val) t
  have hA (r s : Fin (n + 1)) : HasDerivAt (fun u => A u r s) (B r s) t := by
    simpa only [A, B, laguerreBorderMatrix, of_apply, borderExponent_one, Nat.add_assoc] using
      hasDerivAt_laguerreTodaEntry_succ a ha (borderExponent i r + s.val) ht
  have h := hasDerivAt_det_sum_updateCol A B t hA
  have hcolumn (s : Fin (n + 1)) :
      ((A t).updateCol s (fun r => B r s)).det =
        if s = 0 then -laguerreBorderDet n a t i 0 else 0 := by
    rw [show (fun r => B r s) = (-1 : ℝ) •
        (fun r : Fin (n + 1) => laguerreTodaEntry a (borderExponent i r + s.val) t) from by
      funext r
      simp [B]]
    rw [det_updateCol_smul, neg_one_mul]
    by_cases hs : s = 0
    · subst s
      simp only [ite_true, neg_inj, laguerreBorderDet]
      congr 1
      ext r j
      by_cases hj : j = 0
      · subst j
        simp [A, laguerreBorderMatrix, borderExponent]
      · simp [A, laguerreBorderMatrix, hj, borderExponent_zero_of_ne_zero j hj]
    · let s' : Fin (n + 1) := ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
      have hspos : 0 < s.val := by
        by_contra! h
        exact hs (Fin.ext (by rw [Fin.val_zero]; omega))
      have hs' : s' ≠ s := by
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp only [s', Fin.val_mk] at hv
        omega
      have hc :
          (fun r : Fin (n + 1) => laguerreTodaEntry a (borderExponent i r + s.val) t) =
            fun r => A t r s' := by
        funext r
        simp only [A, laguerreBorderMatrix, of_apply, borderExponent_one, s']
        congr 1
        omega
      rw [ite_eq_right hs, hc, det_updateCol_eq_zero hs', neg_zero]
  simp_rw [hcolumn] at h
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, A, laguerreBorderDet] using h

private def fullBorderExponent {n : ℕ} : Fin 2 ⊕ Fin n → ℕ :=
  Sum.elim Fin.val (fun i => i.val + 2)

private def fullLaguerreBorderMatrix (n : ℕ) (a t : ℝ) :
    Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ :=
  Matrix.of fun i j => laguerreTodaEntry a (fullBorderExponent i + fullBorderExponent j) t

private theorem fullLaguerreBorderMatrix_det (n : ℕ) (a t : ℝ) :
    (fullLaguerreBorderMatrix n a t).det = laguerreTodaHankel (n + 2) a t := by
  let e : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  let H : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun i j => laguerreTodaEntry a (i.val + j.val) t
  have he (i : Fin 2 ⊕ Fin n) : (e i).val = fullBorderExponent i := by
    cases i <;> simp [e, fullBorderExponent, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hM : fullLaguerreBorderMatrix n a t = H.submatrix e e := by
    ext i j
    simp only [fullLaguerreBorderMatrix, H, Matrix.of_apply, Matrix.submatrix_apply, he]
  rw [hM, det_submatrix_equiv_self]
  rfl

private theorem fullLaguerreBorderMatrix_tail_det (n : ℕ) (a t : ℝ) :
    (fullLaguerreBorderMatrix n (a - 2) t).toBlocks₂₂.det =
      laguerreTodaHankel n (a + 2) t := by
  unfold laguerreTodaHankel
  congr 1
  ext i j
  change laguerreTodaEntry (a - 2) ((i.val + 2) + (j.val + 2)) t =
    laguerreTodaEntry (a + 2) (i.val + j.val) t
  rw [show a + 2 = (a - 2) + ((4 : ℕ) : ℝ) by norm_num; ring,
    laguerreTodaEntry_shape_add]
  congr 1
  omega

private theorem fullLaguerreBorderMatrix_borderMinor_det (n : ℕ) (a t : ℝ) (i j : Fin 2) :
    (borderedMinor (fullLaguerreBorderMatrix n a t) i j).det =
      laguerreBorderDet n a t i j := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  have hleft (k : Fin 1) : e (Sum.inl k) = 0 := by
    apply Fin.ext
    have hk := Fin.eq_zero k
    subst k
    rfl
  have hright (k : Fin n) : e (Sum.inr k) = k.succ := by
    apply Fin.ext
    simp [e, finSumFinEquiv_apply_right]
  have hExponent (k : Fin 2) (p : Fin 1 ⊕ Fin n) :
      fullBorderExponent (Sum.elim (fun _ : Fin 1 => Sum.inl k) Sum.inr p) =
        borderExponent k (e p) := by
    cases p
    · rw [hleft]
      rfl
    · rw [hright]
      rfl
  have hM : borderedMinor (fullLaguerreBorderMatrix n a t) i j =
      (laguerreBorderMatrix n a t i j).submatrix e e := by
    ext r s
    simp only [borderedMinor, fullLaguerreBorderMatrix, laguerreBorderMatrix,
      Matrix.submatrix_apply, Matrix.of_apply, hExponent]
  rw [hM, det_submatrix_equiv_self]
  rfl

private theorem deriv_laguerreTodaHankel (n : ℕ) {a t : ℝ} (ha : 1 < a) (ht : 0 < t) :
    deriv (laguerreTodaHankel (n + 1) a) t = -laguerreBorderDet n (a - 2) t 1 0 := by
  simpa only [laguerreBorderDet_one_one] using
    (hasDerivAt_laguerreBorderDet n (a - 2) (by linarith) 1 ht).deriv

private theorem iteratedDeriv_two_laguerreTodaHankel (n : ℕ) {a t : ℝ}
    (ha : 1 < a) (ht : 0 < t) :
    iteratedDeriv 2 (laguerreTodaHankel (n + 1) a) t = laguerreBorderDet n (a - 2) t 0 0 := by
  have hEq : deriv (laguerreTodaHankel (n + 1) a) =ᶠ[𝓝 t]
      (fun u => -laguerreBorderDet n (a - 2) u 0 1) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [deriv_laguerreTodaHankel n ha hu, laguerreBorderDet_comm n (a - 2) u 1 0]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hEq.deriv_eq]
  change deriv (-(fun u => laguerreBorderDet n (a - 2) u 0 1)) t = _
  simpa only [neg_neg] using ((hasDerivAt_laguerreBorderDet n (a - 2) (by linarith) 0 ht).neg).deriv

/-- The finite singular-Laguerre Toda identity at a common, unscaled time. -/
theorem laguerreTodaHankel_identity (n : ℕ) {a t : ℝ} (ha : 1 < a) (ht : 0 < t) :
    laguerreTodaHankel (n + 2) (a - 2) t * laguerreTodaHankel n (a + 2) t =
      iteratedDeriv 2 (laguerreTodaHankel (n + 1) a) t * laguerreTodaHankel (n + 1) a t -
        (deriv (laguerreTodaHankel (n + 1) a) t) ^ 2 := by
  let M := fullLaguerreBorderMatrix n (a - 2) t
  have hD : IsUnit M.toBlocks₂₂.det := by
    dsimp only [M]
    rw [fullLaguerreBorderMatrix_tail_det, isUnit_iff_ne_zero]
    exact (laguerreTodaHankel_pos n (by linarith) ht.le).ne'
  have h := det_mul_det_tail_eq_borderMinors M hD
  dsimp only [M] at h
  rw [fullLaguerreBorderMatrix_det, fullLaguerreBorderMatrix_tail_det] at h
  simp only [fullLaguerreBorderMatrix_borderMinor_det, laguerreBorderDet_one_one] at h
  rw [laguerreBorderDet_comm n (a - 2) t 0 1] at h
  rw [iteratedDeriv_two_laguerreTodaHankel n ha ht, deriv_laguerreTodaHankel n ha ht, neg_sq, pow_two]
  exact h

private def laguerreFactorialProduct (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (j.factorial : ℝ)

private def laguerreGammaProduct (n : ℕ) (a : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, Real.Gamma ((j : ℝ) + a + 1)

private theorem laguerreNormProduct_eq (n : ℕ) (a : ℝ) :
    InverseWishart.laguerreNormProduct a n = laguerreFactorialProduct n * laguerreGammaProduct n a := by
  unfold InverseWishart.laguerreNormProduct laguerreFactorialProduct laguerreGammaProduct
  rw [Fin.prod_univ_eq_prod_range]
  simp only [InverseWishart.Draft.laguerreNormSq, Finset.prod_mul_distrib]

private theorem laguerreFactorialProduct_toda (n : ℕ) :
    laguerreFactorialProduct (n + 2) * laguerreFactorialProduct n =
      ((n : ℝ) + 1) * laguerreFactorialProduct (n + 1) ^ 2 := by
  have h (m : ℕ) : laguerreFactorialProduct (m + 1) =
      laguerreFactorialProduct m * (m.factorial : ℝ) := Finset.prod_range_succ _ m
  rw [h (n + 1), Nat.factorial_succ, Nat.cast_mul, h n, Nat.cast_succ]
  ring

private theorem laguerreGammaProduct_take_two (n : ℕ) (a : ℝ) :
    laguerreGammaProduct (n + 2) a =
      laguerreGammaProduct n (a + 2) * Real.Gamma (a + 2) * Real.Gamma (a + 1) := by
  unfold laguerreGammaProduct
  rw [Finset.prod_range_succ' (fun j => Real.Gamma ((j : ℝ) + a + 1)) (n + 1),
    Finset.prod_range_succ' (fun j => Real.Gamma (((j + 1 : ℕ) : ℝ) + a + 1)) n]
  have hprod : (∏ j ∈ Finset.range n, Real.Gamma ((((j + 1 + 1 : ℕ)) : ℝ) + a + 1)) =
      ∏ j ∈ Finset.range n, Real.Gamma ((j : ℝ) + (a + 2) + 1) := by
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    congr 1
    ring
  rw [hprod]
  norm_num [show (1 : ℝ) + a + 1 = a + 2 by ring]

private theorem laguerreGammaProduct_toda (n : ℕ) {a : ℝ} (ha : 1 < a) :
    a ^ 2 * (a ^ 2 - 1) *
        (laguerreGammaProduct (n + 2) (a - 2) * laguerreGammaProduct n (a + 2)) =
      ((n : ℝ) + 1 + a) * laguerreGammaProduct (n + 1) a ^ 2 := by
  have hMinus : laguerreGammaProduct (n + 2) (a - 2) =
      laguerreGammaProduct n a * Real.Gamma a * Real.Gamma (a - 1) := by
    rw [laguerreGammaProduct_take_two, sub_add_cancel, show a - 2 + 1 = a - 1 by ring]
  have hLast (m : ℕ) :
      laguerreGammaProduct (m + 1) a = laguerreGammaProduct m a * Real.Gamma ((m : ℝ) + a + 1) :=
    Finset.prod_range_succ _ m
  have hγ0 : Real.Gamma a = (a - 1) * Real.Gamma (a - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one (show a - 1 ≠ 0 by linarith)
  have hγ2 : Real.Gamma (a + 2) = (a + 1) * Real.Gamma (a + 1) := by
    simpa only [show a + 1 + 1 = a + 2 by ring] using
      Real.Gamma_add_one (show a + 1 ≠ 0 by linarith)
  have hPair : Real.Gamma (a + 2) * Real.Gamma (a + 1) =
      a ^ 2 * (a ^ 2 - 1) * (Real.Gamma a * Real.Gamma (a - 1)) := by
    rw [hγ2, Real.Gamma_add_one (show a ≠ 0 by linarith), hγ0]
    ring
  have hLarge : Real.Gamma (((n + 1 : ℕ) : ℝ) + a + 1) =
      ((n : ℝ) + a + 1) * Real.Gamma ((n : ℝ) + a + 1) := by
    rw [show ((n + 1 : ℕ) : ℝ) + a + 1 = (n : ℝ) + a + 1 + 1 by push_cast; ring]
    exact Real.Gamma_add_one (show (n : ℝ) + a + 1 ≠ 0 by positivity)
  calc
    _ = laguerreGammaProduct n a *
        (laguerreGammaProduct n (a + 2) * Real.Gamma (a + 2) * Real.Gamma (a + 1)) := by
      rw [hMinus]
      calc
        _ = laguerreGammaProduct n a * laguerreGammaProduct n (a + 2) *
            (a ^ 2 * (a ^ 2 - 1) * (Real.Gamma a * Real.Gamma (a - 1))) := by ring
        _ = _ := by rw [← hPair]; ring
    _ = laguerreGammaProduct n a * laguerreGammaProduct (n + 2) a := by
      rw [laguerreGammaProduct_take_two]
    _ = _ := by rw [hLast (n + 1), hLarge, hLast n]; ring

/-- The exact zero-time normalization factor in the finite Toda identity. -/
theorem laguerreNormProduct_toda (n : ℕ) {a : ℝ} (ha : 1 < a) :
    a ^ 2 * (a ^ 2 - 1) *
      (InverseWishart.laguerreNormProduct (a - 2) (n + 2) *
        InverseWishart.laguerreNormProduct (a + 2) n) =
      ((n : ℝ) + 1) * ((n : ℝ) + 1 + a) * InverseWishart.laguerreNormProduct a (n + 1) ^ 2 := by
  simp only [laguerreNormProduct_eq]
  calc
    _ = (laguerreFactorialProduct (n + 2) * laguerreFactorialProduct n) *
        (a ^ 2 * (a ^ 2 - 1) *
          (laguerreGammaProduct (n + 2) (a - 2) * laguerreGammaProduct n (a + 2))) := by ring
    _ = _ := by rw [laguerreFactorialProduct_toda, laguerreGammaProduct_toda n ha]; ring

/-- The singular Laguerre Hankel ratio in the native hard-edge Laplace time. -/
def laguerreTodaLaplace (n : ℕ) (a t : ℝ) : ℝ :=
  laguerreTodaHankel n a (t / (n : ℝ)) / InverseWishart.laguerreNormProduct a n

private theorem iteratedDeriv_rescale_div (f : ℝ → ℝ) (r : ℕ) (c z t : ℝ) :
    iteratedDeriv r (fun u => f (c * u) / z) t =
      c ^ r * iteratedDeriv r f (c * t) / z := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
      rw [iteratedDeriv_succ, funext ih, deriv_div_const, deriv_const_mul_field,
        deriv_comp_mul_left, iteratedDeriv_succ, smul_eq_mul, pow_succ]
      ring

private theorem iteratedDeriv_laguerreTodaLaplace (n r : ℕ) (a t : ℝ) :
    iteratedDeriv r (laguerreTodaLaplace n a) t =
      ((n : ℝ)⁻¹) ^ r * iteratedDeriv r (laguerreTodaHankel n a) (t / (n : ℝ)) /
        InverseWishart.laguerreNormProduct a n := by
  have hEq (u : ℝ) : u / (n : ℝ) = (n : ℝ)⁻¹ * u := by rw [div_eq_mul_inv, mul_comm]
  change iteratedDeriv r (fun u => laguerreTodaHankel n a (u / (n : ℝ)) /
    InverseWishart.laguerreNormProduct a n) t = _
  simp only [hEq, iteratedDeriv_rescale_div]

/-- Finite Toda with the exact rank factors. The adjacent transforms are
evaluated at the same unscaled deformation time as the center. -/
theorem laguerreTodaLaplace_identity (n : ℕ) (hn : 0 < n) {a t : ℝ}
    (ha : 1 < a) (ht : 0 < t) :
    let m := ((n + 1 : ℕ) : ℝ)
    let L := laguerreTodaLaplace (n + 1) a
    laguerreTodaLaplace (n + 2) (a - 2) (t * ((n + 2 : ℕ) : ℝ) / m) *
      laguerreTodaLaplace n (a + 2) (t * (n : ℝ) / m) =
        a ^ 2 * (a ^ 2 - 1) * (m / (m + a)) *
          (iteratedDeriv 2 L t * L t - (deriv L t) ^ 2) := by
  dsimp only
  let m := ((n + 1 : ℕ) : ℝ)
  let Z := InverseWishart.laguerreNormProduct a (n + 1)
  let ZMinus := InverseWishart.laguerreNormProduct (a - 2) (n + 2)
  let ZPlus := InverseWishart.laguerreNormProduct (a + 2) n
  let H := laguerreTodaHankel (n + 1) a
  let F := laguerreTodaLaplace (n + 1) a
  let c := a ^ 2 * (a ^ 2 - 1)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm₀ : m ≠ 0 := hm.ne'
  have hma : m + a ≠ 0 := by linarith
  have hZ : Z ≠ 0 := (InverseWishart.laguerreNormProduct_pos (by linarith) _).ne'
  have hZMinus : ZMinus ≠ 0 := (InverseWishart.laguerreNormProduct_pos (by linarith) _).ne'
  have hZPlus : ZPlus ≠ 0 := (InverseWishart.laguerreNormProduct_pos (by linarith) _).ne'
  have hNorm : c * (ZMinus * ZPlus) = m * (m + a) * Z ^ 2 := by
    simpa only [c, ZMinus, ZPlus, Z, m, Nat.cast_add, Nat.cast_one] using laguerreNormProduct_toda n ha
  have hFactor : c * (m / (m + a)) / (m ^ 2 * Z ^ 2) = 1 / (ZMinus * ZPlus) := by
    rw [← mul_div_assoc, div_div]
    apply (div_eq_div_iff (mul_ne_zero hma (mul_ne_zero (pow_ne_zero _ hm₀) (pow_ne_zero _ hZ)))
      (mul_ne_zero hZMinus hZPlus)).mpr
    calc
      _ = m * (c * (ZMinus * ZPlus)) := by ring
      _ = _ := by rw [hNorm]; ring
  have hL₁ : deriv F t = m⁻¹ * deriv H (t / m) / Z := by
    simpa only [F, H, m, Z, iteratedDeriv_one, pow_one] using
      iteratedDeriv_laguerreTodaLaplace (n + 1) 1 a t
  have hL₂ : iteratedDeriv 2 F t = m⁻¹ ^ 2 * iteratedDeriv 2 H (t / m) / Z :=
    iteratedDeriv_laguerreTodaLaplace (n + 1) 2 a t
  have hCov :
      iteratedDeriv 2 F t * F t - (deriv F t) ^ 2 =
        (iteratedDeriv 2 H (t / m) * H (t / m) - (deriv H (t / m)) ^ 2) /
          (m ^ 2 * Z ^ 2) := by
    rw [hL₁, hL₂, show F t = H (t / m) / Z from rfl]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_pow]
    ring
  have hUnscale (j : ℝ) (hj : j ≠ 0) : t * j / m / j = t / m := by field_simp
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hn₂ : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  let P := laguerreTodaHankel (n + 2) (a - 2) (t / m) *
    laguerreTodaHankel n (a + 2) (t / m)
  have hDet : P = iteratedDeriv 2 H (t / m) * H (t / m) - (deriv H (t / m)) ^ 2 :=
    laguerreTodaHankel_identity n ha (div_pos ht hm)
  change laguerreTodaLaplace (n + 2) (a - 2) (t * ((n + 2 : ℕ) : ℝ) / m) *
    laguerreTodaLaplace n (a + 2) (t * (n : ℝ) / m) =
      c * (m / (m + a)) * (iteratedDeriv 2 F t * F t - (deriv F t) ^ 2)
  unfold laguerreTodaLaplace
  rw [hUnscale _ hn₂, hUnscale _ hn₀, div_mul_div_comm]
  change P / (ZMinus * ZPlus) = _
  rw [hCov, ← hDet, ← mul_div_assoc]
  calc
    _ = P * (1 / (ZMinus * ZPlus)) := by ring
    _ = _ := by rw [← hFactor]; ring

end SymplecticOrthogonal
