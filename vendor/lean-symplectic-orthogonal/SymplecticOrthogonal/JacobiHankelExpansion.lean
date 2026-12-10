import SymplecticOrthogonal.JacobiHankelMultinomial
import SymplecticOrthogonal.JacobiProjectionLaw
import InverseWishart.ReciprocalDensity
import Mathlib.LinearAlgebra.Vandermonde
import JointMoments.FiniteCharacteristicHankel

/-! The normalized mixed Jacobi determinant formula of Proposition 4.1.
The real-to-complex adapter uses the checked Andréief identity from Joint
Moments, with its mixed integrability premises discharged visibly below. -/

open Finset Filter Function MeasureTheory Set
open scoped ENNReal

namespace SymplecticOrthogonal

noncomputable section

private def JacobiAndreief : Prop :=
  ∀ (N : ℕ) (f g : Fin N → ℝ → ℝ),
    (∀ i j, Integrable (fun x => f i x * g j x) jacobiBaseMeasure) →
    (∫ x : Fin N → ℝ,
      Matrix.det (Matrix.of fun i j => f j (x i)) * Matrix.det (Matrix.of fun i j => g j (x i))
      ∂jacobiBoxMeasure N) =
      (N.factorial : ℝ) *
        Matrix.det (Matrix.of fun i j => ∫ x, f i x * g j x ∂jacobiBaseMeasure)

private theorem jacobiAndreief_of_complex
    (hC : ∀ (N : ℕ) (f g : Fin N → ℝ → ℂ),
      (∀ i j, Integrable (fun x => f i x * g j x) jacobiBaseMeasure) →
      (∫ x : Fin N → ℝ,
        Matrix.det (Matrix.of fun i j => f j (x i)) * Matrix.det (Matrix.of fun i j => g j (x i))
        ∂jacobiBoxMeasure N) =
        (N.factorial : ℂ) *
          Matrix.det (Matrix.of fun i j => ∫ x, f i x * g j x ∂jacobiBaseMeasure)) : JacobiAndreief := by
  intro N f g hfg
  let fC (i : Fin N) (x : ℝ) : ℂ := f i x
  let gC (i : Fin N) (x : ℝ) : ℂ := g i x
  have hfgC (i j : Fin N) : Integrable (fun x => fC i x * gC j x) jacobiBaseMeasure := by
    exact ((hfg i j).ofReal (𝕜 := ℂ)).congr
      (Filter.Eventually.of_forall fun x => Complex.ofReal_mul (f i x) (g j x))
  have h := hC N fC gC hfgC
  have hM (A : Matrix (Fin N) (Fin N) ℝ) :
      Matrix.det (Matrix.of fun i j => (A i j : ℂ)) = (A.det : ℂ) :=
    (Complex.ofRealHom.map_det A).symm
  have hleft (x : Fin N → ℝ) :
      Matrix.det (Matrix.of fun i j => fC j (x i)) * Matrix.det (Matrix.of fun i j => gC j (x i)) =
        ((Matrix.det (Matrix.of fun i j => f j (x i)) * Matrix.det (Matrix.of fun i j => g j (x i)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (hM (Matrix.of (fun i j => f j (x i))))
      (hM (Matrix.of (fun i j => g j (x i))))
  have hentry (i j : Fin N) : (∫ x, fC i x * gC j x ∂jacobiBaseMeasure) =
      ((∫ x, f i x * g j x ∂jacobiBaseMeasure : ℝ) : ℂ) := by
    simp only [fC, gC, ← Complex.ofReal_mul, integral_complex_ofReal]
  simp_rw [hleft, integral_complex_ofReal, hentry] at h
  have hD := hM (Matrix.of (fun i j => ∫ x, f i x * g j x ∂jacobiBaseMeasure))
  simp only [Matrix.of_apply] at hD
  rw [hD] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using h


private theorem jacobiAndreief_from_portfolio : JacobiAndreief :=
  jacobiAndreief_of_complex (fun _ f g hfg =>
    JointMoments.complex_andreief jacobiBaseMeasure f g hfg)

private theorem ae_jacobiBoxMeasure (N : ℕ) :
    ∀ᵐ x ∂jacobiBoxMeasure N, ∀ j, x j ∈ Ioo (0 : ℝ) 1 := by
  change ∀ᵐ x ∂Measure.pi (fun _ : Fin N => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)), _
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  have hs : MeasurableSet (Set.univ.pi (fun _ : Fin N => Ioo (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx j
  exact hx j (Set.mem_univ j)

private def deformedJacobiWeight (a b t x : ℝ) : ℝ :=
  jacobiWeight a b x * Real.exp (-t / x)

private theorem deformedJacobiWeight_integrable {a b t : ℝ} (ha : -1 < a)
    (hb : -1 < b) (ht : 0 ≤ t) :
    Integrable (deformedJacobiWeight a b t) jacobiBaseMeasure := by
  have h := integrableOn_jacobiWeight ha hb
  have hm : Measurable (deformedJacobiWeight a b t) := by
    unfold deformedJacobiWeight jacobiWeight
    exact ((measurable_id.pow_const a).mul ((measurable_const.sub measurable_id).pow_const b)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))
  refine h.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with x hx
  have hw := (jacobiWeight_pos (a := a) (b := b) hx).le
  have he : Real.exp (-t / x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx.1.le)
  rw [deformedJacobiWeight, Real.norm_of_nonneg (mul_nonneg hw (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right hw he

private theorem deformedJacobiWeight_shift {a b t x : ℝ} (q : ℕ) (hx : 0 < x) :
    deformedJacobiWeight (a - q) b t x = deformedJacobiWeight a b t x * x⁻¹ ^ q := by
  unfold deformedJacobiWeight jacobiWeight
  change x ^ (a - (q : ℝ)) * (1 - x) ^ b * Real.exp (-t / x) =
    x ^ a * (1 - x) ^ b * Real.exp (-t / x) * x⁻¹ ^ q
  simp only [← Real.rpow_natCast x⁻¹ q, Real.inv_rpow hx.le, Real.rpow_sub hx, div_eq_mul_inv]
  ring

private def reversedMonomial {N : ℕ} (j : Fin N) (x : ℝ) : ℝ := x ^ j.rev.val

private def shiftedMonomial {N : ℕ} (a b t : ℝ) (shift : Fin N → ℕ)
    (j : Fin N) (x : ℝ) : ℝ :=
  reversedMonomial j x * (x⁻¹ ^ shift j * deformedJacobiWeight a b t x)

private theorem cast_rev {N : ℕ} (i : Fin N) : (i.rev.val : ℝ) = (N : ℝ) - 1 - i.val := by
  have hn : i.rev.val + 1 + i.val = N := by
    rw [Fin.val_rev]
    have hi := i.isLt
    omega
  have h := congrArg (fun k : ℕ => (k : ℝ)) hn
  push_cast at h
  linarith

private theorem jacobiMonomialPair_eq_weight {N : ℕ} (a b t : ℝ) (shift : Fin N → ℕ)
    (i j : Fin N) {x : ℝ} (hx : 0 < x) :
    reversedMonomial i x * shiftedMonomial a b t shift j x =
      deformedJacobiWeight (a + 2 * (N : ℝ) - 2 - ((i.val + j.val + shift j : ℕ) : ℝ)) b t x := by
  unfold shiftedMonomial
  rw [show x⁻¹ ^ shift j * deformedJacobiWeight a b t x =
      deformedJacobiWeight (a - shift j) b t x from
    (mul_comm _ _).trans (deformedJacobiWeight_shift (shift j) hx).symm]
  unfold reversedMonomial deformedJacobiWeight jacobiWeight
  change x ^ i.rev.val *
      (x ^ j.rev.val * (x ^ (a - (shift j : ℝ)) * (1 - x) ^ b * Real.exp (-t / x))) =
    x ^ (a + 2 * (N : ℝ) - 2 - ((i.val + j.val + shift j : ℕ) : ℝ)) *
      (1 - x) ^ b * Real.exp (-t / x)
  rw [← Real.rpow_natCast x i.rev.val, ← Real.rpow_natCast x j.rev.val]
  calc
    _ = ((x ^ (i.rev.val : ℝ) * x ^ (j.rev.val : ℝ)) * x ^ (a - shift j)) *
        (1 - x) ^ b * Real.exp (-t / x) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, cast_rev, cast_rev]
      congr 3
      push_cast
      ring

private theorem jacobiMonomialPair_integrable {N : ℕ} {a b t : ℝ} {s : ℕ}
    (shift : Fin N → ℕ) (hshift : ∀ j, shift j ≤ s)
    (ha : (s : ℝ) - 1 < a) (hb : -1 < b) (ht : 0 ≤ t) (i j : Fin N) :
    Integrable (fun x => reversedMonomial i x * shiftedMonomial a b t shift j x)
      jacobiBaseMeasure := by
  have hq : (shift j : ℝ) ≤ s := by exact_mod_cast hshift j
  have hi : (i.rev.val : ℝ) ≥ 0 := Nat.cast_nonneg _
  have hj : (j.rev.val : ℝ) ≥ 0 := Nat.cast_nonneg _
  rw [cast_rev] at hi hj
  have hshape : -1 < a + 2 * (N : ℝ) - 2 - ((i.val + j.val + shift j : ℕ) : ℝ) := by
    push_cast
    linarith
  apply (deformedJacobiWeight_integrable hshape hb ht).congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with x hx
  exact (jacobiMonomialPair_eq_weight a b t shift i j hx.1).symm

private theorem jacobiMonomialPair_integral {N : ℕ} (a b t : ℝ) (shift : Fin N → ℕ)
    (i j : Fin N) :
    (∫ x, reversedMonomial i x * shiftedMonomial a b t shift j x ∂jacobiBaseMeasure) =
      jacobiHankelEntry N a b (i.val + j.val + shift j) t := by
  unfold jacobiHankelEntry
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with x hx
  exact jacobiMonomialPair_eq_weight a b t shift i j hx.1

private theorem detProduct_integrable {N : ℕ} (f g : Fin N → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun x => f i x * g j x) jacobiBaseMeasure) :
    Integrable (fun x : Fin N → ℝ =>
      Matrix.det (Matrix.of fun i j => f j (x i)) * Matrix.det (Matrix.of fun i j => g j (x i)))
      (jacobiBoxMeasure N) := by
  classical
  let s (σ : Equiv.Perm (Fin N)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hdet (u : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
      Matrix.det (Matrix.of fun i j => u j (x i)) =
      ∑ σ : Equiv.Perm (Fin N), s σ * ∏ i, u (σ i) (x i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have hEq (x : Fin N → ℝ) :
      Matrix.det (Matrix.of fun i j => f j (x i)) * Matrix.det (Matrix.of fun i j => g j (x i)) =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          (s σ * s τ) * ∏ i, f (σ i) (x i) * g (τ i) (x i) := by
    rw [hdet, hdet, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [prod_mul_distrib]
    ring
  simp_rw [hEq]
  apply integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => ?_
  exact (Integrable.fintype_prod (fun i => hfg (σ i) (τ i))).const_mul _

private def reversedVandermonde {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => reversedMonomial j (x i)

private theorem det_reversedVandermonde_sq {N : ℕ} (x : Fin N → ℝ) :
    (reversedVandermonde x).det ^ 2 = InverseWishart.vandermonde x ^ 2 := by
  have h : reversedVandermonde x = (Matrix.vandermonde x).submatrix id Fin.revPerm := rfl
  rw [h, Matrix.det_permute', mul_pow, InverseWishart.matrix_det_vandermonde_sq]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := N))) with h | h <;> simp [h]

private theorem vandermonde_sq_comp_perm {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    InverseWishart.vandermonde (x ∘ σ) ^ 2 = InverseWishart.vandermonde x ^ 2 := by
  rw [← InverseWishart.matrix_det_vandermonde_sq, ← InverseWishart.matrix_det_vandermonde_sq]
  change ((Matrix.vandermonde x).submatrix σ id).det ^ 2 = (Matrix.vandermonde x).det ^ 2
  rw [Matrix.det_permute, mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem vandermonde_zero_of_not_injective {N : ℕ} (x : Fin N → ℝ) (hx : ¬Injective x) :
    InverseWishart.vandermonde x = 0 := by
  have hpair : ∃ i j, x i = x j ∧ i ≠ j := by
    simpa [Function.Injective, not_forall, not_imp] using hx
  obtain ⟨i, j, heq, hne⟩ := hpair
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : (i, j) ∈ InverseWishart.indexPairs N := by simp [InverseWishart.indexPairs, h]
    exact Finset.prod_eq_zero hm (sub_eq_zero.mpr heq)
  · have hm : (j, i) ∈ InverseWishart.indexPairs N := by simp [InverseWishart.indexPairs, h]
    exact Finset.prod_eq_zero hm (sub_eq_zero.mpr heq.symm)

private def jacobiHankelObservable {N k : ℕ} (n : Fin k → ℕ) (t : ℝ)
    (x : Fin N → ℝ) : ℝ :=
  Real.exp (-t * finitePowerSum 1 x) * ∏ i, finitePowerSum (i.val + 2) x ^ n i

private theorem jacobiHankelObservable_weight_comp_perm {N k : ℕ} (n : Fin k → ℕ)
    (a b t : ℝ) (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    jacobiHankelObservable n t (x ∘ σ) * realJacobiDensity N a b (x ∘ σ) =
      jacobiHankelObservable n t x * realJacobiDensity N a b x := by
  simp only [jacobiHankelObservable, finitePowerSum_comp_perm, realJacobiDensity, vandermonde_sq_comp_perm]
  rw [show (∏ j, jacobiWeight a b ((x ∘ σ) j)) = ∏ j, jacobiWeight a b (x j) from
    Equiv.prod_comp σ (fun j => jacobiWeight a b (x j))]

private theorem det_shiftedMonomial {N : ℕ} (a b t : ℝ) (shift : Fin N → ℕ)
    (x : Fin N → ℝ) :
    Matrix.det (Matrix.of fun i j => shiftedMonomial a b t shift j (x i)) =
      (∏ i, deformedJacobiWeight a b t (x i)) *
        Matrix.det (Matrix.of fun i j => reversedVandermonde x i j * (x i)⁻¹ ^ shift j) := by
  let A := Matrix.of (fun i j => reversedVandermonde x i j * (x i)⁻¹ ^ shift j)
  have h : Matrix.of (fun i j => shiftedMonomial a b t shift j (x i)) =
      Matrix.of (fun i j => deformedJacobiWeight a b t (x i) * A i j) := by
    ext i j
    simp only [Matrix.of_apply, A, shiftedMonomial, reversedVandermonde]
    ring
  rw [h, Matrix.det_mul_column]

private theorem jacobiHankel_sum_detProducts {N k : ℕ} (a b t : ℝ) (n : Fin k → ℕ)
    (x : Fin N → ℝ) :
    (∑ l ∈ jacobiHankelLayouts N n, jacobiHankelLayoutCoefficient l *
      ((reversedVandermonde x).det * Matrix.det
        (Matrix.of fun i j => shiftedMonomial a b t (jacobiHankelLayoutShift l) j (x i)))) =
      jacobiHankelObservable n t x * realJacobiDensity N a b x := by
  simp_rw [det_shiftedMonomial]
  calc
    _ = ((reversedVandermonde x).det * ∏ i, deformedJacobiWeight a b t (x i)) *
        (∑ l ∈ jacobiHankelLayouts N n, jacobiHankelLayoutCoefficient l *
          Matrix.det (Matrix.of fun i j => reversedVandermonde x i j *
            (x i)⁻¹ ^ jacobiHankelLayoutShift l j)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun l _ => by ring)
    _ = _ := by
      rw [jacobiHankel_sum_layoutDet_eq, jacobiHankelObservable, realJacobiDensity,
        ← det_reversedVandermonde_sq]
      have hprod : (∏ i, deformedJacobiWeight a b t (x i)) =
          (∏ i, jacobiWeight a b (x i)) * Real.exp (-t * finitePowerSum 1 x) := by
        simp only [deformedJacobiWeight, prod_mul_distrib, ← Real.exp_sum, finitePowerSum, pow_one,
          div_eq_mul_inv, Finset.mul_sum]
      rw [hprod]
      ring

private theorem integral_weighted_jacobi_eq_mixedHankel_of_pairs
    (hA : JacobiAndreief) (N : ℕ) {k : ℕ} (a b t : ℝ) (n : Fin k → ℕ)
    (hpair : ∀ (l : JacobiHankelLayout N n) (i j : Fin N),
      Integrable (fun x => reversedMonomial i x *
        shiftedMonomial a b t (jacobiHankelLayoutShift l) j x) jacobiBaseMeasure) :
    IntegrableOn (fun x => jacobiHankelObservable n t x * realJacobiDensity N a b x)
        (jacobiChamber N) ∧
      (∫ x in jacobiChamber N, jacobiHankelObservable n t x * realJacobiDensity N a b x) =
        jacobiMixedHankel N a b t n := by
  classical
  let G (l : JacobiHankelLayout N n) (x : Fin N → ℝ) :=
    (reversedVandermonde x).det * Matrix.det
      (Matrix.of fun i j => shiftedMonomial a b t (jacobiHankelLayoutShift l) j (x i))
  have hG (l : JacobiHankelLayout N n) : Integrable (G l) (jacobiBoxMeasure N) :=
    detProduct_integrable _ _ (hpair l)
  have hGInt (l : JacobiHankelLayout N n) :
      (∫ x, G l x ∂jacobiBoxMeasure N) =
        (N.factorial : ℝ) * jacobiShiftedHankel N a b t (jacobiHankelLayoutShift l) := by
    have he := hA N reversedMonomial (shiftedMonomial a b t (jacobiHankelLayoutShift l))
      (hpair l)
    simp_rw [jacobiMonomialPair_integral] at he
    exact he
  have hsum := integrable_finsetSum (jacobiHankelLayouts N n)
    (fun l _ => (hG l).const_mul (jacobiHankelLayoutCoefficient l))
  have hF : Integrable (fun x => jacobiHankelObservable n t x * realJacobiDensity N a b x)
      (jacobiBoxMeasure N) :=
    hsum.congr (Eventually.of_forall (jacobiHankel_sum_detProducts a b t n))
  have hBox :
      (∫ x, jacobiHankelObservable n t x * realJacobiDensity N a b x ∂jacobiBoxMeasure N) =
        (N.factorial : ℝ) * jacobiMixedHankel N a b t n := by
    simp_rw [← jacobiHankel_sum_detProducts]
    rw [integral_finsetSum _ (fun l _ => (hG l).const_mul _)]
    simp_rw [integral_const_mul, hGInt]
    rw [jacobiMixedHankel_eq_layoutSum, mul_sum]
    exact sum_congr rfl (fun l _ => by ring)
  have hChamber := integral_eq_factorial_mul_integral_monotone _ hF
    (fun σ x => jacobiHankelObservable_weight_comp_perm n a b t x σ)
    (fun x hx => by
      rw [realJacobiDensity, vandermonde_zero_of_not_injective x hx, zero_pow (by decide),
        zero_mul, mul_zero])
  rw [jacobiBoxMeasure_restrict_monotone] at hChamber
  refine ⟨?_, mul_left_cancel₀ (by positivity : (N.factorial : ℝ) ≠ 0)
    (hChamber.symm.trans hBox)⟩
  rw [IntegrableOn, ← jacobiBoxMeasure_restrict_monotone]
  exact hF.integrableOn

private theorem integral_weighted_jacobi_eq_mixedHankel
    (hA : JacobiAndreief) (N : ℕ) {k : ℕ} (a b t : ℝ) (n : Fin k → ℕ)
    (hb : -1 < b) (hW : (insertionWeight n : ℝ) - 1 < a) (ht : 0 ≤ t) :
    IntegrableOn (fun x => jacobiHankelObservable n t x * realJacobiDensity N a b x)
        (jacobiChamber N) ∧
      (∫ x in jacobiChamber N, jacobiHankelObservable n t x * realJacobiDensity N a b x) =
        jacobiMixedHankel N a b t n :=
  integral_weighted_jacobi_eq_mixedHankel_of_pairs hA N a b t n
    (fun l => jacobiMonomialPair_integrable (jacobiHankelLayoutShift l)
      (jacobiHankelLayoutShift_le l) hW hb ht)

private theorem jacobiHankel_zero_eq_normalization (hA : JacobiAndreief)
    (N : ℕ) {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    jacobiShiftedHankel N a b 0 (fun _ => 0) = jacobiNormalization N a b := by
  let n : Fin 0 → ℕ := Fin.elim0
  have hW : (insertionWeight n : ℝ) - 1 < a := by simpa [insertionWeight] using ha
  have h := (integral_weighted_jacobi_eq_mixedHankel hA N a b 0 n hb hW le_rfl).2
  simp only [jacobiHankelObservable, neg_zero, zero_mul, Real.exp_zero, Fin.prod_univ_zero, mul_one,
    one_mul, jacobiMixedHankel_empty, integral_realJacobiDensity_eq_normalization N ha hb] at h
  exact h.symm

private theorem jacobiHankelLaw_of_weighted (hA : JacobiAndreief)
    (N : ℕ) {k : ℕ} (a b t : ℝ) (n : Fin k → ℕ) (ha : -1 < a) (hb : -1 < b)
    (hWeighted : IntegrableOn (fun x => jacobiHankelObservable n t x * realJacobiDensity N a b x)
        (jacobiChamber N) ∧
      (∫ x in jacobiChamber N, jacobiHankelObservable n t x * realJacobiDensity N a b x) =
        jacobiMixedHankel N a b t n) :
    Integrable (jacobiHankelObservable n t) (jacobiLaw N a b) ∧
      (∫ x, jacobiHankelObservable n t x ∂jacobiLaw N a b) =
        jacobiMixedHankel N a b t n / jacobiShiftedHankel N a b 0 (fun _ => 0) := by
  let D := jacobiShiftedHankel N a b 0 (fun _ => 0)
  have hnorm : D = jacobiNormalization N a b := jacobiHankel_zero_eq_normalization hA N ha hb
  have hD : 0 < D := hnorm ▸ jacobiNormalization_pos N ha hb
  let F := jacobiHankelObservable (N := N) n t
  let μ : Measure (Fin N → ℝ) := volume.restrict (jacobiChamber N)
  let ρ (x : Fin N → ℝ) := ENNReal.ofReal (realJacobiDensity N a b x)
  let raw := μ.withDensity ρ
  have hρ : Measurable ρ := (measurable_realJacobiDensity N a b).ennreal_ofReal
  have hρfin : ∀ᵐ x ∂μ, ρ x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρnn : ∀ᵐ x ∂μ, 0 ≤ realJacobiDensity N a b x :=
    (ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)).mono
      fun _ => realJacobiDensity_nonneg_of_mem
  have hρeq : (fun x => (ρ x).toReal • F x) =ᵐ[μ]
      fun x => F x * realJacobiDensity N a b x := by
    filter_upwards [hρnn] with x hx
    simp only [ρ, ENNReal.toReal_ofReal hx, smul_eq_mul]
    exact mul_comm _ _
  have hmass : raw Set.univ = ENNReal.ofReal D := by
    rw [show raw = μ.withDensity ρ from rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_realJacobiDensity N ha hb) hρnn,
      hnorm, integral_realJacobiDensity_eq_normalization N ha hb]
  have hraw : Integrable F raw := by
    rw [show raw = μ.withDensity ρ from rfl, integrable_withDensity_iff_integrable_smul' hρ hρfin]
    exact hWeighted.1.congr hρeq.symm
  change Integrable F (InverseWishart.normalize raw) ∧
    (∫ x, F x ∂InverseWishart.normalize raw) = jacobiMixedHankel N a b t n / D
  refine ⟨hraw.smul_measure (ENNReal.inv_ne_top.mpr (hmass ▸ (ENNReal.ofReal_pos.mpr hD).ne')), ?_⟩
  have he : (∫ x, F x ∂raw) = jacobiMixedHankel N a b t n := by
    rw [show raw = μ.withDensity ρ from rfl, integral_withDensity_eq_integral_toReal_smul hρ hρfin,
      integral_congr_ae hρeq]
    exact hWeighted.2
  rw [InverseWishart.normalize, integral_smul_measure, hmass, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hD.le, smul_eq_mul, he, div_eq_mul_inv, mul_comm]


private theorem proposition4_1_of_andreief (hA : JacobiAndreief) : Proposition4_1 := by
  intro N k a b n _hN hb hW
  have ha : -1 < a := lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) (insertionWeight n)]) hW
  refine ⟨?_, fun t ht => ?_⟩
  · rw [jacobiHankel_zero_eq_normalization hA N ha hb]
    exact jacobiNormalization_pos N ha hb
  · exact jacobiHankelLaw_of_weighted hA N a b t n ha hb
      (integral_weighted_jacobi_eq_mixedHankel hA N a b t n hb hW ht)

/-- At zero time the unshifted determinant is the ordered Jacobi normalizer. -/
theorem jacobiShiftedHankel_zero_eq_jacobiNormalization
    (N : ℕ) {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    jacobiShiftedHankel N a b 0 (fun _ => 0) = jacobiNormalization N a b :=
  jacobiHankel_zero_eq_normalization jacobiAndreief_from_portfolio N ha hb

/-- Proposition 4.1, including integrability and the zero-time normalizer. -/
theorem proposition4_1 : Proposition4_1 :=
  proposition4_1_of_andreief jacobiAndreief_from_portfolio

end

end SymplecticOrthogonal
