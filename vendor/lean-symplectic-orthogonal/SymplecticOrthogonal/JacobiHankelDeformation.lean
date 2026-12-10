module

public import SymplecticOrthogonal.JacobiHankelEntry
public import SymplecticOrthogonal.JacobiHankelMultinomial
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import ExchangeableArrays.ShiftedHankel

/-! Formal higher-time deformations of the Jacobi entry and determinant.
The coefficients are the Taylor coefficients of the truncations in §4.2,
with all time variables in the unscaled convention. -/

open Finset MvPowerSeries
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The multidegree of the indicated higher-time derivatives. -/
def jacobiHankelMultiIndex {k : ℕ} (n : Fin k → ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm n

@[simp] theorem jacobiHankelMultiIndex_apply {k : ℕ} (n : Fin k → ℕ) (q : Fin k) :
    jacobiHankelMultiIndex n q = n q := rfl

/-- The formal version of the higher-time Taylor expansion of the entry
integral. Coefficients in the rectangle of any fixed truncation agree. -/
def jacobiHankelEntrySeries (k N : ℕ) (a b t : ℝ) (j : ℕ) :
    MvPowerSeries (Fin k) ℝ :=
  fun α => jacobiHankelEntry N a b (j + insertionWeight (fun q => α q)) t /
    ∏ q : Fin k, ((α q).factorial : ℝ)

theorem coeff_jacobiHankelEntrySeries (k N : ℕ) (a b t : ℝ) (j : ℕ)
    (α : Fin k →₀ ℕ) :
    coeff α (jacobiHankelEntrySeries k N a b t j) =
      jacobiHankelEntry N a b (j + insertionWeight (fun q => α q)) t /
        ∏ q : Fin k, ((α q).factorial : ℝ) := rfl

@[simp] theorem constantCoeff_jacobiHankelEntrySeries (k N : ℕ) (a b t : ℝ) (j : ℕ) :
    constantCoeff (jacobiHankelEntrySeries k N a b t j) = jacobiHankelEntry N a b j t := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_jacobiHankelEntrySeries]
  simp [insertionWeight]

private theorem insertionWeight_add_single {k : ℕ} (α : Fin k →₀ ℕ) (q : Fin k) :
    insertionWeight (fun i => (α + Finsupp.single q 1 : Fin k →₀ ℕ) i) =
      insertionWeight (fun i => α i) + (q.val + 2) := by
  classical
  simp only [insertionWeight, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single q]
  · simp
  · intro i _ hi
    simp [Finsupp.single_eq_of_ne hi]
  · simp

private theorem prod_factorial_add_single {k : ℕ} (α : Fin k →₀ ℕ) (q : Fin k) :
    (∏ i, (((α + Finsupp.single q 1 : Fin k →₀ ℕ) i).factorial : ℝ)) =
      ((α q : ℝ) + 1) * ∏ i, ((α i).factorial : ℝ) := by
  classical
  let f (i : Fin k) := (((α + Finsupp.single q 1 : Fin k →₀ ℕ) i).factorial : ℝ)
  let g (i : Fin k) := ((α i).factorial : ℝ)
  change (∏ i, f i) = ((α q : ℝ) + 1) * ∏ i, g i
  rw [← Finset.mul_prod_erase _ f (mem_univ q), ← Finset.mul_prod_erase _ g (mem_univ q)]
  have h : (∏ i ∈ univ.erase q, f i) = ∏ i ∈ univ.erase q, g i := by
    apply prod_congr rfl
    intro i hi
    simp [f, g, Finsupp.single_eq_of_ne (ne_of_mem_erase hi)]
  rw [h]
  simp [f, g, Nat.factorial_succ, mul_assoc]

/-- A formal higher-time derivative raises the entry index by its order. -/
theorem pderiv_jacobiHankelEntrySeries (k N : ℕ) (a b t : ℝ) (j : ℕ) (q : Fin k) :
    pderiv q (jacobiHankelEntrySeries k N a b t j) =
      jacobiHankelEntrySeries k N a b t (j + (q.val + 2)) := by
  ext α
  rw [coeff_pderiv, coeff_jacobiHankelEntrySeries, coeff_jacobiHankelEntrySeries,
    insertionWeight_add_single, prod_factorial_add_single]
  rw [← Nat.add_assoc, add_right_comm j]
  have hq : (α q : ℝ) + 1 ≠ 0 := by positivity
  have hD : (∏ i, ((α i).factorial : ℝ)) ≠ 0 := by positivity
  field_simp

/-- A first-time derivative acts on each coefficient and shifts its entry
index by one, with the minus sign of the Laplace factor. -/
theorem hasDerivAt_coeff_jacobiHankelEntrySeries (k N : ℕ) (a : ℝ) {b t : ℝ} (j : ℕ)
    (α : Fin k →₀ ℕ) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (fun u => coeff α (jacobiHankelEntrySeries k N a b u j))
      (-coeff α (jacobiHankelEntrySeries k N a b t (j + 1))) t := by
  simp only [coeff_jacobiHankelEntrySeries]
  have h := (hasDerivAt_jacobiHankelEntry N a (j + insertionWeight (fun q => α q)) hb ht).div_const
    (∏ q : Fin k, ((α q).factorial : ℝ))
  simpa only [neg_div, add_right_comm j] using h

/-- All higher-time factorials which convert a Taylor coefficient into the
corresponding formal partial derivative at zero. -/
def jacobiHankelFactorialCoeff {k : ℕ} (n : Fin k → ℕ) (p : MvPowerSeries (Fin k) ℝ) : ℝ :=
  (∏ q, ((n q).factorial : ℝ)) * coeff (jacobiHankelMultiIndex n) p

theorem jacobiHankelFactorialCoeff_pderiv {k : ℕ} (n : Fin k → ℕ) (q : Fin k)
    (p : MvPowerSeries (Fin k) ℝ) :
    jacobiHankelFactorialCoeff n (pderiv q p) =
      jacobiHankelFactorialCoeff (fun i => n i + if i = q then 1 else 0) p := by
  classical
  have h : jacobiHankelMultiIndex (fun i => n i + if i = q then 1 else 0) =
      jacobiHankelMultiIndex n + Finsupp.single q 1 := by
    ext i
    simp [Finsupp.single_apply, eq_comm]
  unfold jacobiHankelFactorialCoeff
  rw [h, coeff_pderiv]
  have hF := prod_factorial_add_single (jacobiHankelMultiIndex n) q
  simp only [Finsupp.add_apply, jacobiHankelMultiIndex_apply, Finsupp.single_apply] at hF
  simp_rw [eq_comm (a := q)] at hF
  simp only [jacobiHankelMultiIndex_apply]
  rw [hF]
  ring

/-- The determinant of deformed entries after any initial shifts of the columns. -/
def jacobiHankelSeriesDet (k N : ℕ) (a b t : ℝ) (shift : Fin N → ℕ) :
    MvPowerSeries (Fin k) ℝ :=
  (Matrix.of fun i j : Fin N =>
    jacobiHankelEntrySeries k N a b t (i.val + j.val + shift j)).det

@[simp] theorem constantCoeff_jacobiHankelSeriesDet (k N : ℕ)
    (a b t : ℝ) (shift : Fin N → ℕ) :
    constantCoeff (jacobiHankelSeriesDet k N a b t shift) =
      jacobiShiftedHankel N a b t shift := by
  rw [jacobiHankelSeriesDet, jacobiShiftedHankel, RingHom.map_det]
  congr 1
  ext i j
  simp


private theorem coeff_prod_jacobiHankelEntrySeries {k N : ℕ} (a b t : ℝ) (n : Fin k → ℕ)
    (m : Fin N → ℕ) :
    jacobiHankelFactorialCoeff n (∏ j, jacobiHankelEntrySeries k N a b t (m j)) =
      ∑ l ∈ jacobiHankelLayouts N n, jacobiHankelLayoutCoefficient l *
        ∏ j, jacobiHankelEntry N a b (m j + jacobiHankelLayoutShift l j) t := by
  classical
  let α := jacobiHankelMultiIndex n
  let S := (univ : Finset (Fin N)).finsuppAntidiag α
  have hsum (f : Fin N →₀ (Fin k →₀ ℕ)) (hf : f ∈ S) (q : Fin k) :
      ∑ j : Fin N, f j q = n q := by
    have hs : ∑ j : Fin N, f j = α := (mem_finsuppAntidiag.mp hf).1
    simpa only [Finsupp.finsetSum_apply, α, jacobiHankelMultiIndex_apply] using
      congrArg (fun d : Fin k →₀ ℕ => d q) hs
  let pack (f : Fin N →₀ (Fin k →₀ ℕ)) (hf : f ∈ S) :
      JacobiHankelLayout N n := fun q j =>
    ⟨f j q, Nat.lt_succ_of_le ((single_le_sum (fun (i : Fin N) _ => Nat.zero_le (f i q))
      (mem_univ j)).trans_eq (hsum f hf q))⟩
  let unpack (l : JacobiHankelLayout N n) : Fin N →₀ (Fin k →₀ ℕ) :=
    Finsupp.equivFunOnFinite.symm (fun j => Finsupp.equivFunOnFinite.symm (fun q => (l q j).val))
  unfold jacobiHankelFactorialCoeff
  rw [MvPowerSeries.coeff_prod, mul_sum]
  change (∑ f ∈ S, (∏ q, ((n q).factorial : ℝ)) *
    ∏ j, coeff (f j) (jacobiHankelEntrySeries k N a b t (m j))) = _
  refine sum_bij' pack (fun l _ => unpack l) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simpa [jacobiHankelLayouts, pack] using hsum f hf
  · intro l hl
    have hL (q : Fin k) : ∑ j, (l q j).val = n q := (mem_filter.mp hl).2 q
    refine mem_finsuppAntidiag.mpr ⟨?_, subset_univ _⟩
    ext q
    simp only [Finsupp.finsetSum_apply, α, jacobiHankelMultiIndex_apply]
    exact hL q
  · intro f hf
    ext j q
    rfl
  · intro l hl
    funext q j
    exact Fin.ext rfl
  · intro f hf
    simp only [coeff_jacobiHankelEntrySeries, jacobiHankelLayoutShift, pack,
      jacobiHankelLayoutCoefficient, insertionWeight, prod_div_distrib]
    rw [prod_comm (f := fun (q : Fin k) (j : Fin N) => ((f j q).factorial : ℝ))]
    ring

/-- The coefficient of the determinant distributes the differentiation
orders across the columns, with the exact multinomial coefficients. -/
theorem jacobiHankelFactorialCoeff_seriesDet {k N : ℕ} (a b t : ℝ) (n : Fin k → ℕ)
    (shift : Fin N → ℕ) :
    jacobiHankelFactorialCoeff n (jacobiHankelSeriesDet k N a b t shift) =
      ∑ l ∈ jacobiHankelLayouts N n, jacobiHankelLayoutCoefficient l *
        jacobiShiftedHankel N a b t (fun j => shift j + jacobiHankelLayoutShift l j) := by
  classical
  let sign (σ : Equiv.Perm (Fin N)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let G (σ : Equiv.Perm (Fin N)) (l : JacobiHankelLayout N n) :=
    ∏ j, jacobiHankelEntry N a b ((σ j).val + j.val + shift j + jacobiHankelLayoutShift l j) t
  have hC (f : MvPowerSeries (Fin k) ℝ) (σ : Equiv.Perm (Fin N)) :
      coeff (jacobiHankelMultiIndex n) (((Equiv.Perm.sign σ : ℤ) :
        MvPowerSeries (Fin k) ℝ) * f) =
        sign σ * coeff (jacobiHankelMultiIndex n) f := by
    rw [← map_intCast (MvPowerSeries.C (σ := Fin k) (R := ℝ)), coeff_C_mul]
  have hdet (l : JacobiHankelLayout N n) :
      jacobiShiftedHankel N a b t (fun j => shift j + jacobiHankelLayoutShift l j) =
        ∑ σ, sign σ * G σ l := by
    simp only [jacobiShiftedHankel, Matrix.det_apply', Matrix.of_apply, sign, G, Nat.add_assoc]
  calc
    _ = ∑ σ, sign σ * jacobiHankelFactorialCoeff n
        (∏ j, jacobiHankelEntrySeries k N a b t ((σ j).val + j.val + shift j)) := by
      simp only [jacobiHankelFactorialCoeff, jacobiHankelSeriesDet, Matrix.det_apply', Matrix.of_apply,
        map_sum, hC, mul_sum]
      exact sum_congr rfl (fun σ _ => by ring)
    _ = ∑ σ, ∑ l ∈ jacobiHankelLayouts N n, jacobiHankelLayoutCoefficient l * (sign σ * G σ l) := by
      simp_rw [coeff_prod_jacobiHankelEntrySeries, mul_sum]
      refine sum_congr rfl fun σ _ => sum_congr rfl fun l _ => ?_
      unfold G
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [hdet, mul_sum]

/-- For the unshifted determinant the extracted coefficient is precisely
the finite Hankel expression in Proposition 4.1. -/
theorem jacobiHankelFactorialCoeff_seriesDet_unshifted {k N : ℕ}
    (a b t : ℝ) (n : Fin k → ℕ) :
    jacobiHankelFactorialCoeff n (jacobiHankelSeriesDet k N a b t (fun _ => 0)) =
      jacobiMixedHankel N a b t n := by
  rw [jacobiHankelFactorialCoeff_seriesDet, jacobiMixedHankel_eq_layoutSum]
  simp only [zero_add]


/-- A uniform translation of all columns inside the adjugate trace. -/
def jacobiHankelSeriesTrace (k N : ℕ) (a b t : ℝ) (shift : Fin N → ℕ) (r : ℕ) :
    MvPowerSeries (Fin k) ℝ :=
  let A := Matrix.of fun i j : Fin N =>
    jacobiHankelEntrySeries k N a b t (i.val + j.val + shift j)
  let B := Matrix.of fun i j : Fin N =>
    jacobiHankelEntrySeries k N a b t (i.val + j.val + shift j + r)
  (A.adjugate * B).trace

-- The finite Leibniz expansion and coefficientwise determinant differentiation
-- adapt the generic arguments in lean-exchangeable-arrays at e13e7bc0.
private theorem pderiv_finsetProd {k : ℕ} {J : Type*} [DecidableEq J]
    (q : Fin k) (s : Finset J) (f : J → MvPowerSeries (Fin k) ℝ) :
    pderiv q (∏ j ∈ s, f j) =
      ∑ i ∈ s, ∏ j ∈ s, Function.update f i (pderiv q (f i)) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      sum_insert ha, mul_sum]
    simp only [prod_insert ha, Function.update_self, prod_update_of_notMem ha]
    rw [add_comm]
    apply congrArg₂ (· + ·) (mul_comm _ _) ?_
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (show a ≠ i from fun h => ha (h ▸ hi))]

private theorem pderiv_series_matrix_det {k N : ℕ} (q : Fin k)
    (A : Matrix (Fin N) (Fin N) (MvPowerSeries (Fin k) ℝ)) :
    pderiv q A.det = (A.adjugate * Matrix.of (fun i j => pderiv q (A i j))).trace := by
  classical
  rw [ExchangeableArrays.trace_adjugate_mul_eq_sum_det_updateCol]
  simp only [Matrix.det_apply', map_sum, Derivation.leibniz, Derivation.map_intCast,
    smul_eq_mul, mul_zero, add_zero, pderiv_finsetProd, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j = i <;> simp [hj]

/-- Proposition 4.6 in the higher-time formal series, before truncation.
A formal partial derivative translates the adjugate trace by its order. -/
theorem pderiv_jacobiHankelSeriesDet (k N : ℕ) (a b t : ℝ) (shift : Fin N → ℕ)
    (q : Fin k) :
    pderiv q (jacobiHankelSeriesDet k N a b t shift) =
      jacobiHankelSeriesTrace k N a b t shift (q.val + 2) := by
  rw [jacobiHankelSeriesDet, pderiv_series_matrix_det]
  simp only [jacobiHankelSeriesTrace, Matrix.of_apply, pderiv_jacobiHankelEntrySeries]

private theorem hasDerivAt_coeff_series_finsetProd {k : ℕ} {J : Type*} [DecidableEq J]
    (s : Finset J) (f : J → ℝ → MvPowerSeries (Fin k) ℝ) (g : J → MvPowerSeries (Fin k) ℝ)
    (t : ℝ) (α : Fin k →₀ ℕ)
    (hf : ∀ j ∈ s, ∀ β, HasDerivAt (fun u => coeff β (f j u)) (coeff β (g j)) t) :
    HasDerivAt (fun u => coeff α (∏ j ∈ s, f j u))
      (coeff α (∑ i ∈ s, ∏ j ∈ s, Function.update (fun j => f j t) i (g i) j)) t := by
  have h := HasDerivAt.fun_sum (fun β (_ : β ∈ s.finsuppAntidiag α) =>
    HasDerivAt.fun_finsetProd (fun j hj => hf j hj (β j)))
  convert h using 1
  · funext u
    apply coeff_prod
  · simp only [map_sum, coeff_prod, smul_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun β _ => sum_congr rfl fun i hi => ?_
    rw [← prod_erase_mul _ _ hi, Function.update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]

private theorem coeff_series_det_expansion {k N : ℕ}
    (A : Matrix (Fin N) (Fin N) (MvPowerSeries (Fin k) ℝ)) (α : Fin k →₀ ℕ) :
    coeff α A.det =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        coeff α (∏ j, A (σ j) j) := by
  rw [Matrix.det_apply', map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← map_intCast (MvPowerSeries.C (σ := Fin k) (R := ℝ)), coeff_C_mul]

private theorem hasDerivAt_coeff_series_matrix_det {k N : ℕ}
    (A : ℝ → Matrix (Fin N) (Fin N) (MvPowerSeries (Fin k) ℝ))
    (B : Matrix (Fin N) (Fin N) (MvPowerSeries (Fin k) ℝ)) (t : ℝ) (α : Fin k →₀ ℕ)
    (hA : ∀ i j β, HasDerivAt (fun u => coeff β (A u i j)) (coeff β (B i j)) t) :
    HasDerivAt (fun u => coeff α (A u).det) (coeff α (((A t).adjugate * B).trace)) t := by
  classical
  have h := HasDerivAt.fun_sum (fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin N)))) =>
    (hasDerivAt_coeff_series_finsetProd univ (fun j u => A u (σ j) j) (fun j => B (σ j) j)
      t α (fun j _ β => hA (σ j) j β)).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
  convert h using 1
  · funext u
    exact coeff_series_det_expansion (A u) α
  · rw [ExchangeableArrays.trace_adjugate_mul_eq_sum_det_updateCol, map_sum]
    simp only [coeff_series_det_expansion, map_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun i _ => ?_
    congr 2
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]

/-- First-time differentiation of any coefficient in the higher-time
determinant. The trace is translated once and carries the Laplace sign. -/
theorem hasDerivAt_coeff_jacobiHankelSeriesDet (k N : ℕ) (a : ℝ) {b t : ℝ} (shift : Fin N → ℕ)
    (α : Fin k →₀ ℕ) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (fun u => coeff α (jacobiHankelSeriesDet k N a b u shift))
      (-coeff α (jacobiHankelSeriesTrace k N a b t shift 1)) t := by
  let A (u : ℝ) := Matrix.of fun i j : Fin N =>
    jacobiHankelEntrySeries k N a b u (i.val + j.val + shift j)
  let B := Matrix.of fun i j : Fin N =>
    jacobiHankelEntrySeries k N a b t (i.val + j.val + shift j + 1)
  have hA (i j : Fin N) (β : Fin k →₀ ℕ) :
      HasDerivAt (fun u => coeff β (A u i j)) (coeff β ((-B) i j)) t := by
    simpa only [A, B, Matrix.neg_apply, Matrix.of_apply, map_neg] using
      (hasDerivAt_coeff_jacobiHankelEntrySeries k N a (i.val + j.val + shift j) β hb ht)
  have h := hasDerivAt_coeff_series_matrix_det A (-B) t α hA
  simpa only [A, B, jacobiHankelSeriesDet, jacobiHankelSeriesTrace,
    Matrix.mul_neg, Matrix.trace_neg, map_neg] using h


/-- Determinant of the polynomial entry truncations with a bound on each
higher-time degree, as used in §4.2. -/
def jacobiHankelTruncatedDet {k N : ℕ} (a b t : ℝ) (R : Fin k → ℕ) (shift : Fin N → ℕ) :
    MvPolynomial (Fin k) ℝ :=
  (Matrix.of fun i j : Fin N =>
    trunc' ℝ (jacobiHankelMultiIndex R)
      (jacobiHankelEntrySeries k N a b t (i.val + j.val + shift j))).det

private theorem coeff_prod_trunc_eq_of_le {k N : ℕ} (α R : Fin k →₀ ℕ) (hα : α ≤ R)
    (f : Fin N → MvPowerSeries (Fin k) ℝ) :
    coeff α (∏ j, (trunc' ℝ R (f j) : MvPowerSeries (Fin k) ℝ)) =
      coeff α (∏ j, f j) := by
  classical
  simp only [MvPowerSeries.coeff_prod]
  refine sum_congr rfl fun d hd => prod_congr rfl fun j hj => ?_
  have hsum : ∑ i : Fin N, d i = α := (mem_finsuppAntidiag.mp hd).1
  have hjR : d j ≤ R := (single_le_sum (fun (i : Fin N) _ => (zero_le : 0 ≤ d i)) hj).trans
    (hsum.symm ▸ hα)
  rw [MvPolynomial.coeff_coe, coeff_trunc', ite_eq_left hjR]

/-- Taking a coefficient within the rectangular truncation bounds gives
the same result as first forming the formal determinant. -/
theorem coeff_jacobiHankelTruncatedDet {k N : ℕ} (a b t : ℝ) (R : Fin k → ℕ)
    (shift : Fin N → ℕ) (α : Fin k →₀ ℕ) (hα : α ≤ jacobiHankelMultiIndex R) :
    (jacobiHankelTruncatedDet a b t R shift).coeff α =
      coeff α (jacobiHankelSeriesDet k N a b t shift) := by
  rw [← MvPolynomial.coeff_coe, jacobiHankelTruncatedDet, jacobiHankelSeriesDet]
  let h : MvPolynomial (Fin k) ℝ →+* MvPowerSeries (Fin k) ℝ := MvPolynomial.coeToMvPowerSeries.ringHom
  change coeff α (h (Matrix.det _)) = _
  rw [RingHom.map_det, coeff_series_det_expansion, coeff_series_det_expansion]
  refine sum_congr rfl fun σ _ => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.of_apply]
  exact congrArg (((Equiv.Perm.sign σ : ℤ) : ℝ) * ·)
    (coeff_prod_trunc_eq_of_le α _ hα (fun j =>
      jacobiHankelEntrySeries k N a b t ((σ j).val + j.val + shift j)))

/-- At an admissible multidegree, the factorial-scaled coefficient of the
paper's unshifted polynomial determinant is its mixed Hankel moment. -/
theorem jacobiHankelTruncatedDet_coeff_mul_factorials {k N : ℕ} (a b t : ℝ)
    (R n : Fin k → ℕ) (hn : ∀ i, n i ≤ R i) :
    (∏ q, ((n q).factorial : ℝ)) *
      (jacobiHankelTruncatedDet (N := N) a b t R (fun _ => 0)).coeff (jacobiHankelMultiIndex n) =
      jacobiMixedHankel N a b t n := by
  have h : jacobiHankelMultiIndex n ≤ jacobiHankelMultiIndex R := fun i => hn i
  rw [coeff_jacobiHankelTruncatedDet _ _ _ _ _ _ h]
  exact jacobiHankelFactorialCoeff_seriesDet_unshifted a b t n



/-- Within the bounds after differentiation, the coefficient of the
higher-time partial derivative of the polynomial is the corresponding
shifted trace coefficient. -/
theorem coeff_pderiv_jacobiHankelTruncatedDet {k N : ℕ} (a b t : ℝ)
    (R : Fin k → ℕ) (shift : Fin N → ℕ) (α : Fin k →₀ ℕ) (q : Fin k)
    (hα : α + Finsupp.single q 1 ≤ jacobiHankelMultiIndex R) :
    (MvPolynomial.pderiv q (jacobiHankelTruncatedDet a b t R shift)).coeff α =
      coeff α (jacobiHankelSeriesTrace k N a b t shift (q.val + 2)) := by
  rw [← MvPolynomial.coeff_coe, ← pderiv_coe, ← pderiv_jacobiHankelSeriesDet]
  simp only [coeff_pderiv, MvPolynomial.coeff_coe]
  rw [coeff_jacobiHankelTruncatedDet _ _ _ _ _ _ hα]

/-- The analytic first-time derivative of each polynomial coefficient
agrees with the corresponding derivative of the formal series. -/
theorem hasDerivAt_coeff_jacobiHankelTruncatedDet {k N : ℕ} (a : ℝ) {b t : ℝ}
    (R : Fin k → ℕ) (shift : Fin N → ℕ) (α : Fin k →₀ ℕ)
    (hα : α ≤ jacobiHankelMultiIndex R) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (fun u => (jacobiHankelTruncatedDet a b u R shift).coeff α)
      (-coeff α (jacobiHankelSeriesTrace k N a b t shift 1)) t := by
  simp_rw [coeff_jacobiHankelTruncatedDet _ _ _ _ _ _ hα]
  exact hasDerivAt_coeff_jacobiHankelSeriesDet k N a shift α hb ht

private theorem coeff_X_mul_pderiv {k : ℕ} (f : MvPowerSeries (Fin k) ℝ)
    (α : Fin k →₀ ℕ) (q : Fin k) :
    coeff α (X q * pderiv q f) = (α q : ℝ) * coeff α f := by
  rw [X_def, coeff_monomial_mul]
  by_cases h : Finsupp.single q 1 ≤ α
  · rw [ite_eq_left h, one_mul, coeff_pderiv, tsub_add_cancel_of_le h,
      Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      Nat.sub_add_cancel (Finsupp.single_le_iff.mp h), mul_comm]
  · have hz : α q = 0 := by
      have hq := Finsupp.single_le_iff.not.mp h
      omega
    simp [h, hz]

/-- The full Jacobi entry recurrence of Proposition 4.4 in the formal
higher times. The higher terms collect adjacent shifts by their time
variable, with the second-time term left on the right. -/
theorem jacobiHankelEntrySeries_recurrence (k N : ℕ) (a : ℝ) {b t : ℝ} (j : ℕ)
    (hb : -1 < b) (ht : 0 < t) :
    let E := jacobiHankelEntrySeries k N a b t
    C t * E (j + 2) =
      C (a + 2 * (N : ℝ) + b - 1 - j) * E j +
      C (t - a - 2 * (N : ℝ) + 2 + j) * E (j + 1) +
      ∑ q : Fin k, C ((q.val + 2 : ℕ) : ℝ) *
        (X q * (E ((j + 1) + (q.val + 2)) - E (j + (q.val + 2)))) := by
  intro E
  classical
  ext α
  have hQ (q : Fin k) :
      coeff α (X q * (E ((j + 1) + (q.val + 2)) - E (j + (q.val + 2)))) =
        (α q : ℝ) * (coeff α (E (j + 1)) - coeff α (E j)) := by
    dsimp only [E]
    rw [← pderiv_jacobiHankelEntrySeries k N a b t (j + 1) q,
      ← pderiv_jacobiHankelEntrySeries k N a b t j q,
      mul_sub, map_sub, coeff_X_mul_pderiv, coeff_X_mul_pderiv, mul_sub]
  simp only [(coeff α).map_add, map_sum, coeff_C_mul, hQ]
  have hSum (u v : ℝ) :
      (∑ q : Fin k, ((q.val + 2 : ℕ) : ℝ) * ((α q : ℝ) * (v - u))) =
        (insertionWeight (fun q => α q) : ℝ) * (v - u) := by
    unfold insertionWeight
    push_cast
    rw [Finset.sum_mul]
    exact sum_congr rfl (fun q _ => by ring)
  rw [hSum]
  let W := insertionWeight (fun q => α q)
  let D := ∏ q : Fin k, ((α q).factorial : ℝ)
  change t * (jacobiHankelEntry N a b (j + 2 + W) t / D) =
    (a + 2 * (N : ℝ) + b - 1 - j) * (jacobiHankelEntry N a b (j + W) t / D) +
    (t - a - 2 * (N : ℝ) + 2 + j) * (jacobiHankelEntry N a b (j + 1 + W) t / D) +
    (W : ℝ) * (jacobiHankelEntry N a b (j + 1 + W) t / D - jacobiHankelEntry N a b (j + W) t / D)
  have h := jacobiHankelEntry_recurrence N a (j + W) hb ht
  rw [add_right_comm j W 2, add_right_comm j W 1, Nat.cast_add] at h
  linear_combination h / D

/-- The formal determinant specializes the pinned shifted-Hankel carrier
with the same reversed and padded column order as its real entries. -/
theorem jacobiHankelSeriesDet_eq_partition (k N : ℕ) (a b t : ℝ)
    (lam : ExchangeableArrays.HankelPartition) (hlen : lam.length ≤ N) :
    jacobiHankelSeriesDet k N a b t (fun j => lam.part (N - 1 - j.val)) =
      ExchangeableArrays.shiftedHankelDet (jacobiHankelEntrySeries k N a b t) N lam := by
  simp only [jacobiHankelSeriesDet, ExchangeableArrays.shiftedHankelDet,
    ExchangeableArrays.shiftedHankelMatrix, ite_eq_left hlen, ExchangeableArrays.shiftedHankelIndex, add_zero]

/-- The formal trace agrees with the pinned shifted-Hankel trace for the
same partition. -/
theorem jacobiHankelSeriesTrace_eq_partition (k N : ℕ) (a b t : ℝ)
    (lam : ExchangeableArrays.HankelPartition) (hlen : lam.length ≤ N) (r : ℕ) :
    jacobiHankelSeriesTrace k N a b t (fun j => lam.part (N - 1 - j.val)) r =
      ExchangeableArrays.shiftedHankelTrace (jacobiHankelEntrySeries k N a b t) N lam r := by
  simp only [jacobiHankelSeriesTrace, ExchangeableArrays.shiftedHankelTrace,
    ExchangeableArrays.shiftedHankelMatrix, ite_eq_left hlen, ExchangeableArrays.shiftedHankelIndex, add_zero]


/-- A common change of scale in the higher times contributes one factor
for each higher derivative. -/
theorem jacobiHankelFactorialCoeff_rescale {k : ℕ}
    (n : Fin k → ℕ) (c : ℝ) (p : MvPowerSeries (Fin k) ℝ) :
    jacobiHankelFactorialCoeff n (rescale (fun _ => c) p) =
      c ^ (∑ q, n q) * jacobiHankelFactorialCoeff n p := by
  unfold jacobiHankelFactorialCoeff
  rw [coeff_rescale, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [jacobiHankelMultiIndex_apply, Finset.prod_pow_eq_pow_sum, mul_left_comm]

/-- Substitute the rank scale in all times. The mixed Hankel numerator
then carries the rank factor (N^{-2\sum_q n_q}) of (7). -/
theorem jacobiHankelFactorialCoeff_scaledSeriesDet_unshifted {k N : ℕ}
    (a b t : ℝ) (n : Fin k → ℕ) :
    jacobiHankelFactorialCoeff n
      (rescale (fun _ => ((N : ℝ) ^ 2)⁻¹)
        (jacobiHankelSeriesDet k N a b (t / (N : ℝ) ^ 2) (fun _ => 0))) =
      jacobiMixedHankel N a b (t / (N : ℝ) ^ 2) n / (N : ℝ) ^ (2 * ∑ q, n q) := by
  rw [jacobiHankelFactorialCoeff_rescale, jacobiHankelFactorialCoeff_seriesDet_unshifted,
    inv_pow, ← pow_mul]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

end SymplecticOrthogonal
