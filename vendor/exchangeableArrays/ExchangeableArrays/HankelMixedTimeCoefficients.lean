module

public import ExchangeableArrays.HankelTwoTimeCoefficients
public import ExchangeableArrays.HankelTraceMultinomial
public import ExchangeableArrays.FormalTimeInverse

/-! Formal mixed coefficient extraction for Proposition 4.15. -/

@[expose] public section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays

noncomputable section

private theorem unroll_normalize {R : Type*} [CommSemiring R] (a : R) (V : ℕ → R)
    (hV : ∀ i, a^i*V i = 1) (m : ℕ) (T : R) (D : ℕ → R) (E : R)
    (h : a^m*T = (∑ i ∈ range m, a^(m-1-i)*D i)+E) :
    T = (∑ i ∈ range m, V (i+1)*D i)+V m*E := by
  have hU : IsUnit (a^m) := isUnit_iff_exists_inv.mpr ⟨V m, hV m⟩
  apply hU.mul_left_cancel
  rw [h, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hPow : a^m = a^(m-1-i)*a^(i+1) := by
      rw [← pow_add]
      congr 1
      have := mem_range.mp hi
      omega
    rw [hPow, mul_assoc, ← mul_assoc (a^(i+1)), hV i.succ, one_mul]
  · rw [← mul_assoc, hV m, one_mul]

private theorem formalHankelTimeDenominator_inverse (l : ℕ) (t : ℂ) (ht : t ≠ 0)
    (n : ℕ) :
    (formalHankelTimeDenominator l t)^n *
      (C ((2 : ℂ)⁻¹^n) * formalTimeInversePower 0 t n) = 1 := by
  have hDen : formalHankelTimeDenominator l t = C (2 : ℂ)*(C t + X 0) := by
    unfold formalHankelTimeDenominator
    rw [mul_add, ← map_mul, map_ofNat]
  rw [hDen, mul_pow, mul_mul_mul_comm, formalTimeInversePower_mul 0 t ht, mul_one,
    ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow,
    map_one]

private theorem monomial_prod {I J : Type*} (s : Finset I) (β : I → J →₀ ℕ) (w : I → ℂ) :
    (∏ p ∈ s, monomial (β p) (w p)) = monomial (∑ p ∈ s, β p) (∏ p ∈ s, w p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero_eq_C_apply]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, Finset.prod_insert hp, ih,
      monomial_mul_monomial]

private theorem monomial_weightedX_pow {J : Type*} (x : J) (w : ℂ) (e : ℕ) :
    (C w * X x)^e = monomial (Finsupp.single x e) (w^e) := by
  rw [mul_pow, X_pow_eq, ← map_pow, ← monomial_zero_eq_C_apply, monomial_mul_monomial,
    zero_add, mul_one]

/-- The exponent transported from counts of the printed time labels to the
coordinates of the formal determinant. -/
def hankelTimeCoordinate (l n : ℕ) : Fin (l+1) := Fin.ofNat (l+1) (n-2)

private theorem hankelTimeCoordinate_val (l n : ℕ) (hn : n ∈ Icc 2 (l+2)) :
    (hankelTimeCoordinate l n).val = n-2 := by
  have h := mem_Icc.mp hn
  exact Nat.mod_eq_of_lt (by omega)

private theorem hankelTimeCoordinate_inj {l n m : ℕ} (hn : n ∈ Icc 2 (l+2))
    (hm : m ∈ Icc 2 (l+2)) (h : hankelTimeCoordinate l n = hankelTimeCoordinate l m) :
    n = m := by
  have he := congrArg Fin.val h
  rw [hankelTimeCoordinate_val l n hn, hankelTimeCoordinate_val l m hm] at he
  have hn' := (mem_Icc.mp hn).1
  have hm' := (mem_Icc.mp hm).1
  omega

private theorem hankelTimeCoordinate_last (l : ℕ) :
    hankelTimeCoordinate l (l+2) = Fin.last l := by
  apply Fin.ext
  rw [hankelTimeCoordinate_val l _ (mem_Icc.mpr ⟨by omega, le_rfl⟩), Fin.val_last]
  omega

private theorem hankelTimeCoordinate_zero (l : ℕ) : hankelTimeCoordinate l 2 = 0 := rfl

private def formalAdjacentEquiv (l : ℕ) : Fin l ≃ ↥(Icc 3 (l+2)) where
  toFun j := ⟨j.val+3, mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩⟩
  invFun q := ⟨q.val-3, by have := mem_Icc.mp q.property; omega⟩
  left_inv j := Fin.ext (by simp)
  right_inv q := Subtype.ext (by have := (mem_Icc.mp q.property).1; dsimp; omega)

private theorem hankelShiftWordSum_equiv {I J R : Type*} [Fintype I] [Fintype J]
    [CommSemiring R] (e : I ≃ J) (δ : J → ℕ) (c : J → R) (F : ℕ → R) (i r : ℕ) :
    hankelShiftWordSum (δ ∘ e) (c ∘ e) F i r = hankelShiftWordSum δ c F i r := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    rw [hankelShiftWordSum_succ, hankelShiftWordSum_succ]
    apply Fintype.sum_equiv e
    intro j
    dsimp only [Function.comp_apply]
    rw [ih]

private theorem formalHankelStepCoefficient_adjacent (l : ℕ) (p : Fin l) :
    formalHankelStepCoefficient l (.inl p) =
      C ((p.val+2 : ℕ) : ℂ) * X (hankelTimeCoordinate l (p.val+2)) -
        C ((p.val+3 : ℕ) : ℂ) * X (hankelTimeCoordinate l (p.val+3)) := by
  have hl₁ : hankelTimeCoordinate l (p.val+2) = p.castSucc := by
    apply Fin.ext
    rw [hankelTimeCoordinate_val l _ (mem_Icc.mpr ⟨by omega, by have := p.isLt; omega⟩)]
    simp
  have hl₂ : hankelTimeCoordinate l (p.val+3) = p.succ := by
    apply Fin.ext
    rw [hankelTimeCoordinate_val l _ (mem_Icc.mpr ⟨by omega, by have := p.isLt; omega⟩),
      Fin.val_succ]
    omega
  simp only [formalHankelStepCoefficient, Sum.elim_inl, formalTimeMonomial, Fin.val_castSucc,
    Fin.val_succ, ← map_natCast C, hl₁, hl₂]

private theorem formalHankelStepCoefficient_last (l : ℕ) :
    formalHankelStepCoefficient l (.inr ()) = C ((l+2 : ℕ) : ℂ) * X (Fin.last l) := by
  simp only [formalHankelStepCoefficient, Sum.elim_inr, formalTimeMonomial, Fin.val_last,
    map_natCast]

/-- The monomial exponent for the adjacent counts `h` and `j`
additional occurrences of the final letter. -/
def hankelCountedExponent (l : ℕ) (h : ℕ → ℕ) (j : ℕ) : Fin (l+1) →₀ ℕ :=
  Finsupp.single (Fin.last l) j +
    ∑ n ∈ Icc 2 (l+2), Finsupp.single (hankelTimeCoordinate l n) (h n)

/-- The degree weights contributed by the time numerals in (47). -/
def hankelCountedWeight (l : ℕ) (h : ℕ → ℕ) (j : ℕ) : ℂ :=
  ((l+2 : ℕ) : ℂ)^j * ∏ n ∈ Icc 2 (l+2), (n : ℂ)^h n

theorem hankelCountedExponent_apply (l : ℕ) (h : ℕ → ℕ) (j : ℕ) (x : Fin (l+1)) :
    hankelCountedExponent l h j x = h (x.val+2) +
      if x = Fin.last l then j else 0 := by
  have hx : x.val+2 ∈ Icc 2 (l+2) := mem_Icc.mpr ⟨by omega, by have := x.isLt; omega⟩
  have hxc : hankelTimeCoordinate l (x.val+2) = x := by
    apply Fin.ext
    rw [hankelTimeCoordinate_val l _ hx, Nat.add_sub_cancel]
  unfold hankelCountedExponent
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single (x.val+2)]
  · rw [ite_eq_left hxc]
    by_cases he : x = Fin.last l
    · rw [he]
      simp only [ite_true, add_comm]
    · rw [ite_eq_right (Ne.symm he), ite_eq_right he, zero_add, add_zero]
  · intro n hn hne
    rw [ite_eq_right (fun he => hne (hankelTimeCoordinate_inj hn hx (he.trans hxc.symm)))]
  · exact fun hh => (hh hx).elim

theorem hankelCountedExponent_degree (l : ℕ) (h : ℕ → ℕ) (j : ℕ) :
    (hankelCountedExponent l h j).degree = j + ∑ n ∈ Icc 2 (l+2), h n := by
  simp [hankelCountedExponent, map_sum, Finsupp.degree_single]

private theorem hankelTimeMonomial_product (l : ℕ) (h : ℕ → ℕ) (j : ℕ) :
    (C ((l+2 : ℕ) : ℂ) * X (Fin.last l))^j *
      (∏ n ∈ Icc 2 (l+2), (C (n : ℂ) * X (hankelTimeCoordinate l n)) ^ h n) =
        monomial (hankelCountedExponent l h j) (hankelCountedWeight l h j) := by
  simp only [monomial_weightedX_pow, monomial_prod, monomial_mul_monomial,
    hankelCountedExponent, hankelCountedWeight]

private theorem formal_adjacent_coefficient_eq (l : ℕ)
    (p : HankelAdjacentLetter (l+2)) :
    (if p.2 then -(C (p.1.val : ℂ) * X (hankelTimeCoordinate l p.1.val))
      else C ((p.1.val-1 : ℕ) : ℂ) * X (hankelTimeCoordinate l (p.1.val-1))) =
      C ((-1 : ℂ)^(if p.2 then 1 else 0 : ℕ)) *
        (C (hankelAdjacentLetterTime (l+2) p : ℂ) *
          X (hankelTimeCoordinate l (hankelAdjacentLetterTime (l+2) p))) := by
  obtain ⟨q,b⟩ := p
  cases b <;> simp [hankelAdjacentLetterTime]

private theorem formal_multinomial_signed (l i : ℕ) (a : HankelAdjacentLetter (l+2) → ℕ)
    (ha : a ∈ (Finset.univ : Finset (HankelAdjacentLetter (l+2))).piAntidiag i) :
    ((Nat.multinomial Finset.univ a : ℕ) : MvPowerSeries (Fin (l+1)) ℂ) *
      (∏ p : HankelAdjacentLetter (l+2),
        (if p.2 then -(C (p.1.val : ℂ) * X (hankelTimeCoordinate l p.1.val))
          else C ((p.1.val-1 : ℕ) : ℂ) * X (hankelTimeCoordinate l (p.1.val-1))) ^ a p) =
      C (hankelAdjacentSignedFactor (l+2) i a) *
        ∏ n ∈ Icc 2 (l+2), (C (n : ℂ) * X (hankelTimeCoordinate l n)) ^
          hankelAdjacentTimeCount (l+2) a n := by
  have hf : (∏ p : HankelAdjacentLetter (l+2), ((a p).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by exact_mod_cast Nat.factorial_ne_zero (a p)
  have hfac : (Nat.multinomial (Finset.univ : Finset (HankelAdjacentLetter (l+2))) a : ℂ) =
      (i.factorial : ℂ) / ∏ p : HankelAdjacentLetter (l+2), ((a p).factorial : ℂ) := by
    apply (eq_div_iff hf).mpr
    rw [mul_comm]
    have h := Nat.multinomial_spec (Finset.univ : Finset (HankelAdjacentLetter (l+2))) a
    rw [(Finset.mem_piAntidiag.mp ha).1] at h
    exact_mod_cast h
  have hS : (∑ p : HankelAdjacentLetter (l+2), (if p.2 then 1 else 0 : ℕ) * a p) =
      hankelAdjacentNegativeCount (l+2) a := by
    rw [Fintype.sum_prod_type]
    simp [hankelAdjacentNegativeCount]
  have hP (p : HankelAdjacentLetter (l+2)) :
      (if p.2 then -(C (p.1.val : ℂ) * X (hankelTimeCoordinate l p.1.val))
        else C ((p.1.val-1 : ℕ) : ℂ) * X (hankelTimeCoordinate l (p.1.val-1))) ^ a p =
        C ((-1 : ℂ)^((if p.2 then 1 else 0 : ℕ)*a p)) *
          (C (hankelAdjacentLetterTime (l+2) p : ℂ) *
            X (hankelTimeCoordinate l (hankelAdjacentLetterTime (l+2) p))) ^ a p := by
    rw [formal_adjacent_coefficient_eq, mul_pow, ← map_pow, ← pow_mul]
  simp_rw [hP]
  rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_pow_eq_pow_sum, hS,
    ← map_natCast C, ← mul_assoc, ← map_mul, hfac,
    prod_hankelAdjacentTimeCount (l+2)
      (fun n => C (n : ℂ) * X (hankelTimeCoordinate l n)) a]
  congr 2
  unfold hankelAdjacentSignedFactor
  ring

private theorem formal_adjacent_word (l i r : ℕ) (F : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :
    hankelShiftWordSum (fun j : Fin l => j.val+1)
      (fun j => formalHankelStepCoefficient l (.inl j)) F i r =
      ∑ a ∈ (Finset.univ : Finset (HankelAdjacentLetter (l+2))).piAntidiag i,
        (C (hankelAdjacentSignedFactor (l+2) i a) *
          ∏ n ∈ Icc 2 (l+2), (C (n : ℂ) * X (hankelTimeCoordinate l n)) ^
            hankelAdjacentTimeCount (l+2) a n) *
          F (r+∑ p : HankelAdjacentLetter (l+2), (p.1.val-2)*a p) := by
  let e := formalAdjacentEquiv l
  let δ (q : ↥(Icc 3 (l+2))) := q.val-2
  let A (q : ↥(Icc 3 (l+2))) := C ((q.val-1 : ℕ) : ℂ) * X (hankelTimeCoordinate l (q.val-1))
  let B (q : ↥(Icc 3 (l+2))) := C (q.val : ℂ) * X (hankelTimeCoordinate l q.val)
  have hδ : (fun j : Fin l => j.val+1) = δ ∘ e := by
    funext j
    change j.val+1 = j.val+3-2
    omega
  have hc : (fun j : Fin l => formalHankelStepCoefficient l (.inl j)) =
      (fun q => A q-B q) ∘ e := by
    funext j
    rw [formalHankelStepCoefficient_adjacent]
    change _ = C ((j.val+3-1 : ℕ) : ℂ) * X (hankelTimeCoordinate l (j.val+3-1)) -
      C ((j.val+3 : ℕ) : ℂ) * X (hankelTimeCoordinate l (j.val+3))
    rw [show j.val+3-1 = j.val+2 by omega]
  rw [hδ, hc, hankelShiftWordSum_equiv, hankelShiftWordSum_sub_split,
    hankelShiftWordSum_eq_multinomial]
  apply Finset.sum_congr rfl
  intro a ha
  rw [formal_multinomial_signed l i a ha]

/-- The grouped translation sum, with each term's entire monomial
exponent and scalar weight displayed. -/
theorem formalHankelWordSum_eq_counted (l i r : ℕ)
    (F : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :
    (∑ j ∈ range (i+1), (i.choose j : MvPowerSeries (Fin (l+1)) ℂ) *
      formalHankelStepCoefficient l (.inr ())^j *
      hankelShiftWordSum (fun p : Fin l => p.val+1)
        (fun p => formalHankelStepCoefficient l (.inl p)) F (i-j) (r+j*(l+1))) =
      ∑ j ∈ range (i+1),
        ∑ a ∈ (Finset.univ : Finset (HankelAdjacentLetter (l+2))).piAntidiag (i-j),
          monomial (hankelCountedExponent l (hankelAdjacentTimeCount (l+2) a) j)
            ((i.choose j : ℂ) * hankelAdjacentSignedFactor (l+2) (i-j) a *
              hankelCountedWeight l (hankelAdjacentTimeCount (l+2) a) j) *
            F (r+j*(l+1)+∑ p : HankelAdjacentLetter (l+2), (p.1.val-2)*a p) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [formal_adjacent_word, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [formalHankelStepCoefficient_last]
  let h := hankelAdjacentTimeCount (l+2) a
  let B := C ((l+2 : ℕ) : ℂ) * X (Fin.last l)
  let W := ∏ n ∈ Icc 2 (l+2), (C (n : ℂ) * X (hankelTimeCoordinate l n)) ^ h n
  let f := hankelAdjacentSignedFactor (l+2) (i-j) a
  let G := F (r+j*(l+1)+∑ p : HankelAdjacentLetter (l+2), (p.1.val-2)*a p)
  change (i.choose j : MvPowerSeries (Fin (l+1)) ℂ)*B^j*((C f*W)*G) =
    monomial (hankelCountedExponent l h j) ((i.choose j : ℂ)*f*hankelCountedWeight l h j)*G
  rw [← map_natCast C]
  calc
    _ = C ((i.choose j : ℂ)*f)*(B^j*W)*G := by rw [map_mul]; ring
    _ = _ := by
      rw [show B^j*W = _ from hankelTimeMonomial_product l h j,
        ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add]

/-- The factorial-scaled coefficient giving the derivative at zero higher times. -/
def hankelFactorialCoefficient {J : Type*} [Fintype J] (α : J →₀ ℕ) :
    MvPowerSeries J ℂ →ₗ[ℂ] ℂ :=
  (∏ x, ((α x).factorial : ℂ)) • coeff α

theorem hankelFactorialCoefficient_apply {J : Type*} [Fintype J] (α : J →₀ ℕ)
    (F : MvPowerSeries J ℂ) :
    hankelFactorialCoefficient α F = (∏ x, ((α x).factorial : ℂ))*coeff α F := rfl

private theorem product_factorials_sub {J : Type*} [Fintype J] (α β : J →₀ ℕ) (hβ : β ≤ α) :
    (∏ x, ((α x).factorial : ℂ)) =
      (∏ x, ((α x).descFactorial (β x) : ℂ)) * ∏ x, (((α-β) x).factorial : ℂ) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  have h := Finsupp.le_def.mp hβ x
  simp only [Finsupp.tsub_apply, ← Nat.cast_mul, Nat.mul_comm ((α x).descFactorial (β x)),
    Nat.factorial_mul_descFactorial h]

private theorem product_descFactorial_single {J : Type*} [Fintype J] [DecidableEq J]
    (α : J →₀ ℕ) (x : J) (e : ℕ) :
    (∏ y, ((α y).descFactorial (Finsupp.single x e y) : ℂ)) =
      ((α x).descFactorial e : ℂ) := by
  rw [← Fintype.prod_ite_eq x (fun y => ((α y).descFactorial e : ℂ))]
  apply Finset.prod_congr rfl
  intro y _
  by_cases h : x = y <;> simp [h]

/-- The coefficient contribution from a degree-i translation monomial.
The exponent e comes from the inverse in the second-time variable. -/
def hankelMixedForcingJet (l : ℕ) (t : ℂ) (i : ℕ) (α β : Fin (l+1) →₀ ℕ)
    (F : MvPowerSeries (Fin (l+1)) ℂ) : ℂ :=
  if β ≤ α then
    ((2 : ℂ)⁻¹^(i+1)) * (∏ x, ((α x).descFactorial (β x) : ℂ)) *
      ∑ e ∈ range ((α-β) 0+1),
        (((α-β) 0).descFactorial e : ℂ) *
          (((i+e).choose i : ℂ)*(-1 : ℂ)^e/t^(i+1+e)) *
          hankelFactorialCoefficient (α-β-Finsupp.single 0 e) F
  else 0

private theorem factorialCoeff_normalizedMonomial (l : ℕ) (t : ℂ) (i : ℕ)
    (α β : Fin (l+1) →₀ ℕ) (c : ℂ) (F : MvPowerSeries (Fin (l+1)) ℂ) :
    hankelFactorialCoefficient α
      ((C ((2 : ℂ)⁻¹^(i+1)) * formalTimeInversePower 0 t (i+1)) * (monomial β c * F)) =
      c * hankelMixedForcingJet l t i α β F := by
  let v : MvPowerSeries (Fin (l+1)) ℂ := C ((2 : ℂ)⁻¹^(i+1))
  let U := formalTimeInversePower (0 : Fin (l+1)) t (i+1)
  have horder : (v*U)*(monomial β c*F) = v*(monomial β c*(U*F)) := by ring
  change hankelFactorialCoefficient α ((v*U)*(monomial β c*F)) = _
  rw [horder, hankelFactorialCoefficient_apply, coeff_C_mul, coeff_monomial_mul]
  unfold hankelMixedForcingJet
  by_cases hβ : β ≤ α
  · simp only [hβ, ite_true, U]
    rw [coeff_formalTimeInversePower_mul, product_factorials_sub α β hβ]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have heβ : Finsupp.single (0 : Fin (l+1)) e ≤ α-β :=
      Finsupp.single_le_iff.mpr (by simp only [mem_range] at he; omega)
    rw [product_factorials_sub (α-β) (Finsupp.single 0 e) heβ,
      product_descFactorial_single, hankelFactorialCoefficient_apply]
    ring
  · simp [hβ]

private theorem hankelCountedExponent_degree_of_mem (l i j : ℕ) (hj : j ∈ range (i+1))
    (a : HankelAdjacentLetter (l+2) → ℕ)
    (ha : a ∈ (Finset.univ : Finset (HankelAdjacentLetter (l+2))).piAntidiag (i-j)) :
    (hankelCountedExponent l (hankelAdjacentTimeCount (l+2) a) j).degree = i := by
  rw [hankelCountedExponent_degree, sum_hankelAdjacentTimeCount, (mem_piAntidiag.mp ha).1]
  have := mem_range.mp hj
  omega

/-- The contribution from one depth in signed adjacent-letter counts. -/
def hankelMixedTraceDepth (l r i : ℕ) (t : ℂ) (α : Fin (l+1) →₀ ℕ)
    (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) : ℂ :=
  ∑ j ∈ range (i+1),
    ∑ a ∈ (Finset.univ : Finset (HankelAdjacentLetter (l+2))).piAntidiag (i-j),
      let h := hankelAdjacentTimeCount (l+2) a
      (i.choose j : ℂ) * hankelAdjacentSignedFactor (l+2) (i-j) a *
        hankelCountedWeight l h j *
        hankelMixedForcingJet l t i α (hankelCountedExponent l h j)
          (D (r+j*(l+1)+∑ p : HankelAdjacentLetter (l+2), (p.1.val-2)*a p))

/-- The finite mixed-time sum in signed adjacent-letter counts. -/
def hankelMixedTraceExpansion (l r : ℕ) (t : ℂ) (α : Fin (l+1) →₀ ℕ)
    (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) : ℂ :=
  ∑ i ∈ range (α.degree+1), hankelMixedTraceDepth l r i t α D

/-- The formal finite trace expansion through the total degree of the target
coefficient. The term at the next depth has zero coefficient. -/
theorem integerLaguerreFormalTrace_eq_mixedTimeExpansion (l N d r : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (ht : t ≠ 0) (α : Fin (l+1) →₀ ℕ) :
    let ψ := fun u => integerLaguerreJet (l+1) N d u t
    let T := shiftedHankelTrace ψ N lam
    let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
    hankelFactorialCoefficient α (T (r+2)) = hankelMixedTraceExpansion l r t α D := by
  let ψ := fun u => integerLaguerreJet (l+1) N d u t
  let T := shiftedHankelTrace ψ N lam
  let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
  let m := α.degree+1
  let V (i : ℕ) : MvPowerSeries (Fin (l+1)) ℂ := C ((2 : ℂ)⁻¹^i)*formalTimeInversePower 0 t i
  let W (i : ℕ) (F : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :=
    ∑ j ∈ range (i+1),
      ∑ a ∈ (Finset.univ : Finset (HankelAdjacentLetter (l+2))).piAntidiag (i-j),
        let h := hankelAdjacentTimeCount (l+2) a
        monomial (hankelCountedExponent l h j) ((i.choose j : ℂ) *
          hankelAdjacentSignedFactor (l+2) (i-j) a * hankelCountedWeight l h j) *
          F (r+j*(l+1)+∑ p : HankelAdjacentLetter (l+2), (p.1.val-2)*a p)
  have h := integerLaguerreFormalTrace_unroll_grouped l N d m r hN lam t
  dsimp only at h
  simp_rw [formalHankelWordSum_eq_counted] at h
  have hNrm := unroll_normalize (formalHankelTimeDenominator l t) V
    (formalHankelTimeDenominator_inverse l t ht) m (T (r+2)) (fun i => W i D)
    (W m (fun u => T (u+2))) h
  have hRem : hankelFactorialCoefficient α (V m * W m (fun u => T (u+2))) = 0 := by
    simp only [W, Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro a ha
    let β := hankelCountedExponent l (hankelAdjacentTimeCount (l+2) a) j
    have hβ : ¬ β ≤ α := by
      intro he
      have hd := Finsupp.degree_mono he
      change (hankelCountedExponent l (hankelAdjacentTimeCount (l+2) a) j).degree ≤ α.degree at hd
      rw [hankelCountedExponent_degree_of_mem l m j hj a ha] at hd
      exact (Nat.not_succ_le_self _ hd)
    have hZ (c : ℂ) (F : MvPowerSeries (Fin (l+1)) ℂ) :
        hankelFactorialCoefficient α (V m*(monomial β c*F)) = 0 := by
      rw [show V m*(monomial β c*F) = monomial β c*(V m*F) by ring,
        hankelFactorialCoefficient_apply, coeff_monomial_mul, ite_eq_right hβ, mul_zero]
    apply hZ
  change hankelFactorialCoefficient α (T (r+2)) = _
  rw [hNrm, map_add, hRem, add_zero]
  simp only [W, V, m, D, ψ, Finset.mul_sum, map_sum, factorialCoeff_normalizedMonomial,
    hankelMixedTraceExpansion, hankelMixedTraceDepth]

theorem hankelFactorialCoefficient_pderiv {J : Type*} [Fintype J] [DecidableEq J]
    (α : J →₀ ℕ) (q : J) (F : MvPowerSeries J ℂ) :
    hankelFactorialCoefficient α (pderiv q F) =
      hankelFactorialCoefficient (α+Finsupp.single q 1) F := by
  have hF := product_factorials_sub (α+Finsupp.single q 1) (Finsupp.single q 1)
    (le_add_left le_rfl)
  rw [add_tsub_cancel_right, product_descFactorial_single, Nat.descFactorial_one] at hF
  have hq : (((α+Finsupp.single q 1 : J →₀ ℕ) q : ℕ) : ℂ) = (α q : ℂ)+1 := by simp
  rw [hq] at hF
  rw [hankelFactorialCoefficient_apply, hankelFactorialCoefficient_apply, hF, coeff_pderiv]
  ring

theorem hankelFactorialCoefficient_C_mul {J : Type*} [Fintype J] (α : J →₀ ℕ)
    (c : ℂ) (F : MvPowerSeries J ℂ) :
    hankelFactorialCoefficient α (C c*F) = c*hankelFactorialCoefficient α F := by
  rw [hankelFactorialCoefficient_apply, hankelFactorialCoefficient_apply, coeff_C_mul]
  ring

/-- Proposition 4.15 in signed adjacent-letter counts, for any positive
mixed order. The selected differentiation time is q and the other
derivative orders are α. The denominator convolution automatically
specializes when α has no second-time derivative. -/
theorem integerLaguerreFormalDet_eq_mixedTimeExpansion (l N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (ht : t ≠ 0)
    (q : Fin (l+1)) (α : Fin (l+1) →₀ ℕ) :
    let ψ := fun u => integerLaguerreJet (l+1) N d u t
    let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
    hankelFactorialCoefficient (α+Finsupp.single q 1) (shiftedHankelDet ψ N lam) =
      (N : ℂ)⁻¹ * hankelMixedTraceExpansion l q.val t α D := by
  let ψ := fun u => integerLaguerreJet (l+1) N d u t
  let T := shiftedHankelTrace ψ N lam
  let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
  let H := shiftedHankelDet ψ N lam
  have hT := integerLaguerreFormalTrace_eq_mixedTimeExpansion l N d q.val hN lam t ht α
  change hankelFactorialCoefficient α (T (q.val+2)) = _ at hT
  have hD := integerLaguerreFormalDet_pderiv (l+1) N d hN lam t q
  change C (N : ℂ)*pderiv q H = T (q.val+2) at hD
  rw [← hD, hankelFactorialCoefficient_C_mul, hankelFactorialCoefficient_pderiv] at hT
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  change hankelFactorialCoefficient (α+Finsupp.single q 1) H =
    (N : ℂ)⁻¹ * hankelMixedTraceExpansion l q.val t α D
  rw [← hT, ← mul_assoc, inv_mul_cancel₀ hNc, one_mul]

/-- The index set for the independent interior negative counts of (59). -/
abbrev HankelInteriorTimes (k : ℕ) := ↥(Icc 3 (k-1))

private abbrev HankelPrintedCountIndex (k i : ℕ) :=
  Σ h : ↥((Icc 2 k).piAntidiag i), (n : HankelInteriorTimes k) → Fin (h.val n.val+1)

private def hankelPackCounts (k i : ℕ)
    (a : ↥((Finset.univ : Finset (HankelAdjacentLetter k)).piAntidiag i)) :
    HankelPrintedCountIndex k i := by
  let h := hankelAdjacentTimeCount k a.val
  have hs : h ∈ (Icc 2 k).piAntidiag i := by
    refine mem_piAntidiag.mpr ⟨?_, ?_⟩
    · exact (sum_hankelAdjacentTimeCount k a.val).trans (mem_piAntidiag.mp a.property).1
    · intro n hn
      by_contra hbad
      have hp : n+1 ∉ Icc 3 k := fun he => hbad
        (mem_Icc.mpr ⟨by have := (mem_Icc.mp he).1; omega,
          by have := (mem_Icc.mp he).2; omega⟩)
      have hm : n ∉ Icc 3 k := fun he => hbad
        (mem_Icc.mpr ⟨by have := (mem_Icc.mp he).1; omega, (mem_Icc.mp he).2⟩)
      exact hn (by simp [h, hankelAdjacentTimeCount, hankelAdjacentPositiveAt,
        hankelAdjacentNegativeAt, hp, hm])
  refine ⟨⟨h,hs⟩, fun n => ⟨hankelAdjacentNegativeAt k a.val n.val, ?_⟩⟩
  dsimp [h, hankelAdjacentTimeCount]
  omega

private theorem hankelPackCounts_bijective (k i : ℕ) (hk : 3 ≤ k) :
    Function.Bijective (hankelPackCounts k i) := by
  constructor
  · intro a b he
    apply Subtype.ext
    apply hankelAdjacent_counts_injective k
    · exact congrArg (fun z : HankelPrintedCountIndex k i => z.1.val) he
    · intro n hn
      exact congrArg (fun z : HankelPrintedCountIndex k i => (z.2 ⟨n,hn⟩).val) he
  · intro z
    let b (n : ℕ) := if hn : n ∈ Icc 3 (k-1) then (z.2 ⟨n,hn⟩).val else 0
    have hb n (hn : n ∈ Icc 3 (k-1)) : b n ≤ z.1.val n := by
      simpa only [b, dite_eq_left hn] using Nat.le_of_lt_succ (z.2 ⟨n,hn⟩).isLt
    obtain ⟨a, ha, _⟩ := existsUnique_hankelAdjacent_counts k i hk z.1.val b z.1.property hb
      (fun n hn => by simp only [b, dite_eq_right hn])
    refine ⟨⟨a,ha.1⟩, ?_⟩
    have h : (hankelPackCounts k i ⟨a,ha.1⟩).1 = z.1 := Subtype.ext ha.2.1
    apply Sigma.ext h
    have hExt {x y : ↥((Icc 2 k).piAntidiag i)} (e : x = y)
        (f : (n : HankelInteriorTimes k) → Fin (x.val n.val+1))
        (g : (n : HankelInteriorTimes k) → Fin (y.val n.val+1))
        (he : ∀ n, (f n).val = (g n).val) : HEq f g := by
      subst y
      exact heq_of_eq (funext fun n => Fin.ext (he n))
    refine hExt h _ _ (fun n => ?_)
    change hankelAdjacentNegativeAt k a n.val = (z.2 n).val
    rw [ha.2.2 n.val n.property]
    simp only [b, dite_eq_left n.property]

/-- Reindex any summand depending on the total counts and the interior
negative counts by the two nested finite sums of (59). -/
theorem sum_hankelAdjacentCounts_eq_nested {R : Type*} [AddCommMonoid R]
    (k i : ℕ) (hk : 3 ≤ k) (F : (ℕ → ℕ) → (HankelInteriorTimes k → ℕ) → R) :
    (∑ a ∈ (Finset.univ : Finset (HankelAdjacentLetter k)).piAntidiag i,
      F (hankelAdjacentTimeCount k a) (fun n => hankelAdjacentNegativeAt k a n.val)) =
      ∑ h : ↥((Icc 2 k).piAntidiag i),
        ∑ b : (n : HankelInteriorTimes k) → Fin (h.val n.val+1),
          F h.val (fun n => (b n).val) := by
  let e := Equiv.ofBijective (hankelPackCounts k i) (hankelPackCounts_bijective k i hk)
  rw [← Finset.sum_coe_sort, ← Fintype.sum_sigma']
  apply Fintype.sum_equiv e
  intro a
  have he : e a = hankelPackCounts k i a := rfl
  rw [he]
  rfl

/-- The signed factorial from (59), with i the adjacent-letter count. -/
def hankelPrintedAdjacentFactor (k i : ℕ) (h : ℕ → ℕ) (b : HankelInteriorTimes k → ℕ) : ℂ :=
  (i.factorial : ℂ) * (-1 : ℂ)^((∑ n, b n) + h k) /
    (((h 2).factorial : ℂ) * ((h k).factorial : ℂ) *
      ∏ n, (((h n.val-b n).factorial : ℂ) * ((b n).factorial : ℂ)))

/-- The shift from the time totals and interior negative choices of (59). -/
def hankelPrintedAdjacentShift (k : ℕ) (h : ℕ → ℕ) (b : HankelInteriorTimes k → ℕ) : ℕ :=
  (∑ n ∈ Icc 2 (k-1), (n-1)*h n) + (k-2)*h k - ∑ n, b n

/-- Sum one translation depth over the two count levels of (59). The
function applied at each term takes its monomial exponent and its trace shift. -/
def hankelNestedDepthSum (l r i : ℕ) (F : (Fin (l+1) →₀ ℕ) → ℕ → ℂ) : ℂ :=
  ∑ j ∈ range (i+1),
    ∑ h : ↥((Icc 2 (l+2)).piAntidiag (i-j)),
      ∑ b : (n : HankelInteriorTimes (l+2)) → Fin (h.val n.val+1),
        (i.choose j : ℂ) * hankelPrintedAdjacentFactor (l+2) (i-j) h.val (fun n => (b n).val) *
          hankelCountedWeight l h.val j *
          F (hankelCountedExponent l h.val j)
            (r+j*(l+1)+hankelPrintedAdjacentShift (l+2) h.val (fun n => (b n).val))

/-- The contribution from one depth with the two count levels of (59). -/
def hankelMixedTraceNestedDepth (l r i : ℕ) (t : ℂ) (α : Fin (l+1) →₀ ℕ)
    (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) : ℂ :=
  hankelNestedDepthSum l r i (fun β u => hankelMixedForcingJet l t i α β (D u))

/-- The finite mixed-time sum with the two count levels written as in (59). -/
def hankelMixedTraceExpansionNested (l r : ℕ) (t : ℂ) (α : Fin (l+1) →₀ ℕ)
    (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) : ℂ :=
  ∑ i ∈ range (α.degree+1), hankelMixedTraceNestedDepth l r i t α D

theorem hankelMixedTraceDepth_eq_nested (l r i : ℕ) (hl : 0 < l)
    (t : ℂ) (α : Fin (l+1) →₀ ℕ) (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :
    hankelMixedTraceDepth l r i t α D = hankelMixedTraceNestedDepth l r i t α D := by
  have hk : 3 ≤ l+2 := by omega
  unfold hankelMixedTraceDepth hankelMixedTraceNestedDepth hankelNestedDepthSum
  apply Finset.sum_congr rfl
  intro j _
  let F (h : ℕ → ℕ) (b : HankelInteriorTimes (l+2) → ℕ) :=
    (i.choose j : ℂ) * hankelPrintedAdjacentFactor (l+2) (i-j) h b *
      hankelCountedWeight l h j *
      hankelMixedForcingJet l t i α (hankelCountedExponent l h j)
        (D (r+j*(l+1)+hankelPrintedAdjacentShift (l+2) h b))
  calc
    _ = ∑ a ∈ (Finset.univ : Finset (HankelAdjacentLetter (l+2))).piAntidiag (i-j),
        F (hankelAdjacentTimeCount (l+2) a) (fun n => hankelAdjacentNegativeAt (l+2) a n.val) := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [F, hankelPrintedAdjacentFactor, hankelPrintedAdjacentShift]
      rw [hankelAdjacentSignedFactor_eq_timeCounts (l+2) (i-j) hk a,
        hankelAdjacentTranslation_eq_timeCounts (l+2) hk a]
      simp only [Finset.sum_coe_sort]
      rw [← Finset.prod_subtype (Icc 3 (l+2-1)) (fun _ => Iff.rfl) (fun n =>
        ((hankelAdjacentTimeCount (l+2) a n-hankelAdjacentNegativeAt (l+2) a n).factorial : ℂ) *
          ((hankelAdjacentNegativeAt (l+2) a n).factorial : ℂ))]
    _ = _ := sum_hankelAdjacentCounts_eq_nested (l+2) (i-j) hk F

theorem hankelMixedTraceExpansion_eq_nested (l r : ℕ) (hl : 0 < l)
    (t : ℂ) (α : Fin (l+1) →₀ ℕ) (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :
    hankelMixedTraceExpansion l r t α D = hankelMixedTraceExpansionNested l r t α D := by
  unfold hankelMixedTraceExpansion hankelMixedTraceExpansionNested
  apply Finset.sum_congr rfl
  intro i _
  exact hankelMixedTraceDepth_eq_nested l r i hl t α D

/-- Proposition 4.15 for three or more times, with exactly the nested
adjacent-letter multiplicities used in (59). -/
theorem integerLaguerreFormalDet_eq_mixedTimeExpansionNested (l N d : ℕ) (hl : 0 < l)
    (hN : 0 < N) (lam : HankelPartition) (t : ℂ) (ht : t ≠ 0)
    (q : Fin (l+1)) (α : Fin (l+1) →₀ ℕ) :
    let ψ := fun u => integerLaguerreJet (l+1) N d u t
    let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
    hankelFactorialCoefficient (α+Finsupp.single q 1) (shiftedHankelDet ψ N lam) =
      (N : ℂ)⁻¹ * hankelMixedTraceExpansionNested l q.val t α D := by
  dsimp only
  rw [← hankelMixedTraceExpansion_eq_nested l q.val hl]
  exact integerLaguerreFormalDet_eq_mixedTimeExpansion l N d hN lam t ht q α

private theorem descFactorial_as_ratio (n i : ℕ) (hi : i ≤ n) :
    (n.descFactorial i : ℂ) = (n.factorial : ℂ)/((n-i).factorial : ℂ) := by
  have hf : ((n-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-i)
  apply (eq_div_iff hf).mpr
  rw [mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial hi

theorem hankelSecondTimeResidual_apply (l : ℕ) (α : Fin (l+1) →₀ ℕ)
    (u : ℕ) (hu : u ≤ α 0) (x : Fin (l+1)) :
    (α-Finsupp.single 0 (α 0-u) : Fin (l+1) →₀ ℕ) x =
      if x = 0 then u else α x := by
  by_cases hx : x = 0
  · subst x
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_sub_self hu, ite_true]
  · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hx, tsub_zero, ite_eq_right hx]

private theorem descFactorial_mul_inverseChoose (i z e : ℕ) (he : e ≤ z) :
    (z.descFactorial e : ℂ)*((i+e).choose i : ℂ) =
      (z.choose (z-e) : ℂ)*((i+e).factorial : ℂ)/(i.factorial : ℂ) := by
  have hi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  apply (eq_div_iff hi).mpr
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm he]
  have h : ((i+e).choose i : ℂ)*(i.factorial : ℂ)*(e.factorial : ℂ) =
      ((i+e).factorial : ℂ) := by
    rw [show (i+e).choose i = (i+e).choose e from Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i e
  rw [Nat.cast_mul, ← h]
  ring

/-- The forcing kernel with the second-time residual order as the summation
index and the binomial and factorial factors printed in (61). -/
def hankelMixedPrintedForcingJet (l : ℕ) (t : ℂ) (i : ℕ)
    (α β : Fin (l+1) →₀ ℕ) (F : MvPowerSeries (Fin (l+1)) ℂ) : ℂ :=
  let z := (α-β) 0
  if β ≤ α then
    (∏ x, ((α x).choose (β x) : ℂ)*((β x).factorial : ℂ))/(2 : ℂ)^(i+1) *
      ∑ u ∈ range (z+1),
        (z.choose u : ℂ) *
          (((i+(z-u)).factorial : ℂ)*(-1 : ℂ)^(z-u) /
            (t^(i+1+(z-u))*(i.factorial : ℂ))) *
          hankelFactorialCoefficient (α-β-Finsupp.single 0 (z-u)) F
  else 0

theorem hankelMixedForcingJet_eq_printed (l : ℕ) (t : ℂ) (i : ℕ)
    (α β : Fin (l+1) →₀ ℕ) (F : MvPowerSeries (Fin (l+1)) ℂ) :
    hankelMixedForcingJet l t i α β F = hankelMixedPrintedForcingJet l t i α β F := by
  let z := (α-β) 0
  let G (u : ℕ) :=
    (z.choose u : ℂ) *
      (((i+(z-u)).factorial : ℂ)*(-1 : ℂ)^(z-u)/(t^(i+1+(z-u))*(i.factorial : ℂ))) *
      hankelFactorialCoefficient (α-β-Finsupp.single 0 (z-u)) F
  change hankelMixedForcingJet l t i α β F =
    if β ≤ α then
      (∏ x, ((α x).choose (β x) : ℂ)*((β x).factorial : ℂ))/(2 : ℂ)^(i+1) *
        ∑ u ∈ range (z+1), G u
    else 0
  unfold hankelMixedForcingJet
  by_cases hβ : β ≤ α
  · simp only [hβ, ite_true]
    have hp : (∏ x, ((α x).descFactorial (β x) : ℂ)) =
        ∏ x, ((α x).choose (β x) : ℂ)*((β x).factorial : ℂ) := by
      apply Finset.prod_congr rfl
      intro x _
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
    rw [hp, inv_pow, div_eq_mul_inv, mul_comm ((2 : ℂ)^(i+1))⁻¹,
      ← Finset.sum_range_reflect G (z+1), Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    have hez : e ≤ z := by simp only [mem_range] at he; omega
    change (z.descFactorial e : ℂ) *
      (((i+e).choose i : ℂ)*(-1 : ℂ)^e/t^(i+1+e)) *
      hankelFactorialCoefficient (α-β-Finsupp.single 0 e) F = G (z-e)
    dsimp only [G]
    rw [Nat.sub_sub_self hez]
    calc
      _ = ((z.descFactorial e : ℂ)*((i+e).choose i : ℂ)) *
          (-1 : ℂ)^e/t^(i+1+e)*hankelFactorialCoefficient (α-β-Finsupp.single 0 e) F := by ring
      _ = _ := by rw [descFactorial_mul_inverseChoose i z e hez]; ring
  · simp [hβ]

/-- When the target has no second-time derivative, only the constant
coefficient of the inverse contributes. -/
theorem hankelMixedForcingJet_eq_laterTime (l : ℕ) (t : ℂ) (i : ℕ)
    (α β : Fin (l+1) →₀ ℕ) (hα : α 0 = 0) (F : MvPowerSeries (Fin (l+1)) ℂ) :
    hankelMixedForcingJet l t i α β F =
      if β ≤ α then
        (∏ x, ((α x).descFactorial (β x) : ℂ))/(2*t)^(i+1) *
          hankelFactorialCoefficient (α-β) F
      else 0 := by
  have hZ : (α-β) 0 = 0 := by simp [Finsupp.tsub_apply, hα]
  unfold hankelMixedForcingJet
  by_cases hβ : β ≤ α
  · simp only [hβ, ite_true, hZ, zero_add, sum_range_one, Nat.descFactorial_zero, Nat.cast_one,
      add_zero, Nat.choose_self, pow_zero, mul_one, one_mul, Finsupp.single_zero, tsub_zero,
      mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  · simp [hβ]

theorem hankelCountedExponent_le_iff (l j : ℕ) (h : ℕ → ℕ)
    (α : Fin (l+1) →₀ ℕ) :
    hankelCountedExponent l h j ≤ α ↔
      ∀ x : Fin (l+1), h (x.val+2) + (if x = Fin.last l then j else 0) ≤ α x := by
  rw [Finsupp.le_def]
  simp only [hankelCountedExponent_apply]

/-- Terms with a positive count at any undifferentiated earlier time vanish. -/
theorem hankelCountedEarlierTime_eq_zero (l j : ℕ) (h : ℕ → ℕ)
    (α : Fin (l+1) →₀ ℕ) (hα : hankelCountedExponent l h j ≤ α)
    (x : Fin (l+1)) (hx : α x = 0) : h (x.val+2) = 0 := by
  have hle := (hankelCountedExponent_le_iff l j h α).mp hα x
  omega

theorem hankelCountedWeight_eq_printed (l : ℕ) (h : ℕ → ℕ) (j : ℕ) :
    hankelCountedWeight l h j =
      ((l+2 : ℕ) : ℂ)^(j+h (l+2)) * ∏ n ∈ Icc 2 (l+1), (n : ℂ)^h n := by
  have hsplit : Icc 2 (l+2) = insert (l+2) (Icc 2 (l+1)) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  have hnot : l+2 ∉ Icc 2 (l+1) := by simp
  rw [hankelCountedWeight, hsplit, Finset.prod_insert hnot, pow_add]
  ring

private theorem hankelAdjacentTimeCount_zero (k : ℕ) :
    hankelAdjacentTimeCount k (0 : HankelAdjacentLetter k → ℕ) = 0 := by
  funext n
  unfold hankelAdjacentTimeCount hankelAdjacentPositiveAt hankelAdjacentNegativeAt
  split_ifs <;> simp

private theorem hankelAdjacentNegativeCount_zero (k : ℕ) :
    hankelAdjacentNegativeCount k (0 : HankelAdjacentLetter k → ℕ) = 0 := by
  simp [hankelAdjacentNegativeCount]

theorem hankelMixedTraceDepth_zero (l r : ℕ) (t : ℂ) (α : Fin (l+1) →₀ ℕ)
    (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :
    hankelMixedTraceDepth l r 0 t α D = hankelMixedForcingJet l t 0 α 0 (D r) := by
  simp [hankelMixedTraceDepth, hankelAdjacentSignedFactor, hankelAdjacentTimeCount_zero,
    hankelAdjacentNegativeCount_zero, hankelCountedWeight, hankelCountedExponent]

/-- Separate the zero-depth term from the positive-depth sum in Proposition 4.15. -/
theorem hankelMixedTraceExpansionNested_eq_head_add (l r : ℕ) (hl : 0 < l)
    (t : ℂ) (α : Fin (l+1) →₀ ℕ) (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :
    hankelMixedTraceExpansionNested l r t α D =
      hankelMixedForcingJet l t 0 α 0 (D r) +
        ∑ i ∈ Icc 1 α.degree, hankelMixedTraceNestedDepth l r i t α D := by
  have hsplit : range (α.degree+1) = insert 0 (Icc 1 α.degree) := by
    ext n
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h0 : 0 ∉ Icc 1 α.degree := by simp
  rw [hankelMixedTraceExpansionNested, hsplit, Finset.sum_insert h0,
    ← hankelMixedTraceDepth_eq_nested l r 0 hl, hankelMixedTraceDepth_zero]

/-- The first line of (61), before the common division by the rank. -/
theorem hankelMixedForcingJet_zeroDepth (l : ℕ) (t : ℂ) (α : Fin (l+1) →₀ ℕ)
    (F : MvPowerSeries (Fin (l+1)) ℂ) :
    hankelMixedForcingJet l t 0 α 0 F =
      (1/2 : ℂ)*∑ u ∈ range (α 0+1),
        (-1 : ℂ)^(α 0-u)*((α 0).factorial : ℂ)/(u.factorial : ℂ) *
          hankelFactorialCoefficient (α-Finsupp.single 0 (α 0-u)) F/t^(α 0+1-u) := by
  let n := α 0
  let G (u : ℕ) :=
    (-1 : ℂ)^(n-u)*(n.factorial : ℂ)/(u.factorial : ℂ) *
      hankelFactorialCoefficient (α-Finsupp.single 0 (n-u)) F/t^(n+1-u)
  change hankelMixedForcingJet l t 0 α 0 F = (1/2 : ℂ)*∑ u ∈ range (n+1), G u
  unfold hankelMixedForcingJet
  simp only [zero_le, ite_true, tsub_zero, Finsupp.zero_apply, Nat.descFactorial_zero,
    Nat.cast_one, prod_const_one, mul_one, zero_add, Nat.choose_zero_right, one_mul, pow_one]
  rw [one_div, ← sum_range_reflect G (n+1), Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  have hen : e ≤ n := by simp only [mem_range] at he; omega
  have hd := descFactorial_as_ratio n e hen
  dsimp only [G]
  change (n.descFactorial e : ℂ) * ((-1 : ℂ)^e/t^(1+e)) *
    hankelFactorialCoefficient (α-Finsupp.single 0 e) F =
      (-1 : ℂ)^(n-(n-e))*(n.factorial : ℂ)/((n-e).factorial : ℂ) *
        hankelFactorialCoefficient (α-Finsupp.single 0 (n-(n-e))) F/t^(n+1-(n-e))
  rw [Nat.sub_sub_self hen, show n+1-(n-e) = 1+e by omega, hd]
  ring

/-- Equation (61) in the formal Laguerre determinant. The target order in the
second time is `α 0 + 1`. Each count summand is restricted by its monomial
exponent, which gives precisely the nonzero binomial range. -/
theorem integerLaguerreFormalDet_eq_secondTimeMixedExpansion (l N d : ℕ) (hl : 0 < l)
    (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) (α : Fin (l+1) →₀ ℕ) :
    let ψ := fun u => integerLaguerreJet (l+1) N d u t
    let D := hankelTraceForcing ψ N emptyHankelPartition (C ((d : ℂ)+1-(N : ℂ))) (C t)
    hankelFactorialCoefficient (α+Finsupp.single 0 1) (shiftedHankelDet ψ N emptyHankelPartition) =
      (1/(2*(N : ℂ)))* (∑ u ∈ range (α 0+1),
        (-1 : ℂ)^(α 0-u)*((α 0).factorial : ℂ)/(u.factorial : ℂ) *
          hankelFactorialCoefficient (α-Finsupp.single 0 (α 0-u)) (D 0)/t^(α 0+1-u)) +
      (N : ℂ)⁻¹ * ∑ i ∈ Icc 1 α.degree, hankelNestedDepthSum l 0 i
        (fun β r => hankelMixedPrintedForcingJet l t i α β (D r)) := by
  dsimp only
  rw [integerLaguerreFormalDet_eq_mixedTimeExpansionNested l N d hl hN emptyHankelPartition t ht 0 α]
  simp only [Fin.val_zero]
  rw [hankelMixedTraceExpansionNested_eq_head_add l 0 hl, hankelMixedForcingJet_zeroDepth]
  simp only [hankelMixedTraceNestedDepth, hankelMixedForcingJet_eq_printed]
  ring

/-- The forcing coefficient left after the denominator is evaluated at zero
second time. The coordinate product records the binomial and factorial factors
for all differentiated times. -/
def hankelLaterTimeForcing (l : ℕ) (α β : Fin (l+1) →₀ ℕ)
    (F : MvPowerSeries (Fin (l+1)) ℂ) : ℂ :=
  if β ≤ α then
    (∏ x, ((α x).choose (β x) : ℂ)*((β x).factorial : ℂ)) *
      hankelFactorialCoefficient (α-β) F
  else 0

theorem hankelMixedForcingJet_eq_laterPrinted (l : ℕ) (t : ℂ) (i : ℕ)
    (α β : Fin (l+1) →₀ ℕ) (hα : α 0 = 0) (F : MvPowerSeries (Fin (l+1)) ℂ) :
    hankelMixedForcingJet l t i α β F = hankelLaterTimeForcing l α β F / (2*t)^(i+1) := by
  rw [hankelMixedForcingJet_eq_laterTime l t i α β hα]
  unfold hankelLaterTimeForcing
  by_cases hβ : β ≤ α
  · simp only [hβ, ite_true]
    have hp : (∏ x, ((α x).descFactorial (β x) : ℂ)) =
        ∏ x, ((α x).choose (β x) : ℂ)*((β x).factorial : ℂ) := by
      apply Finset.prod_congr rfl
      intro x _
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
    rw [hp, div_mul_eq_mul_div]
  · simp [hβ]

theorem hankelNestedDepthSum_div (l r i : ℕ) (c : ℂ)
    (F : (Fin (l+1) →₀ ℕ) → ℕ → ℂ) :
    hankelNestedDepthSum l r i (fun β u => F β u/c) =
      hankelNestedDepthSum l r i F/c := by
  simp only [hankelNestedDepthSum, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem hankelMixedTraceNestedDepth_eq_laterPrinted (l r i : ℕ) (t : ℂ)
    (α : Fin (l+1) →₀ ℕ) (hα : α 0 = 0) (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :
    hankelMixedTraceNestedDepth l r i t α D =
      hankelNestedDepthSum l r i (fun β u => hankelLaterTimeForcing l α β (D u)) /
        (2*t)^(i+1) := by
  unfold hankelMixedTraceNestedDepth
  simp_rw [hankelMixedForcingJet_eq_laterPrinted l t i α _ hα]
  rw [hankelNestedDepthSum_div]

/-- The later-time cases of Proposition 4.15 with the same nested count
indices. A count at an undifferentiated earlier time gives zero, and the
factor `(2*t)^(i+1)` is common to each depth. -/
theorem integerLaguerreFormalDet_eq_laterTimeMixedExpansion (l N d : ℕ) (hl : 0 < l)
    (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) (q : Fin (l+1)) (α : Fin (l+1) →₀ ℕ)
    (hα : α 0 = 0) :
    let ψ := fun u => integerLaguerreJet (l+1) N d u t
    let D := hankelTraceForcing ψ N emptyHankelPartition (C ((d : ℂ)+1-(N : ℂ))) (C t)
    hankelFactorialCoefficient (α+Finsupp.single q 1) (shiftedHankelDet ψ N emptyHankelPartition) =
      hankelFactorialCoefficient α (D q.val) / (2*(N : ℂ)*t) +
      (N : ℂ)⁻¹ * ∑ i ∈ Icc 1 α.degree,
        hankelNestedDepthSum l q.val i (fun β r => hankelLaterTimeForcing l α β (D r)) /
          (2*t)^(i+1) := by
  dsimp only
  rw [integerLaguerreFormalDet_eq_mixedTimeExpansionNested l N d hl hN emptyHankelPartition t ht q α,
    hankelMixedTraceExpansionNested_eq_head_add l q.val hl,
    hankelMixedForcingJet_eq_laterTime l t 0 α 0 hα]
  simp only [zero_le, ite_true, Finsupp.zero_apply, Nat.descFactorial_zero, Nat.cast_one,
    prod_const_one, tsub_zero, zero_add, pow_one, hankelMixedTraceNestedDepth_eq_laterPrinted l _ _ t α hα]
  ring

private theorem finalCount_mem (l m : ℕ) :
    Pi.single (l+2) m ∈ (Icc 2 (l+2)).piAntidiag m := by
  have hk : l+2 ∈ Icc 2 (l+2) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  refine mem_piAntidiag.mpr ⟨by rw [Finset.sum_pi_single', ite_eq_left hk], ?_⟩
  intro u hu
  by_cases h : u = l+2
  · simp [h]
  · exact (hu (Pi.single_eq_of_ne (M := fun _ : ℕ => ℕ) h m)).elim

private theorem finalCount_unique (l m j n : ℕ) (h : ℕ → ℕ)
    (hh : h ∈ (Icc 2 (l+2)).piAntidiag m)
    (hβ : hankelCountedExponent l h j ≤ Finsupp.single (Fin.last l) n) :
    h = Pi.single (l+2) m := by
  have hz : ∀ u, u ≠ l+2 → h u = 0 := by
    intro u hu
    by_cases hm : u ∈ Icc 2 (l+2)
    · let x := hankelTimeCoordinate l u
      have hxu : x.val+2 = u := by
        change (hankelTimeCoordinate l u).val+2 = u
        rw [hankelTimeCoordinate_val l u hm]
        have := (mem_Icc.mp hm).1
        omega
      have hx : x ≠ Fin.last l := by
        intro hxl
        rw [hxl, Fin.val_last] at hxu
        exact hu hxu.symm
      have hα := Finsupp.single_eq_of_ne (b := n) hx
      have hc := hankelCountedEarlierTime_eq_zero l j h
        (Finsupp.single (Fin.last l) n) hβ x hα
      simpa only [hxu] using hc
    · by_contra hbad
      exact hm ((mem_piAntidiag.mp hh).2 u hbad)
  have hk : l+2 ∈ Icc 2 (l+2) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsum : (∑ u ∈ Icc 2 (l+2), h u) = h (l+2) := Finset.sum_eq_single _
    (fun u _ hu => hz u hu) (fun hn => (hn hk).elim)
  have hv : h (l+2) = m := hsum.symm.trans (mem_piAntidiag.mp hh).1
  funext u
  by_cases hu : u = l+2
  · subst u
    simpa only [Pi.single_eq_same] using hv
  · rw [hz u hu, Pi.single_eq_of_ne hu]

private theorem finalCount_exponent (l i j : ℕ) (hji : j ≤ i) :
    hankelCountedExponent l (Pi.single (l+2) (i-j)) j =
      Finsupp.single (Fin.last l) i := by
  ext x
  rw [hankelCountedExponent_apply]
  by_cases hx : x = Fin.last l
  · rw [hx, Fin.val_last, Pi.single_eq_same, ite_eq_left rfl, Finsupp.single_eq_same]
    omega
  · have hval : x.val+2 ≠ l+2 := by
      intro hv
      apply hx
      apply Fin.ext
      rw [Fin.val_last]
      omega
    rw [ite_eq_right hx, Pi.single_eq_of_ne hval, Finsupp.single_eq_of_ne hx, add_zero]

private theorem hankelLaterTimeForcing_eq_descFactorial (l : ℕ) (α β : Fin (l+1) →₀ ℕ)
    (F : MvPowerSeries (Fin (l+1)) ℂ) (hβ : β ≤ α) :
    hankelLaterTimeForcing l α β F =
      (∏ x, ((α x).descFactorial (β x) : ℂ)) * hankelFactorialCoefficient (α-β) F := by
  unfold hankelLaterTimeForcing
  rw [ite_eq_left hβ]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]

/-- If all differentiated times are final, only the last negative adjacent
letter and the final positive letter survive. Degree i then has one
nonzero term for each final-letter count j. -/
theorem hankelNestedDepthSum_eq_finalTime (l i n : ℕ) (hl : 0 < l) (hin : i ≤ n)
    (D : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :
    hankelNestedDepthSum l l i
        (fun β u => hankelLaterTimeForcing l (Finsupp.single (Fin.last l) n) β (D u)) =
      ((l+2 : ℕ) : ℂ)^i * (n.descFactorial i : ℂ) *
        ∑ j ∈ range (i+1), (i.choose j : ℂ) * (-1 : ℂ)^(i-j) *
          hankelFactorialCoefficient (Finsupp.single (Fin.last l) (n-i))
            (D (l+(l+1)*i-(i-j))) := by
  unfold hankelNestedDepthSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≤ i := by simpa using hj
  let h0 : ↥((Icc 2 (l+2)).piAntidiag (i-j)) :=
    ⟨Pi.single (l+2) (i-j), finalCount_mem l (i-j)⟩
  rw [Fintype.sum_eq_single h0]
  · let b0 (x : HankelInteriorTimes (l+2)) : Fin (h0.val x.val+1) := 0
    have hInterior (x : HankelInteriorTimes (l+2)) : h0.val x.val = 0 := by
      have hx := (mem_Icc.mp x.property).2
      exact Pi.single_eq_of_ne (M := fun _ : ℕ => ℕ) (by omega : x.val ≠ l+2) (i-j)
    have hb (b : (x : HankelInteriorTimes (l+2)) → Fin (h0.val x.val+1)) : b = b0 := by
      funext x
      apply Fin.ext
      have hbx := (b x).isLt
      have hZ := hInterior x
      change (b x).val = 0
      omega
    rw [Fintype.sum_eq_single b0 (fun b hbne => (hbne (hb b)).elim)]
    have h2 : h0.val 2 = 0 := Pi.single_eq_of_ne (M := fun _ : ℕ => ℕ) (by omega : 2 ≠ l+2) (i-j)
    have hk : h0.val (l+2) = i-j := Pi.single_eq_same (M := fun _ : ℕ => ℕ) _ _
    have hfac : hankelPrintedAdjacentFactor (l+2) (i-j) h0.val (fun x => (b0 x).val) =
        (-1 : ℂ)^(i-j) := by
      unfold hankelPrintedAdjacentFactor
      simp only [b0, Fin.val_zero, Finset.sum_const_zero, zero_add, h2, hk, hInterior, Nat.sub_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, Finset.prod_const_one]
      have hf : ((i-j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i-j)
      field_simp [hf]
    have hLower (u : ℕ) (hu : u ∈ Icc 2 (l+1)) : h0.val u = 0 := by
      have hU := (mem_Icc.mp hu).2
      exact Pi.single_eq_of_ne (M := fun _ : ℕ => ℕ) (by omega : u ≠ l+2) (i-j)
    have hShift : hankelPrintedAdjacentShift (l+2) h0.val (fun x => (b0 x).val) = l*(i-j) := by
      unfold hankelPrintedAdjacentShift
      have hS : (∑ u ∈ Icc 2 (l+2-1), (u-1)*h0.val u) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        rw [hLower u (by simpa using hu), mul_zero]
      simp only [b0, Fin.val_zero, Finset.sum_const_zero, hS, hk, Nat.add_sub_cancel, zero_add, Nat.sub_zero]
    have hW : hankelCountedWeight l h0.val j = ((l+2 : ℕ) : ℂ)^i := by
      rw [hankelCountedWeight_eq_printed, hk, Nat.add_sub_cancel' hji]
      have hp : (∏ u ∈ Icc 2 (l+1), (u : ℂ)^h0.val u) = 1 := by
        apply Finset.prod_eq_one
        intro u hu
        rw [hLower u hu, pow_zero]
      rw [hp, mul_one]
    have hExp : hankelCountedExponent l h0.val j = Finsupp.single (Fin.last l) i :=
      finalCount_exponent l i j hji
    have hIndex : l+j*(l+1)+l*(i-j) = l+(l+1)*i-(i-j) := by
      have hI : (l+1)*j+(l+1)*(i-j) = (l+1)*i := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hji]
      have hQ : (l+1)*(i-j) = l*(i-j)+(i-j) := by rw [Nat.add_mul, one_mul]
      rw [hQ] at hI
      rw [Nat.mul_comm j (l+1)]
      omega
    rw [hfac, hW, hExp, hShift, hIndex]
    dsimp only
    rw [hankelLaterTimeForcing_eq_descFactorial _ _ _ _ (Finsupp.single_le_single.mpr hin),
      product_descFactorial_single, Finsupp.single_eq_same, ← Finsupp.single_tsub]
    ring
  · intro h hh
    have hnot : ¬ hankelCountedExponent l h.val j ≤ Finsupp.single (Fin.last l) n := by
      intro he
      exact hh (Subtype.ext (finalCount_unique l (i-j) j n h.val h.property he))
    apply Finset.sum_eq_zero
    intro b _
    simp [hankelLaterTimeForcing, hnot]

/-- The last-time formula in Proposition 4.15, with the signed coefficient
of (59) reduced to `(-1)^(i-j)`. The target derivative order is `n+1`. -/
theorem integerLaguerreFormalDet_eq_finalTimeExpansion (l N d n : ℕ) (hl : 0 < l)
    (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) :
    let ψ := fun u => integerLaguerreJet (l+1) N d u t
    let D := hankelTraceForcing ψ N emptyHankelPartition (C ((d : ℂ)+1-(N : ℂ))) (C t)
    hankelFactorialCoefficient (Finsupp.single (Fin.last l) (n+1))
      (shiftedHankelDet ψ N emptyHankelPartition) =
      hankelFactorialCoefficient (Finsupp.single (Fin.last l) n) (D l)/(2*(N : ℂ)*t) +
      (N : ℂ)⁻¹ * ∑ i ∈ Icc 1 n, ((l+2 : ℕ) : ℂ)^i *
        ((n.factorial : ℂ)/((n-i).factorial : ℂ)) /
        (2*t)^(i+1) * ∑ j ∈ range (i+1), (i.choose j : ℂ) * (-1 : ℂ)^(i-j) *
          hankelFactorialCoefficient (Finsupp.single (Fin.last l) (n-i))
            (D (l+(l+1)*i-(i-j))) := by
  have hne : (0 : Fin (l+1)) ≠ Fin.last l := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  dsimp only
  rw [Finsupp.single_add,
    integerLaguerreFormalDet_eq_laterTimeMixedExpansion l N d hl hN t ht (Fin.last l)
      (Finsupp.single (Fin.last l) n) (Finsupp.single_eq_of_ne hne)]
  simp only [Fin.val_last, Finsupp.degree_single]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have hin := (mem_Icc.mp hi).2
  rw [hankelNestedDepthSum_eq_finalTime l i n hl hin, descFactorial_as_ratio n i hin]
  ring

private theorem timeCount_mem_restrict_iff (k q i : ℕ) (hq : 2 ≤ q) (h : ℕ → ℕ) :
    h ∈ (Icc q k).piAntidiag i ↔
      h ∈ (Icc 2 k).piAntidiag i ∧ ∀ n ∈ Icc 2 (q-1), h n = 0 := by
  have hsub : Icc q k ⊆ Icc 2 k := fun n hn => by
    have hBounds := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨hq.trans hBounds.1, hBounds.2⟩
  have hLow (n : ℕ) (hn : n ∈ Icc 2 k) (hb : n ∉ Icc q k) : n ∈ Icc 2 (q-1) := by
    simp only [mem_Icc] at hn hb ⊢
    omega
  have hS (hz : ∀ n ∈ Icc 2 (q-1), h n = 0) :
      (∑ n ∈ Icc q k, h n) = ∑ n ∈ Icc 2 k, h n :=
    Finset.sum_subset hsub (fun n hn hb => hz n (hLow n hn hb))
  constructor
  · intro hmem
    have hs := mem_piAntidiag.mp hmem
    have hz : ∀ n ∈ Icc 2 (q-1), h n = 0 := by
      intro n hn
      by_contra hbad
      have := (mem_Icc.mp (hs.2 n hbad)).1
      have := (mem_Icc.mp hn).2
      omega
    exact ⟨mem_piAntidiag.mpr ⟨(hS hz).symm.trans hs.1, fun n hn => hsub (hs.2 n hn)⟩, hz⟩
  · rintro ⟨hb,hz⟩
    have hs := mem_piAntidiag.mp hb
    refine mem_piAntidiag.mpr ⟨(hS hz).trans hs.1, fun n hn => ?_⟩
    by_contra hbad
    exact hn (hz n (hLow n (hs.2 n hn) hbad))

/-- Choices before the first differentiated time extend by zero. -/
def hankelExtendInteriorChoices (k q : ℕ) (h : ℕ → ℕ)
    (b : (n : ↥(Icc q (k-1))) → Fin (h n.val+1))
    (n : HankelInteriorTimes k) : Fin (h n.val+1) :=
  if hn : n.val ∈ Icc q (k-1) then b ⟨n.val,hn⟩ else 0

private def hankelInteriorChoiceEquiv (k q : ℕ) (hq : 3 ≤ q) (h : ℕ → ℕ)
    (hh : ∀ n, h n ≠ 0 → n ∈ Icc q k) :
    ((n : HankelInteriorTimes k) → Fin (h n.val+1)) ≃
      ((n : ↥(Icc q (k-1))) → Fin (h n.val+1)) where
  toFun b n := b ⟨n.val, by
    have hN := mem_Icc.mp n.property
    exact mem_Icc.mpr ⟨hq.trans hN.1, hN.2⟩⟩
  invFun := hankelExtendInteriorChoices k q h
  left_inv b := by
    funext n
    by_cases hn : n.val ∈ Icc q (k-1)
    · simp [hankelExtendInteriorChoices, hn]
    · have hz : h n.val = 0 := by
        by_contra hbad
        exact hn (mem_Icc.mpr ⟨(mem_Icc.mp (hh n.val hbad)).1, (mem_Icc.mp n.property).2⟩)
      apply Fin.ext
      simp only [hankelExtendInteriorChoices, dite_eq_right hn, Fin.val_zero]
      have hN := (b n).isLt
      omega
  right_inv b := by
    funext n
    simp [hankelExtendInteriorChoices, n.property]

private theorem sum_hankelNestedCounts_eq_restrict {R : Type*} [AddCommMonoid R]
    (k q i : ℕ) (hq : 3 ≤ q)
    (F : (ℕ → ℕ) → (HankelInteriorTimes k → ℕ) → R)
    (hF : ∀ h b n, n ∈ Icc 2 (q-1) → h n ≠ 0 → F h b = 0) :
    (∑ h : ↥((Icc 2 k).piAntidiag i),
      ∑ b : (n : HankelInteriorTimes k) → Fin (h.val n.val+1), F h.val (fun n => (b n).val)) =
      ∑ h : ↥((Icc q k).piAntidiag i),
        ∑ b : (n : ↥(Icc q (k-1))) → Fin (h.val n.val+1),
          F h.val (fun n => (hankelExtendInteriorChoices k q h.val b n).val) := by
  classical
  let K (h : ℕ → ℕ) :=
    ∑ b : (n : HankelInteriorTimes k) → Fin (h n.val+1), F h (fun n => (b n).val)
  let A := (Icc 2 k).piAntidiag i
  let B := (Icc q k).piAntidiag i
  have hB (h : ℕ → ℕ) := timeCount_mem_restrict_iff k q i (by omega) h
  calc
    _ = ∑ h ∈ (Finset.univ : Finset ↥A).filter (fun h => h.val ∈ B), K h.val := by
      symm
      apply Finset.sum_filter_of_ne
      intro h _ hn
      apply (hB h.val).mpr
      refine ⟨h.property, fun n hu => ?_⟩
      by_contra hne
      apply hn
      unfold K
      exact Finset.sum_eq_zero fun b _ => hF h.val (fun x => (b x).val) n hu hne
    _ = ∑ h : ↥B, K h.val := by
      apply Finset.sum_bij (fun h hm => ⟨h.val, (Finset.mem_filter.mp hm).2⟩)
      · intro h hm
        exact mem_univ _
      · intro h hh h' hh' he
        exact Subtype.ext (congrArg (fun z : ↥B => z.val) he)
      · intro h _
        let h' : ↥A := ⟨h.val, ((hB h.val).mp h.property).1⟩
        refine ⟨h', Finset.mem_filter.mpr ⟨mem_univ _,h.property⟩, Subtype.ext rfl⟩
      · intro h hm
        rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      let e := hankelInteriorChoiceEquiv k q hq h.val (mem_piAntidiag.mp h.property).2
      unfold K
      apply Fintype.sum_equiv e
      intro b
      have he : hankelExtendInteriorChoices k q h.val (e b) = b := e.left_inv b
      rw [he]

/-- The nested sum of the middle-time case, with only times from q onward
in the count antidiagonal and the negative choices. -/
def hankelRestrictedDepthSum (l r i : ℕ) (q : Fin (l+1))
    (F : (Fin (l+1) →₀ ℕ) → ℕ → ℂ) : ℂ :=
  ∑ j ∈ range (i+1),
    ∑ h : ↥((Icc (q.val+2) (l+2)).piAntidiag (i-j)),
      ∑ b : (n : ↥(Icc (q.val+2) (l+1))) → Fin (h.val n.val+1),
        let b' n := (hankelExtendInteriorChoices (l+2) (q.val+2) h.val b n).val
        (i.choose j : ℂ) * hankelPrintedAdjacentFactor (l+2) (i-j) h.val b' *
          hankelCountedWeight l h.val j *
          F (hankelCountedExponent l h.val j) (r+j*(l+1)+hankelPrintedAdjacentShift (l+2) h.val b')

theorem hankelNestedDepthSum_eq_restricted (l r i : ℕ) (q : Fin (l+1)) (hq : 0 < q.val)
    (F : (Fin (l+1) →₀ ℕ) → ℕ → ℂ)
    (hF : ∀ β u (x : Fin (l+1)), x.val < q.val → β x ≠ 0 → F β u = 0) :
    hankelNestedDepthSum l r i F = hankelRestrictedDepthSum l r i q F := by
  unfold hankelNestedDepthSum hankelRestrictedDepthSum
  apply Finset.sum_congr rfl
  intro j _
  let G (h : ℕ → ℕ) (b : HankelInteriorTimes (l+2) → ℕ) :=
    (i.choose j : ℂ) * hankelPrintedAdjacentFactor (l+2) (i-j) h b *
      hankelCountedWeight l h j *
      F (hankelCountedExponent l h j) (r+j*(l+1)+hankelPrintedAdjacentShift (l+2) h b)
  exact sum_hankelNestedCounts_eq_restrict (l+2) (q.val+2) (i-j) (by omega) G
    (by
      intro h b n hn hneq
      have hN := mem_Icc.mp hn
      have hQ := q.isLt
      have hnk : n ∈ Icc 2 (l+2) := mem_Icc.mpr ⟨hN.1, by omega⟩
      let x := hankelTimeCoordinate l n
      have hx : x.val = n-2 := hankelTimeCoordinate_val l n hnk
      have hxeq : x.val+2 = n := by omega
      have hβ : hankelCountedExponent l h j x ≠ 0 := by
        rw [hankelCountedExponent_apply, hxeq]
        omega
      dsimp only [G]
      rw [hF _ _ x (by omega) hβ, mul_zero])

/-- The middle-time formula in Proposition 4.15. All earlier derivative
orders are zero, so the two count levels start at the first active time. -/
theorem integerLaguerreFormalDet_eq_middleTimeExpansion (l N d : ℕ)
    (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) (q : Fin (l+1)) (hq : 0 < q.val)
    (α : Fin (l+1) →₀ ℕ) (hα : ∀ x : Fin (l+1), x.val < q.val → α x = 0) :
    let ψ := fun u => integerLaguerreJet (l+1) N d u t
    let D := hankelTraceForcing ψ N emptyHankelPartition (C ((d : ℂ)+1-(N : ℂ))) (C t)
    hankelFactorialCoefficient (α+Finsupp.single q 1) (shiftedHankelDet ψ N emptyHankelPartition) =
      hankelFactorialCoefficient α (D q.val)/(2*(N : ℂ)*t) +
      (N : ℂ)⁻¹ * ∑ i ∈ Icc 1 α.degree,
        hankelRestrictedDepthSum l q.val i q (fun β r => hankelLaterTimeForcing l α β (D r)) /
          (2*t)^(i+1) := by
  have hq' := q.isLt
  have hl : 0 < l := by omega
  have h0 : α 0 = 0 := hα 0 (by simpa only [Fin.val_zero] using hq)
  let ψ := fun u => integerLaguerreJet (l+1) N d u t
  let D := hankelTraceForcing ψ N emptyHankelPartition (C ((d : ℂ)+1-(N : ℂ))) (C t)
  let H := shiftedHankelDet ψ N emptyHankelPartition
  let F (β : Fin (l+1) →₀ ℕ) (r : ℕ) := hankelLaterTimeForcing l α β (D r)
  have hF (β : Fin (l+1) →₀ ℕ) (u : ℕ) (x : Fin (l+1))
      (hx : x.val < q.val) (hβ : β x ≠ 0) : F β u = 0 := by
    have hnot : ¬ β ≤ α := by
      intro he
      have hlx := Finsupp.le_def.mp he x
      rw [hα x hx] at hlx
      exact hβ (Nat.eq_zero_of_le_zero hlx)
    simp [F, hankelLaterTimeForcing, hnot]
  have he := integerLaguerreFormalDet_eq_laterTimeMixedExpansion l N d hl hN t ht q α h0
  change hankelFactorialCoefficient (α+Finsupp.single q 1) H =
    hankelFactorialCoefficient α (D q.val)/(2*(N : ℂ)*t) +
    (N : ℂ)⁻¹ * ∑ i ∈ Icc 1 α.degree, hankelNestedDepthSum l q.val i F/(2*t)^(i+1) at he
  change hankelFactorialCoefficient (α+Finsupp.single q 1) H =
    hankelFactorialCoefficient α (D q.val)/(2*(N : ℂ)*t) +
    (N : ℂ)⁻¹ * ∑ i ∈ Icc 1 α.degree, hankelRestrictedDepthSum l q.val i q F/(2*t)^(i+1)
  rw [he]
  simp_rw [hankelNestedDepthSum_eq_restricted l q.val _ q hq F hF]

end

end ExchangeableArrays
