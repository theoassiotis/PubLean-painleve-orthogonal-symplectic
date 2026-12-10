import ExchangeableArrays.HankelPolynomialShifts
import ExchangeableArrays.HankelHookRowTranslations
import ExchangeableArrays.HankelPolynomialDeterminant
import Mathlib.Tactic.LinearCombination

/-! The weighted row translation of [69, Lemma 23]. The algebra is carried out
on finite coefficients of the hook series. -/

open Finset MvPolynomial
open scoped BigOperators

namespace ExchangeableArrays

noncomputable section

private theorem sum_hookTriangle {A : Type*} [AddCommMonoid A] (b : ℕ) (f : ℕ → ℕ → A) :
    (∑ a ∈ Icc 1 b, ∑ c ∈ Icc 1 (b - a), f a c) =
      ∑ h ∈ Icc 1 b, ∑ a ∈ Icc 1 (h - 1), f a (h - a) := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij (fun ac _ => ⟨ac.1 + ac.2, ac.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, c⟩ hac
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hac ⊢
    omega
  · rintro ⟨a, c⟩ _ ⟨a', c'⟩ _ he
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun p : (_ : ℕ) × ℕ => p.2) he
    simp only at h₁ h₂
    congr
    omega
  · rintro ⟨h, a⟩ hha
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hha
    refine ⟨⟨a, h - a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      change (1 ≤ a ∧ a ≤ b) ∧ (1 ≤ h - a ∧ h - a ≤ b - a)
      omega
    · have he : a + (h - a) = h := by omega
      change (⟨a + (h - a), a⟩ : (_ : ℕ) × ℕ) = ⟨h, a⟩
      rw [he]
  · intro ac hac
    simp

private theorem sum_hookTriangle_swap {A : Type*} [AddCommMonoid A] (b : ℕ)
    (f : ℕ → ℕ → A) :
    (∑ a ∈ Icc 1 b, ∑ c ∈ Icc 1 (b - a), f a c) =
      ∑ c ∈ Icc 1 b, ∑ a ∈ Icc 1 (b - c), f a c := by
  have htrim (a : ℕ) : Icc 1 (b - a) = (Icc 1 b).filter (fun c => a + c ≤ b) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  calc
    _ = ∑ a ∈ Icc 1 b, ∑ c ∈ Icc 1 b, if a + c ≤ b then f a c else 0 := by
      exact Finset.sum_congr rfl fun a _ => by rw [htrim a, Finset.sum_filter]
    _ = ∑ c ∈ Icc 1 b, ∑ a ∈ Icc 1 b, if a + c ≤ b then f a c else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [htrim c, Finset.sum_filter]
      simp_rw [Nat.add_comm c]

/-- Convolution of sequences supported in positive degrees. -/
def hookRowConvolution {R : Type*} [Semiring R] (p q : ℕ → R) (h : ℕ) : R :=
  ∑ a ∈ Icc 1 (h - 1), p a * q (h - a)

private def hookAction {R : Type*} [Semiring R] (p : ℕ → R) (δ : ℕ → ℕ)
    (F : ℕ → ℕ → R) (r b : ℕ) : R :=
  ∑ h ∈ Icc 1 b, p h * F (r + δ h) (b - h)

private def hookEuler {R : Type*} [Semiring R] (F : ℕ → ℕ → R) (r b : ℕ) : R :=
  (b : R) * F r b

private theorem hookAction_add {R : Type*} [Semiring R] (p : ℕ → R) (δ : ℕ → ℕ)
    (F G : ℕ → ℕ → R) : hookAction p δ (F + G) = hookAction p δ F + hookAction p δ G := by
  funext r b
  simp only [hookAction, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem hookEuler_add {R : Type*} [Semiring R] (F G : ℕ → ℕ → R) :
    hookEuler (F + G) = hookEuler F + hookEuler G := by
  funext r b
  simp only [hookEuler, Pi.add_apply, mul_add]

private theorem hookEuler_action {R : Type*} [CommSemiring R] (p : ℕ → R) (δ : ℕ → ℕ)
    (F : ℕ → ℕ → R) :
    hookEuler (hookAction p δ F) =
      hookAction (fun h => (h : R) * p h) δ F + hookAction p δ (hookEuler F) := by
  funext r b
  simp only [hookAction, hookEuler, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  have hcast : (h : R) + ((b - h : ℕ) : R) = (b : R) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hh).2]
  rw [← hcast]
  ring

private theorem hookAction_comp {R : Type*} [CommSemiring R] (p q : ℕ → R)
    (δ ε ζ : ℕ → ℕ) (hshift : ∀ a c, δ a + ε c = ζ (a + c)) (F : ℕ → ℕ → R) :
    hookAction p δ (hookAction q ε F) = hookAction (hookRowConvolution p q) ζ F := by
  funext r b
  simp only [hookAction, Finset.mul_sum]
  rw [sum_hookTriangle]
  apply Finset.sum_congr rfl
  intro h _
  simp only [hookRowConvolution, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ h := by have := (Finset.mem_Icc.mp ha).2; omega
  rw [Nat.sub_sub, Nat.add_assoc r, hshift, Nat.add_sub_of_le ha']
  ring

private theorem hookAction_commute {R : Type*} [CommSemiring R] (p q : ℕ → R)
    (δ ε : ℕ → ℕ) (F : ℕ → ℕ → R) :
    hookAction p δ (hookAction q ε F) = hookAction q ε (hookAction p δ F) := by
  funext r b
  simp only [hookAction, Finset.mul_sum]
  rw [sum_hookTriangle_swap]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.add_right_comm r, Nat.sub_sub, Nat.sub_sub, Nat.add_comm a c]
  ring

private def hookSign {R : Type*} [Ring R] (h : ℕ) : R := (-1 : R) ^ (h + 1)

private theorem hookSign_mul_hookSign {R : Type*} [Ring R] {a h : ℕ} (ha : a ≤ h) :
    (hookSign a : R) * hookSign (h - a) = -hookSign h := by
  unfold hookSign
  rw [← pow_add, show a + 1 + (h - a + 1) = (h + 1) + 1 by omega, pow_succ]
  simp

private theorem hookRowConvolution_sign {R : Type*} [CommRing R] {h : ℕ} (hh : 0 < h) :
    hookRowConvolution (hookSign (R := R)) hookSign h = (1 - (h : R)) * hookSign h := by
  unfold hookRowConvolution
  calc
    _ = ∑ _a ∈ Icc 1 (h - 1), -(hookSign h : R) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hookSign_mul_hookSign (by have := (Finset.mem_Icc.mp ha).2; omega)
    _ = _ := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.sub_add_cancel (by omega : 1 ≤ h), nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      ring

private theorem hookRowConvolution_signed {R : Type*} [CommRing R] (p q : ℕ → R) (h : ℕ) :
    hookRowConvolution (fun a => hookSign a * p a) (fun c => hookSign c * q c) h =
      -hookSign h * hookRowConvolution p q h := by
  unfold hookRowConvolution
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_mul_mul_comm, hookSign_mul_hookSign (by have := (Finset.mem_Icc.mp ha).2; omega)]

private theorem hookEuler_shift_square {R : Type*} [CommRing R] (F : ℕ → ℕ → R) :
    hookAction (fun h => (h : R) * hookSign h) id F +
      hookAction hookSign id (hookAction hookSign id F) = hookAction hookSign id F := by
  rw [hookAction_comp hookSign hookSign id id id (fun _ _ => rfl)]
  funext r b
  simp only [hookAction, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  rw [hookRowConvolution_sign (by have := (Finset.mem_Icc.mp hh).1; omega)]
  ring

/-- The weighted row identity follows from the alternating unweighted hook identity.
The coefficients are doubled so the result holds in any commutative ring. -/
theorem weightedHookRow_of_unweighted {R : Type*} [CommRing R]
    (p : ℕ → R) (F : ℕ → ℕ → R) (n : R)
    (hunweighted : ∀ r b : ℕ,
      (∑ h ∈ Icc 1 b, (-1 : R) ^ (h + 1) * p h * F r (b - h)) =
        (∑ h ∈ Icc 1 b, (-1 : R) ^ (h + 1) * F (r + h) (b - h)) +
          (b : R) * F r b)
    (r b : ℕ) :
    (∑ h ∈ Icc 1 b, (-1 : R) ^ (h + 1) *
      ((2 * n - ((h : R) + 1)) * p h + hookRowConvolution p p h) * F r (b - h)) =
      (∑ h ∈ Icc 1 b, (-1 : R) ^ (h + 1) * (2 * (n - (b : R) - 1 + (h : R))) *
        F (r + h) (b - h)) +
      (b : R) * (2 * n - ((b : R) + 1)) * F r b := by
  let a (h : ℕ) := (hookSign h : R) * p h
  let P := hookAction a (fun _ => 0)
  let EP := hookAction (fun h => (h : R) * a h) (fun _ => 0)
  let T := hookAction (hookSign (R := R)) id
  let ET := hookAction (fun h => (h : R) * hookSign h) id
  have h0 : P F = T F + hookEuler F := by
    funext i j
    exact hunweighted i j
  have hEP : EP F = hookEuler (P F) - P (hookEuler F) :=
    eq_sub_of_add_eq (hookEuler_action a (fun _ => 0) F).symm
  have hPP : P (P F) = T (T F) + T (hookEuler F) + P (hookEuler F) := by
    calc
      _ = P (T F + hookEuler F) := congrArg P h0
      _ = T (P F) + P (hookEuler F) := by
        dsimp only [P, T]
        rw [hookAction_add, hookAction_commute a hookSign]
      _ = _ := by rw [h0]; exact congrArg (· + P (hookEuler F)) (hookAction_add _ _ _ _)
  have hET : hookEuler (T F) = ET F + T (hookEuler F) :=
    hookEuler_action hookSign id F
  have hCombined : EP F + P F + P (P F) =
      2 * T F + 2 * T (hookEuler F) + hookEuler (hookEuler F) + hookEuler F := by
    rw [hEP, hPP, h0, hookEuler_add, hET]
    linear_combination hookEuler_shift_square F
  have hPP_conv : P (P F) = hookAction (hookRowConvolution a a) (fun _ => 0) F :=
    hookAction_comp a a _ _ _ (fun _ _ => rfl) F
  have hLeft :
      (∑ h ∈ Icc 1 b, hookSign h *
        ((2 * n - ((h : R) + 1)) * p h + hookRowConvolution p p h) * F r (b - h)) =
        2 * n * P F r b - (EP F + P F + P (P F)) r b := by
    rw [hPP_conv]
    simp only [P, EP, hookAction, Pi.add_apply, add_zero, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [a]
    rw [hookRowConvolution_signed]
    ring
  calc
    _ = 2 * n * P F r b - (EP F + P F + P (P F)) r b := hLeft
    _ = (2 * n - 2) * T F r b - 2 * T (hookEuler F) r b +
        (b : R) * (2 * n - ((b : R) + 1)) * F r b := by
      rw [hCombined, h0]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, hookEuler]
      ring
    _ = _ := by
      simp only [T, hookAction, hookEuler, id_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro h hh
      have hc : (h : R) + ((b - h : ℕ) : R) = (b : R) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hh).2]
      rw [← hc]
      unfold hookSign
      ring

private theorem vandermonde_powerWeights_endpoints (N h : ℕ) (hh : 0 < h) :
    let p := mvPowerSum N
    (∑ a ∈ range (h + 1), p a * p (h - a)) =
      2 * (N : MvPolynomial (Fin N) ℂ) * p h + hookRowConvolution p p h := by
  intro p
  have h0 : 0 ∈ range h := Finset.mem_range.mpr hh
  have hinterval : (range h).erase 0 = Icc 1 (h - 1) := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [Finset.sum_range_succ, Nat.sub_self, ← Finset.add_sum_erase _ _ h0, hinterval,
    Nat.sub_zero, hookRowConvolution]
  have hp0 : p 0 = (N : MvPolynomial (Fin N) ℂ) := by simp [p, mvPowerSum_zero]
  rw [hp0]
  ring

/-- The derivative of one Vandermonde factor, expressed using positive-order
power sums and with the factor of two cleared. -/
theorem two_mul_hankelShiftDeriv_hankelVandermonde (N h : ℕ) (hh : 0 < h) :
    let R := MvPolynomial (Fin N) ℂ
    let p := mvPowerSum N
    2 * hankelShiftDeriv N h (hankelVandermonde N) =
      hankelVandermonde N *
        ((2 * (N : R) - ((h : R) + 1)) * p h + hookRowConvolution p p h) := by
  intro R p
  by_cases hΔ : hankelVandermonde N = 0
  · simp [hΔ]
  · apply mul_left_cancel₀ hΔ
    have h := hankelShiftDeriv_hankelVandermonde_sq N h
    rw [pow_two, hankelShiftDeriv_mul, vandermonde_powerWeights_endpoints N _ hh] at h
    simp only [map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one] at h
    linear_combination h

private theorem weightedHookRow_deriv_of_unweighted_doubled (N : ℕ)
    (F : ℕ → ℕ → MvPolynomial (Fin N) ℂ)
    (hunweighted : ∀ r b : ℕ,
      (∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * mvPowerSum N h * F r (b - h)) =
        (∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * F (r + h) (b - h)) +
          (b : MvPolynomial (Fin N) ℂ) * F r b)
    (r b : ℕ) :
    let R := MvPolynomial (Fin N) ℂ
    2 * (∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * hankelShiftDeriv N h (hankelVandermonde N) *
      F r (b - h)) =
      hankelVandermonde N *
        ((∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * (2 * ((N : R) - (b : R) - 1 + (h : R))) *
          F (r + h) (b - h)) +
        (b : R) * (2 * (N : R) - ((b : R) + 1)) * F r b) := by
  intro R
  rw [← weightedHookRow_of_unweighted (mvPowerSum N) F (N : R) hunweighted r b]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  calc
    _ = (-1) ^ (h + 1) * (2 * hankelShiftDeriv N h (hankelVandermonde N)) *
        F r (b - h) := by ring
    _ = _ := by
      rw [two_mul_hankelShiftDeriv_hankelVandermonde N h (Finset.mem_Icc.mp hh).1]
      ring

/-- The weighted row identity with one Vandermonde factor, given the
unweighted translations of the other alternant. Both sides are polynomials. -/
theorem weightedHookRow_deriv_of_unweighted (N : ℕ)
    (F : ℕ → ℕ → MvPolynomial (Fin N) ℂ)
    (hunweighted : ∀ r b : ℕ,
      (∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * mvPowerSum N h * F r (b - h)) =
        (∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * F (r + h) (b - h)) +
          (b : MvPolynomial (Fin N) ℂ) * F r b)
    (r b : ℕ) :
    (∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * hankelShiftDeriv N h (hankelVandermonde N) *
      F r (b - h)) =
      hankelVandermonde N *
        ((∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * C ((N : ℂ) - (b : ℂ) - 1 + (h : ℂ)) *
          F (r + h) (b - h)) +
        C ((b : ℂ) * ((N : ℂ) - ((b : ℂ) + 1) / 2)) * F r b) := by
  let R := MvPolynomial (Fin N) ℂ
  have h2 : (2 : R) ≠ 0 := by
    intro hz
    have h := congrArg (MvPolynomial.constantCoeff : R →+* ℂ) hz
    rw [map_ofNat, map_zero] at h
    norm_num at h
  apply mul_left_cancel₀ h2
  rw [weightedHookRow_deriv_of_unweighted_doubled N F hunweighted r b]
  have hcoef : (2 : R) * C ((b : ℂ) * ((N : ℂ) - ((b : ℂ) + 1) / 2)) =
      (b : R) * (2 * (N : R) - ((b : R) + 1)) := by
    rw [← map_ofNat (C (σ := Fin N) (R := ℂ)), ← map_mul]
    rw [show 2 * ((b : ℂ) * ((N : ℂ) - ((b : ℂ) + 1) / 2)) =
      (b : ℂ) * (2 * (N : ℂ) - ((b : ℂ) + 1)) by ring]
    simp
  rw [mul_left_comm (2 : R)]
  congr 1
  conv_rhs =>
    rw [mul_add, ← mul_assoc (2 : R), hcoef]
  congr 1
  conv_rhs =>
    rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [map_add, map_sub, map_one, map_natCast]
  ring

/-- The monomial alternant of a partition, with zero for oversized partitions. -/
def hankelPolynomialAlternant (N : ℕ) (lam : HankelPartition) :
    MvPolynomial (Fin N) ℂ :=
  shiftedHankelDetFromRows (fun (i : Fin N) (m : ℕ) => (X i : MvPolynomial (Fin N) ℂ) ^ m) lam

private theorem shiftedHankelTraceFromRows_X_pow (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    shiftedHankelTraceFromRows
      (fun (i : Fin N) (m : ℕ) => (X i : MvPolynomial (Fin N) ℂ) ^ m) lam h =
      mvPowerSum N h * hankelPolynomialAlternant N lam := by
  by_cases hlen : lam.length ≤ N
  · let ψ (i : Fin N) (m : ℕ) : MvPolynomial (Fin N) ℂ := X i ^ m
    let A := shiftedHankelMatrixFromRows ψ lam 0
    let B := shiftedHankelMatrixFromRows ψ lam h
    let D := Matrix.diagonal (fun i : Fin N => (X i : MvPolynomial (Fin N) ℂ) ^ h)
    have hB : B = D * A := by
      simp only [B, D, A, shiftedHankelMatrixFromRows, ite_eq_left hlen]
      apply Matrix.ext
      intro i j
      simp only [Matrix.of_apply, Matrix.diagonal_mul, Nat.add_zero, ψ, pow_add, mul_comm]
    change (A.adjugate * B).trace = _
    rw [hB, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
    have hD : D.trace = mvPowerSum N h := Matrix.trace_diagonal _
    rw [hD, smul_eq_mul, mul_comm A.det]
    simp only [hankelPolynomialAlternant, shiftedHankelDetFromRows, ite_eq_left hlen]
    rfl
  · unfold hankelPolynomialAlternant
    have hn := Nat.lt_of_not_ge hlen
    rw [shiftedHankelTraceFromRows_eq_zero_of_length_lt _ _ _ hn,
      shiftedHankelDetFromRows_eq_zero_of_length_lt _ _ hn, mul_zero]

/-- The unweighted alternating identity on polynomial hook alternants. -/
theorem hankelPolynomialAlternant_hook_alternating (N r b : ℕ) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * mvPowerSum N h *
      hankelPolynomialAlternant N (hookByArmLeg r (b - h) hr)) =
      (∑ h ∈ Icc 1 b, (-1) ^ (h + 1) *
        hankelPolynomialAlternant N (hookByArmLeg (r + h) (b - h) (by omega))) +
      (b : MvPolynomial (Fin N) ℂ) * hankelPolynomialAlternant N (hookByArmLeg r b hr) := by
  have h := shiftedHankelTraceFromRows_hook_alternating
    (fun (i : Fin N) (m : ℕ) => (X i : MvPolynomial (Fin N) ℂ) ^ m) r b hr
  simp only [shiftedHankelTraceFromRows_X_pow, hankelPolynomialAlternant, ← mul_assoc] at h
  simp only [hankelPolynomialAlternant, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  linear_combination -h

/-- [69, Lemma 23] on the actual monomial alternants before the Hankel functional.
The Vandermonde factor writes the identity without division by a polynomial. -/
theorem weightedHookRow_polynomialAlternant (N r b : ℕ) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * hankelShiftDeriv N h (hankelVandermonde N) *
      hankelPolynomialAlternant N (hookByArmLeg r (b - h) hr)) =
      hankelVandermonde N *
        ((∑ h ∈ Icc 1 b, (-1) ^ (h + 1) * C ((N : ℂ) - (b : ℂ) - 1 + (h : ℂ)) *
          hankelPolynomialAlternant N (hookByArmLeg (r + h) (b - h) (by omega))) +
        C ((b : ℂ) * ((N : ℂ) - ((b : ℂ) + 1) / 2)) *
          hankelPolynomialAlternant N (hookByArmLeg r b hr)) := by
  let F (a c : ℕ) := hankelPolynomialAlternant N (hookByArmLeg (a + 1) c (by omega))
  have hF (a c : ℕ) :
      (∑ h ∈ Icc 1 c, (-1) ^ (h + 1) * mvPowerSum N h * F a (c - h)) =
        (∑ h ∈ Icc 1 c, (-1) ^ (h + 1) * F (a + h) (c - h)) + (c : MvPolynomial (Fin N) ℂ) * F a c := by
    simpa only [F, Nat.add_right_comm a] using
      hankelPolynomialAlternant_hook_alternating N (a + 1) c (Nat.succ_pos a)
  have hr' : r - 1 + 1 = r := by omega
  have hshift (h : ℕ) : r - 1 + h + 1 = r + h := by omega
  simpa only [F, hr', hshift] using weightedHookRow_deriv_of_unweighted N F hF (r - 1) b

private theorem polynomial_det_vandermonde (N : ℕ) :
    (Matrix.vandermonde (fun i : Fin N => (X i : MvPolynomial (Fin N) ℂ))).det =
      hankelVandermonde N := by
  classical
  rw [Matrix.det_vandermonde, hankelVandermonde, Finset.prod_filter, ← Finset.univ_product_univ,
    Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

private theorem derivation_prod_columnUpdate {R J : Type*} [CommRing R] [Algebra ℂ R]
    [DecidableEq J] (D : Derivation ℂ R R) (s : Finset J) (f : J → R) :
    D (∏ j ∈ s, f j) = ∑ k ∈ s, ∏ j ∈ s, Function.update f k (D (f k)) j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert ha, Finset.mul_sum]
    simp only [Finset.prod_insert ha, Function.update_self, Finset.prod_update_of_notMem ha]
    rw [add_comm]
    apply congrArg₂ (· + ·) (mul_comm _ _) ?_
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (show a ≠ k from fun h => ha (h ▸ hk))]

private theorem derivation_det_columnUpdate {R : Type*} [CommRing R] [Algebra ℂ R] {N : ℕ}
    (D : Derivation ℂ R R) (A : Matrix (Fin N) (Fin N) R) :
    D A.det = ∑ j, (A.updateCol j (fun i => D (A i j))).det := by
  simp only [Matrix.det_apply', map_sum, Derivation.leibniz, smul_eq_mul, Derivation.map_intCast,
    mul_zero, add_zero, derivation_prod_columnUpdate, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = k <;> simp [hj]

private theorem hankelShiftDeriv_X_pow (N h m : ℕ) (i : Fin N) :
    hankelShiftDeriv N h (X i ^ m) = C (m : ℂ) * X i ^ (m + h) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [(hankelShiftDeriv N h).leibniz_pow, nsmul_eq_mul, smul_eq_mul, hankelShiftDeriv_X,
      Nat.succ_sub_one, ← pow_add, map_natCast]
    congr 2
    omega

private theorem hankelShiftDeriv_hankelVandermonde_columnSum (N h : ℕ) :
    hankelShiftDeriv N h (hankelVandermonde N) =
      ∑ k : Fin N, C (k.val : ℂ) *
        (Matrix.of fun i j : Fin N =>
          (X i : MvPolynomial (Fin N) ℂ) ^ (j.val + if j = k then h else 0)).det := by
  rw [← polynomial_det_vandermonde, derivation_det_columnUpdate]
  apply Finset.sum_congr rfl
  intro k _
  let A := Matrix.vandermonde (fun i : Fin N => (X i : MvPolynomial (Fin N) ℂ))
  simp only [Matrix.vandermonde_apply, hankelShiftDeriv_X_pow]
  change (A.updateCol k (C (σ := Fin N) (k.val : ℂ) • (fun i : Fin N =>
    (X i : MvPolynomial (Fin N) ℂ) ^ (k.val + h)))).det = _
  rw [Matrix.det_updateCol_smul]
  congr 1
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  by_cases hj : j = k <;> simp [A, hj]

/-- Algebraic Andréief pairs the Vandermonde and a partition alternant. -/
theorem hankelPolynomialFunctional_vandermonde_mul_alternant (ψ : ℕ → ℂ)
    (N : ℕ) (lam : HankelPartition) :
    hankelPolynomialFunctional ψ (hankelVandermonde N * hankelPolynomialAlternant N lam) =
      (N.factorial : ℂ) * shiftedHankelDet ψ N lam := by
  by_cases hlen : lam.length ≤ N
  · have h := hankelPolynomialFunctional_det_mul_det ψ (Fin.val : Fin N → ℕ)
      (fun j => j.val + lam.part (N - 1 - j.val))
    rw [← polynomial_det_vandermonde N]
    simpa only [hankelPolynomialAlternant, shiftedHankelDetFromRows, shiftedHankelMatrixFromRows,
      shiftedHankelDet, shiftedHankelMatrix, ite_eq_left hlen, Nat.add_zero, shiftedHankelIndex,
      Nat.add_assoc, Matrix.vandermonde] using h
  · unfold hankelPolynomialAlternant
    have hn := Nat.lt_of_not_ge hlen
    rw [shiftedHankelDetFromRows_eq_zero_of_length_lt _ _ hn,
      shiftedHankelDet_eq_zero_of_length_lt _ _ _ hn, mul_zero, mul_zero, map_zero]

/-- The row-index contribution to the weighted shifted matrix. -/
def rowWeightedShiftedHankelMatrix {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) : Matrix (Fin N) (Fin N) R :=
  if lam.length ≤ N then Matrix.of fun i j =>
    (i.val : R) * ψ (shiftedHankelIndex N lam i j + h) else 0

/-- The cofactor inner product weighted by the untranslated row index. -/
def rowWeightedShiftedHankelTrace {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) : R :=
  ((shiftedHankelMatrix ψ N lam 0).adjugate *
    rowWeightedShiftedHankelMatrix ψ N lam h).trace

@[simp] theorem rowWeightedShiftedHankelTrace_eq_zero_of_length_lt {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) (hlen : N < lam.length) :
    rowWeightedShiftedHankelTrace ψ N lam h = 0 := by
  simp [rowWeightedShiftedHankelTrace, rowWeightedShiftedHankelMatrix, not_le.mpr hlen]

private theorem trace_adjugate_mul_eq_sum_det_updateRow {R J : Type*}
    [CommRing R] [Fintype J] [DecidableEq J] (A B : Matrix J J R) :
    (A.adjugate * B).trace = ∑ i, (A.updateRow i (fun j => B i j)).det := by
  have h := trace_adjugate_mul_eq_sum_det_updateCol A.transpose B.transpose
  simp only [← Matrix.adjugate_transpose, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.updateCol_transpose, Matrix.det_transpose, Matrix.transpose_apply] at h
  rw [Matrix.trace_mul_comm] at h
  exact h

/-- Differentiation of the Vandermonde becomes the row weight after applying
the product moment functional. -/
theorem hankelPolynomialFunctional_deriv_vandermonde_mul_alternant (ψ : ℕ → ℂ)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    hankelPolynomialFunctional ψ
      (hankelShiftDeriv N h (hankelVandermonde N) * hankelPolynomialAlternant N lam) =
      (N.factorial : ℂ) * rowWeightedShiftedHankelTrace ψ N lam h := by
  by_cases hlen : lam.length ≤ N
  · let e (j : Fin N) := j.val + lam.part (N - 1 - j.val)
    let A := shiftedHankelMatrix ψ N lam 0
    let B := rowWeightedShiftedHankelMatrix ψ N lam h
    have hAlt : hankelPolynomialAlternant N lam =
        (Matrix.of fun i j : Fin N => (X i : MvPolynomial (Fin N) ℂ) ^ e j).det := by
      simp only [hankelPolynomialAlternant, shiftedHankelDetFromRows, shiftedHankelMatrixFromRows,
        ite_eq_left hlen, Nat.add_zero, e]
    have hrow (k : Fin N) : (A.updateRow k (fun j => B k j)).det =
        (k.val : ℂ) * (Matrix.of fun i j : Fin N =>
          ψ (i.val + (if i = k then h else 0) + e j)).det := by
      have hB : (fun j => B k j) = (k.val : ℂ) • (fun j : Fin N => ψ (k.val + h + e j)) := by
        funext j
        simp only [B, rowWeightedShiftedHankelMatrix, ite_eq_left hlen, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul, shiftedHankelIndex, e]
        congr 2
        omega
      rw [hB, Matrix.det_updateRow_smul]
      congr 1
      apply congrArg Matrix.det
      apply Matrix.ext
      intro i j
      by_cases hi : i = k
      · subst i
        simp [Matrix.updateRow_apply, Matrix.of_apply]
      · simp only [Matrix.updateRow_apply, hi, ite_false, Matrix.of_apply, Nat.add_zero,
          A, shiftedHankelMatrix, ite_eq_left hlen, shiftedHankelIndex, e, Nat.add_assoc, Nat.zero_add]
    change _ = (N.factorial : ℂ) * (A.adjugate * B).trace
    rw [hankelShiftDeriv_hankelVandermonde_columnSum, Finset.sum_mul, map_sum,
      trace_adjugate_mul_eq_sum_det_updateRow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hrow, hAlt, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      hankelPolynomialFunctional_det_mul_det]
    ring
  · unfold hankelPolynomialAlternant
    have hn := Nat.lt_of_not_ge hlen
    rw [shiftedHankelDetFromRows_eq_zero_of_length_lt _ _ hn,
      rowWeightedShiftedHankelTrace_eq_zero_of_length_lt _ _ _ _ hn, mul_zero, mul_zero, map_zero]

/-- The weighted row contribution of [69, Lemma 23], in arm–leg indices. -/
theorem rowWeightedShiftedHankelTrace_hook_alternating
    (ψ : ℕ → ℂ) (N r b : ℕ) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1 : ℂ) ^ (h + 1) *
      rowWeightedShiftedHankelTrace ψ N (hookByArmLeg r (b - h) hr) h) =
      (∑ h ∈ Icc 1 b, (-1 : ℂ) ^ (h + 1) * ((N : ℂ) - (b : ℂ) - 1 + (h : ℂ)) *
        shiftedHankelDet ψ N (hookByArmLeg (r + h) (b - h) (by omega))) +
      (b : ℂ) * ((N : ℂ) - ((b : ℂ) + 1) / 2) *
        shiftedHankelDet ψ N (hookByArmLeg r b hr) := by
  let R := MvPolynomial (Fin N) ℂ
  let L : R →ₗ[ℂ] ℂ := hankelPolynomialFunctional ψ
  have hscale (c : ℂ) (f : R) : L (C c * f) = c * L f := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hsign (h : ℕ) : (-1 : R) ^ (h + 1) = C ((-1 : ℂ) ^ (h + 1)) := by
    rw [map_pow, map_neg, map_one]
  have htransportD (c : ℂ) (lam : HankelPartition) (h : ℕ) :
      L (C c * (hankelShiftDeriv N h (hankelVandermonde N) * hankelPolynomialAlternant N lam)) =
        (N.factorial : ℂ) * (c * rowWeightedShiftedHankelTrace ψ N lam h) := by
    rw [hscale]
    dsimp only [L]
    rw [hankelPolynomialFunctional_deriv_vandermonde_mul_alternant]
    ring
  have htransport (c : ℂ) (lam : HankelPartition) :
      L (hankelVandermonde N * (C c * hankelPolynomialAlternant N lam)) =
        (N.factorial : ℂ) * (c * shiftedHankelDet ψ N lam) := by
    rw [mul_left_comm (hankelVandermonde N), hscale]
    dsimp only [L]
    rw [hankelPolynomialFunctional_vandermonde_mul_alternant]
    ring
  have htransport₂ (c₁ c₂ : ℂ) (lam : HankelPartition) :
      L (hankelVandermonde N * (C c₁ * (C c₂ * hankelPolynomialAlternant N lam))) =
        (N.factorial : ℂ) * (c₁ * c₂ * shiftedHankelDet ψ N lam) := by
    rw [← mul_assoc (C c₁), ← map_mul, htransport]
  have h := congrArg L (weightedHookRow_polynomialAlternant N r b hr)
  simp only [mul_add, Finset.mul_sum, L.map_add, map_sum L, hsign, mul_assoc,
    htransportD, htransport₂, htransport] at h
  simp only [← Finset.mul_sum, ← mul_add] at h
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hh := mul_left_cancel₀ hN h
  simpa only [mul_assoc] using hh

end

end ExchangeableArrays
