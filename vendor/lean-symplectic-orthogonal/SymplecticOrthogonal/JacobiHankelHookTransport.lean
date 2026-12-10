module

public import ExchangeableArrays.ShiftedHankel
import Mathlib.Algebra.MvPolynomial.Funext

/-! Transport of integral-coefficient Hankel trace identities from complex
entries to formal real Jacobi entries. -/

open Finset ExchangeableArrays

@[expose] public noncomputable section

namespace SymplecticOrthogonal

-- These matrix maps are the generic part of
-- ExchangeableArrays.LaguerreAnalyticCoefficientBridge at e13e7bc0.
private theorem ringHom_map_shiftedHankelMatrix {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    f.mapMatrix (shiftedHankelMatrix ψ N lam h) =
      shiftedHankelMatrix (fun m => f (ψ m)) N lam h := by
  by_cases hlen : lam.length ≤ N
  · ext i j
    simp only [shiftedHankelMatrix, ite_eq_left hlen, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply]
  · simp [shiftedHankelMatrix, hlen]

private theorem ringHom_map_weightedShiftedHankelMatrix {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    f.mapMatrix (weightedShiftedHankelMatrix ψ N lam h) =
      weightedShiftedHankelMatrix (fun m => f (ψ m)) N lam h := by
  by_cases hlen : lam.length ≤ N
  · ext i j
    simp only [weightedShiftedHankelMatrix, ite_eq_left hlen, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, map_mul, map_natCast]
  · simp [weightedShiftedHankelMatrix, hlen]

private theorem ringHom_map_shiftedHankelDet {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) :
    f (shiftedHankelDet ψ N lam) = shiftedHankelDet (fun m => f (ψ m)) N lam := by
  by_cases h : lam.length ≤ N
  · simp only [shiftedHankelDet, ite_eq_left h, RingHom.map_det, ringHom_map_shiftedHankelMatrix]
  · simp [shiftedHankelDet, h]

private theorem ringHom_map_adjugate_mul_trace {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {N : ℕ} (A B : Matrix (Fin N) (Fin N) R) :
    f (A.adjugate * B).trace = ((f.mapMatrix A).adjugate * f.mapMatrix B).trace := by
  rw [AddMonoidHom.map_trace, Matrix.map_mul, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  rfl

private theorem ringHom_map_shiftedHankelTrace {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    f (shiftedHankelTrace ψ N lam h) = shiftedHankelTrace (fun m => f (ψ m)) N lam h := by
  simp only [shiftedHankelTrace, ringHom_map_adjugate_mul_trace, ringHom_map_shiftedHankelMatrix]

private theorem ringHom_map_weightedShiftedHankelTrace {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    f (weightedShiftedHankelTrace ψ N lam h) =
      weightedShiftedHankelTrace (fun m => f (ψ m)) N lam h := by
  simp only [weightedShiftedHankelTrace, ringHom_map_adjugate_mul_trace,
    ringHom_map_shiftedHankelMatrix, ringHom_map_weightedShiftedHankelMatrix]

private theorem intPolynomial_eq_of_complex_eval {P Q : MvPolynomial ℕ ℤ}
    (h : ∀ z : ℕ → ℂ, MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z P =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z Q) :
    P = Q := by
  apply MvPolynomial.funext
  intro x
  apply Int.cast_injective (α := ℂ)
  let i : ℤ →+* ℂ := Int.castRingHom ℂ
  have heval :
      i.comp (MvPolynomial.eval x) = MvPolynomial.eval₂Hom i (fun j => (x j : ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.eval_C, MvPolynomial.eval₂Hom_C]
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.eval_X, MvPolynomial.eval₂Hom_X']
      rfl
  change (i.comp (MvPolynomial.eval x)) P = (i.comp (MvPolynomial.eval x)) Q
  rw [heval]
  exact h _

/-- A relation between integral linear combinations of shifted traces and
determinants, checked on every complex entry sequence, holds in any
commutative ring. The weighted and unweighted trace coefficients are
kept separately. -/
theorem shiftedHankelTraceRelation_of_complex {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (I : Finset ℕ) (s d : ℕ → HankelPartition) (base : HankelPartition)
    (u w v : ℕ → ℤ) (v₀ : ℤ)
    (hComplex : ∀ z : ℕ → ℂ,
      (∑ h ∈ I, ((u h : ℂ) * shiftedHankelTrace z N (s h) h +
        (w h : ℂ) * weightedShiftedHankelTrace z N (s h) h)) =
      (∑ h ∈ I, (v h : ℂ) * shiftedHankelDet z N (d h)) +
        (v₀ : ℂ) * shiftedHankelDet z N base) :
    (∑ h ∈ I, ((u h : R) * shiftedHankelTrace ψ N (s h) h +
      (w h : R) * weightedShiftedHankelTrace ψ N (s h) h)) =
    (∑ h ∈ I, (v h : R) * shiftedHankelDet ψ N (d h)) +
      (v₀ : R) * shiftedHankelDet ψ N base := by
  let P := MvPolynomial ℕ ℤ
  let X : ℕ → P := MvPolynomial.X
  have hP :
      (∑ h ∈ I, ((u h : P) * shiftedHankelTrace X N (s h) h +
        (w h : P) * weightedShiftedHankelTrace X N (s h) h)) =
      (∑ h ∈ I, (v h : P) * shiftedHankelDet X N (d h)) +
        (v₀ : P) * shiftedHankelDet X N base := by
    apply intPolynomial_eq_of_complex_eval
    intro z
    simpa only [map_sum, map_add, map_mul, map_intCast, ringHom_map_shiftedHankelTrace,
      ringHom_map_weightedShiftedHankelTrace, ringHom_map_shiftedHankelDet,
      X, MvPolynomial.eval₂Hom_X'] using hComplex z
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ψ) hP
  simpa only [map_sum, map_add, map_mul, map_intCast, ringHom_map_shiftedHankelTrace,
    ringHom_map_weightedShiftedHankelTrace, ringHom_map_shiftedHankelDet,
    X, MvPolynomial.eval₂Hom_X'] using h


private theorem ratPolynomial_eq_of_complex_eval {P Q : MvPolynomial ℕ ℚ}
    (h : ∀ z : ℕ → ℂ, MvPolynomial.aeval z P = MvPolynomial.aeval z Q) : P = Q := by
  apply MvPolynomial.funext
  intro x
  apply Rat.cast_injective (α := ℂ)
  let i : ℚ →+* ℂ := algebraMap ℚ ℂ
  have heval : i.comp (MvPolynomial.eval x) = (MvPolynomial.aeval (fun j => i (x j))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change i (MvPolynomial.eval x (MvPolynomial.C r)) = MvPolynomial.aeval (fun j => i (x j)) (MvPolynomial.C r)
      rw [MvPolynomial.eval_C, MvPolynomial.aeval_C]
    · intro j
      change i (MvPolynomial.eval x (MvPolynomial.X j)) = MvPolynomial.aeval (fun j => i (x j)) (MvPolynomial.X j)
      rw [MvPolynomial.eval_X, MvPolynomial.aeval_X]
  change (i.comp (MvPolynomial.eval x)) P = (i.comp (MvPolynomial.eval x)) Q
  rw [heval]
  exact h _

/-- An identity determined by rational polynomial expressions in the entries
can be checked on every complex entry sequence and then used in any rational
algebra. Each side must commute with rational-algebra maps. -/
theorem hankelEquation_of_complex_eval {R : Type} [CommRing R] [Algebra ℚ R]
    (F G : ∀ {A : Type} [CommRing A] [Algebra ℚ A], (ℕ → A) → A)
    (hF : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
      (f : A →ₐ[ℚ] B) (ψ : ℕ → A), f (F ψ) = F (fun m => f (ψ m)))
    (hG : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
      (f : A →ₐ[ℚ] B) (ψ : ℕ → A), f (G ψ) = G (fun m => f (ψ m)))
    (hComplex : ∀ z : ℕ → ℂ, F z = G z) (ψ : ℕ → R) : F ψ = G ψ := by
  let X : ℕ → MvPolynomial ℕ ℚ := MvPolynomial.X
  have hP : F X = G X := by
    apply ratPolynomial_eq_of_complex_eval
    intro z
    rw [hF, hG]
    simpa only [X, MvPolynomial.aeval_X] using hComplex z
  have h := congrArg (MvPolynomial.aeval ψ) hP
  rw [hF, hG] at h
  simpa only [X, MvPolynomial.aeval_X] using h


end SymplecticOrthogonal
