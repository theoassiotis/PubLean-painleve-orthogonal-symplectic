import SymplecticOrthogonal.JacobiHankelHookTransport
import SymplecticOrthogonal.JacobiHankelHookRecurrence
import SymplecticOrthogonal.JacobiHankelAppendixB
import ExchangeableArrays.HankelWeightedAppendixTraceProducts
import Batteries.Tactic.OpenPrivate

/-! Exact Appendix products for the Jacobi hook recurrence. The entries vary
in a rational algebra, which includes the real formal higher-time series. -/

open Finset Matrix ExchangeableArrays
open ExchangeableArrays.HankelAppendix
open SymplecticOrthogonal.JacobiHankelAppendix

open private hookTail_apply RPrime_zero from ExchangeableArrays.HankelHookVectorRecurrence

namespace SymplecticOrthogonal

noncomputable section

private theorem algHom_map_hankelHookTraceTail {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S)
    (l : ℕ) (F : HankelPartition → ℕ → R) (i : Fin l) :
    f (hankelHookTraceTail l F i) = hankelHookTraceTail l (fun lam h => f (F lam h)) i := by
  rw [hankelHookTraceTail_apply, hankelHookTraceTail_apply]
  split_ifs
  · rfl
  · rw [map_sum]
    apply sum_congr rfl
    intro h hh
    rw [dite_eq_left (mem_Icc.mp hh).2, dite_eq_left (mem_Icc.mp hh).2, map_mul, map_pow,
      map_neg, map_one]

private theorem algHom_map_rat_mulVec {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → A) (i : Fin m) :
    f (((M.map (algebraMap ℚ A)).mulVec v) i) =
      ((M.map (algebraMap ℚ B)).mulVec fun j => f (v j)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, f.commutes]

private theorem algHom_map_hankelHookDet {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (E : ℕ → R) (N l : ℕ) (i : Fin l) :
    f (hankelHookDet E N l i) = hankelHookDet (fun m => f (E m)) N l i :=
  map_hankelHookDet f.toRingHom E N l i

private theorem algHom_map_shiftedHankelTrace {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (E : ℕ → R) (N : ℕ)
    (lam : HankelPartition) (h : ℕ) :
    f (shiftedHankelTrace E N lam h) = shiftedHankelTrace (fun m => f (E m)) N lam h :=
  map_shiftedHankelTrace f.toRingHom E N lam h

private theorem algHom_map_paddedHookTrace {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (E : ℕ → R)
    (N l d h : ℕ) (i : Fin l) :
    f (paddedHookTrace E N l d h i) = paddedHookTrace (fun m => f (E m)) N l d h i :=
  map_paddedHookTrace f.toRingHom E N l d h i

private theorem algHom_map_RStar {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (E : ℕ → R) (N l d : ℕ) (i : Fin l) :
    f (RStar E N l d i) = RStar (fun m => f (E m)) N l d i :=
  map_RStar f.toRingHom E N l d i

private theorem hankelHookTraceTail_complex_unweighted (z : ℕ → ℂ) (N l d : ℕ) :
    hankelHookTraceTail l (fun lam h => shiftedHankelTrace z N lam (h-d)) =
      lowerTraceVector z N l d := by
  funext i
  rw [hankelHookTraceTail_apply, lowerTraceVector]
  split_ifs
  · rfl
  · apply sum_congr rfl
    intro h hh
    rw [dite_eq_left (mem_Icc.mp hh).2, dite_eq_left (mem_Icc.mp hh).2]
    rfl

private theorem hankelHookTraceTail_complex_weighted (z : ℕ → ℂ) (N l d : ℕ) :
    hankelHookTraceTail l (fun lam h => weightedShiftedHankelTrace z N lam (h-d)) =
      weightedRLower z N l d := by
  funext i
  rw [hankelHookTraceTail_apply, weightedRLower_apply]

private theorem hankelHookTraceTail_complex_higher (z : ℕ → ℂ) (N l d : ℕ) :
    hankelHookTraceTail l (fun lam h => shiftedHankelTrace z N lam (h+d)) = RShift z N l d := by
  funext i
  rw [hankelHookTraceTail_apply, RShift, hookTail_apply]

private theorem B_mulVec_lower_of_complex {R : Type} [CommRing R] [Algebra ℚ R]
    (ψ : ℕ → R) (N l d m : ℕ) (M : Matrix (Fin l) (Fin m) ℚ)
    (T : ∀ {A : Type} [CommRing A], (ℕ → A) → ℕ → HankelPartition → ℕ → A)
    (hT : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (e : ℕ → A)
      (lam : HankelPartition) (h : ℕ), f (T e N lam h) = T (fun u => f (e u)) N lam h)
    (hComplex : ∀ z : ℕ → ℂ, (BAlgebra ℂ l).mulVec
      (hankelHookTraceTail l (fun lam h => T z N lam (h-d))) =
      (M.map (algebraMap ℚ ℂ)).mulVec (hankelHookDet z N m)) :
    (BAlgebra R l).mulVec (hankelHookTraceTail l (fun lam h => T ψ N lam (h-d))) =
      (M.map (algebraMap ℚ R)).mulVec (hankelHookDet ψ N m) := by
  funext i
  apply hankelEquation_of_complex_eval
    (fun {A} _ _ e => ((BAlgebra A l).mulVec
      (hankelHookTraceTail l (fun lam h => T e N lam (h-d)))) i)
    (fun {A} _ _ e => ((M.map (algebraMap ℚ A)).mulVec (hankelHookDet e N m)) i) _ _ _ ψ
  · intro A B _ _ _ _ f e
    have hm (lam : HankelPartition) (h : ℕ) :
        f (T e N lam h) = T (fun u => f (e u)) N lam h := hT f.toRingHom e lam h
    simp only [BAlgebra, algHom_map_rat_mulVec, algHom_map_hankelHookTraceTail, hm]
  · intro A B _ _ _ _ f e
    simp only [algHom_map_rat_mulVec, algHom_map_hankelHookDet]
  · exact fun z => congrFun (hComplex z) i

theorem B_mulVec_hankelHookTraceTail_one {R : Type} [CommRing R] [Algebra ℚ R]
    (ψ : ℕ → R) (N l : ℕ) (hl : 2 ≤ l) :
    (BAlgebra R l).mulVec (hankelHookTraceTail l (fun lam h => shiftedHankelTrace ψ N lam (h-1))) =
      (Q1Algebra R l).mulVec (hankelHookDet ψ N (l-1)) := by
  apply B_mulVec_lower_of_complex ψ N l 1 (l-1) (Q1Rat l) (fun {_} _ => shiftedHankelTrace)
  · exact fun f e lam h => map_shiftedHankelTrace f e N lam h
  · intro z
    rw [hankelHookTraceTail_complex_unweighted, BAlgebra_complex]
    change _ = (Q1Algebra ℂ l).mulVec _
    rw [Q1Algebra_complex]
    exact B_mulVec_R1_eq_Q1 z N l hl

theorem B_mulVec_hankelHookTraceTail_two {R : Type} [CommRing R] [Algebra ℚ R]
    (ψ : ℕ → R) (N l : ℕ) (hl : 3 ≤ l) :
    (BAlgebra R l).mulVec (hankelHookTraceTail l (fun lam h => shiftedHankelTrace ψ N lam (h-2))) =
      (hatQ2Algebra R l N).mulVec (hankelHookDet ψ N (l-2)) := by
  apply B_mulVec_lower_of_complex ψ N l 2 (l-2) (hatQ2Rat l N) (fun {_} _ => shiftedHankelTrace)
  · exact fun f e lam h => map_shiftedHankelTrace f e N lam h
  · intro z
    rw [hankelHookTraceTail_complex_unweighted, BAlgebra_complex]
    change _ = (hatQ2Algebra ℂ l N).mulVec _
    rw [hatQ2Algebra_complex, map_natCast]
    exact B_mulVec_R2_eq_hatQ2 z N l hl

theorem B_mulVec_weightedHankelHookTraceTail_one {R : Type} [CommRing R] [Algebra ℚ R]
    (ψ : ℕ → R) (N l : ℕ) (hN : 0 < N) (hl : 2 ≤ l) :
    (BAlgebra R l).mulVec (hankelHookTraceTail l (fun lam h => weightedShiftedHankelTrace ψ N lam (h-1))) =
      (tildeQ1Algebra R l N).mulVec (hankelHookDet ψ N (l-1)) := by
  apply B_mulVec_lower_of_complex ψ N l 1 (l-1) (tildeQ1Rat l N)
    (fun {_} _ => weightedShiftedHankelTrace)
  · exact fun f e lam h => map_weightedShiftedHankelTrace f e N lam h
  · intro z
    rw [hankelHookTraceTail_complex_weighted, BAlgebra_complex]
    change _ = (tildeQ1Algebra ℂ l N).mulVec _
    rw [tildeQ1Algebra_complex, map_natCast]
    exact B_mulVec_weightedRLower_one_eq_tildeQ1 z N hN l hl

theorem B_mulVec_weightedHankelHookTraceTail_two {R : Type} [CommRing R] [Algebra ℚ R]
    (ψ : ℕ → R) (N l : ℕ) (hN : 0 < N) (hl : 3 ≤ l) :
    (BAlgebra R l).mulVec (hankelHookTraceTail l (fun lam h => weightedShiftedHankelTrace ψ N lam (h-2))) =
      (tildeQ2Algebra R l N).mulVec (hankelHookDet ψ N (l-2)) := by
  apply B_mulVec_lower_of_complex ψ N l 2 (l-2) (tildeQ2Rat l N)
    (fun {_} _ => weightedShiftedHankelTrace)
  · exact fun f e lam h => map_weightedShiftedHankelTrace f e N lam h
  · intro z
    rw [hankelHookTraceTail_complex_weighted, BAlgebra_complex]
    change _ = (tildeQ2Algebra ℂ l N).mulVec _
    rw [tildeQ2Algebra_complex, map_natCast]
    exact B_mulVec_weightedRLower_two_eq_tildeQ2 z N hN l hl

theorem B_mulVec_hankelHookTraceTail_zero {R : Type} [CommRing R] [Algebra ℚ R]
    (ψ : ℕ → R) (N l : ℕ) :
    (BAlgebra R l).mulVec (hankelHookTraceTail l (fun lam h => shiftedHankelTrace ψ N lam h) -
      paddedHookTrace ψ N l 0 1) = hankelHookDet ψ N l := by
  funext i
  apply hankelEquation_of_complex_eval
    (fun {A} _ _ e => ((BAlgebra A l).mulVec
      (hankelHookTraceTail l (fun lam h => shiftedHankelTrace e N lam h) -
        paddedHookTrace e N l 0 1)) i)
    (fun {_} _ _ e => hankelHookDet e N l i) _ _ _ ψ
  · intro A B _ _ _ _ f e
    simp only [BAlgebra, algHom_map_rat_mulVec, Pi.sub_apply, map_sub,
      algHom_map_hankelHookTraceTail, algHom_map_shiftedHankelTrace, algHom_map_paddedHookTrace]
    rfl
  · exact fun f e => map_hankelHookDet f.toRingHom e N l i
  · intro z
    rw [show hankelHookTraceTail l (fun lam h => shiftedHankelTrace z N lam h) =
        RShift z N l 0 from by simpa only [Nat.add_zero] using
          hankelHookTraceTail_complex_higher z N l 0, BAlgebra_complex]
    have hz := B_mulVec_RPrime_zero z N l
    rw [RPrime_zero, ← sub_eq_neg_add] at hz
    exact congrFun hz i

theorem B_mulVec_hankelHookTraceTail_higher {R : Type} [CommRing R] [Algebra ℚ R]
    (ψ : ℕ → R) (N l d : ℕ) :
    (BAlgebra R l).mulVec (hankelHookTraceTail l (fun lam h => shiftedHankelTrace ψ N lam (h+d))) =
      (-1 : R)^d • ((higherQAlgebra R l d).mulVec (hankelHookDet ψ N (l+d))) +
      (BAlgebra R l).mulVec (RStar ψ N l d) := by
  funext i
  apply hankelEquation_of_complex_eval
    (fun {A} _ _ e => ((BAlgebra A l).mulVec
      (hankelHookTraceTail l (fun lam h => shiftedHankelTrace e N lam (h+d)))) i)
    (fun {A} _ _ e => ((-1 : A)^d •
      ((higherQAlgebra A l d).mulVec (hankelHookDet e N (l+d))) +
      (BAlgebra A l).mulVec (RStar e N l d)) i) _ _ _ ψ
  · intro A B _ _ _ _ f e
    simp only [BAlgebra, algHom_map_rat_mulVec, algHom_map_hankelHookTraceTail,
      algHom_map_shiftedHankelTrace]
  · intro A B _ _ _ _ f e
    simp only [BAlgebra, higherQAlgebra, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul, map_pow, map_neg, map_one, algHom_map_rat_mulVec, algHom_map_hankelHookDet,
      algHom_map_RStar]
  · intro z
    rw [hankelHookTraceTail_complex_higher, BAlgebra_complex, higherQAlgebra_complex,
      RShift_eq_RPrime_add_RStar, Matrix.mulVec_add, B_mulVec_RPrime_eq_higherQ]

end
end SymplecticOrthogonal
