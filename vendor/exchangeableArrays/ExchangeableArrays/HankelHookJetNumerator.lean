import ExchangeableArrays.HankelHookFormalRecurrence

/-! The first-time and shifted higher-time jets in the numerator of (54). -/

noncomputable section

open Finset MvPowerSeries Matrix
open scoped BigOperators

namespace ExchangeableArrays.HankelAppendix

/-- The hook vector with one final zero used in the numerator of (54). -/
def paddedHookDet {R : Type*} [CommRing R] (ψ : ℕ → R) (N l r : ℕ) (i : Fin l) : R :=
  if hi : i.val+1 < l then hankelHookDet ψ N (l-1+r) ⟨i.val+r, by omega⟩ else 0

/-- Normalize each formal hook coefficient by the product of the coordinate factorials. -/
def hookVectorCoefficient {k l : ℕ} (α : Fin k →₀ ℕ) (v : Fin l → MvPowerSeries (Fin k) ℂ) :
    Fin l → ℂ := fun i => factorialNormalizedCoeff α (v i)

theorem factorialNormalizedCoeff_appendixMulVec {k l m : ℕ} (α : Fin k →₀ ℕ)
    (M : Matrix (Fin l) (Fin m) ℂ) (v : Fin m → MvPowerSeries (Fin k) ℂ) (i : Fin l) :
    factorialNormalizedCoeff α (appendixMulVec M v i) =
      M.mulVec (hookVectorCoefficient α v) i := by
  simp only [appendixMulVec, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
    ← MvPowerSeries.c_eq_algebraMap, factorialNormalizedCoeff_C_mul, hookVectorCoefficient]

/-- The first-time operator in (51), after taking an arbitrary higher-time jet. -/
theorem factorialNormalizedCoeff_paddedHookTrace_one (k N d l r : ℕ) (hN : 0 < N)
    (t : ℝ) (α : Fin k →₀ ℕ) (i : Fin l) :
    let ψ (u : ℝ) := fun m => integerLaguerreJet k N d m (u : ℂ)
    let F (u : ℝ) := factorialNormalizedCoeff α (paddedHookDet (ψ u) N l r i)
    factorialNormalizedCoeff α (paddedHookTrace (ψ t) N l r 1 i) =
      -(N : ℂ)/2 * deriv F t + (N : ℂ)/2 * F t := by
  dsimp only
  by_cases hi : i.val+1 < l
  · let lam := hookHankelPartition (l-1+r) (i.val+r+1) (by omega) (by omega)
    have h := (hasDerivAt_coeff_integerLaguerreHankelJet k N d hN lam t α).const_mul
      (∏ j : Fin k, ((α j).factorial : ℂ))
    simp only [paddedHookTrace, paddedHookDet, dite_eq_left hi, hankelHookTrace, hankelHookDet,
      factorialNormalizedCoeff_apply]
    rw [h.deriv]
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp [hNc]
    ring
  · simp [paddedHookTrace, paddedHookDet, hi]

/-- A higher-time translated trace raises exactly one coefficient index. -/
theorem factorialNormalizedCoeff_paddedHookTrace_higher (k N d l r : ℕ) (hN : 0 < N)
    (t : ℂ) (α : Fin k →₀ ℕ) (j : Fin k) (i : Fin l) :
    let ψ := fun m => integerLaguerreJet k N d m t
    factorialNormalizedCoeff α (paddedHookTrace ψ N l r (j.val+2) i) =
      (N : ℂ) * factorialNormalizedCoeff (α+Finsupp.single j 1) (paddedHookDet ψ N l r i) := by
  dsimp only
  by_cases hi : i.val+1 < l
  · let lam := hookHankelPartition (l-1+r) (i.val+r+1) (by omega) (by omega)
    have h := integerLaguerreFormalDet_pderiv k N d hN lam t j
    dsimp only at h
    simp only [paddedHookTrace, paddedHookDet, dite_eq_left hi, hankelHookTrace, hankelHookDet]
    rw [← h, factorialNormalizedCoeff_C_mul, factorialNormalizedCoeff_pderiv]
  · simp [paddedHookTrace, paddedHookDet, hi]

private theorem factorialNormalizedCoeff_sign_mul {k : ℕ} (α : Fin k →₀ ℕ) (r : ℕ)
    (F : MvPowerSeries (Fin k) ℂ) :
    factorialNormalizedCoeff α ((-1 : MvPowerSeries (Fin k) ℂ)^r * F) =
      (-1 : ℂ)^r * factorialNormalizedCoeff α F := by
  simpa only [map_pow, map_neg, map_one] using factorialNormalizedCoeff_C_mul α ((-1 : ℂ)^r) F

/-- The starred part of (54), with its first-, last-, and intermediate-time
operators expressed on normalized coefficient indices. -/
theorem factorialNormalizedCoeff_RStar (k N d l r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (hrk : r ≤ k) (t : ℝ) (α : Fin k →₀ ℕ) (i : Fin l) :
    let ψ (u : ℝ) := fun m => integerLaguerreJet k N d m (u : ℂ)
    let F (β : Fin k →₀ ℕ) (b : ℕ) (u : ℝ) := factorialNormalizedCoeff β (paddedHookDet (ψ u) N l b i)
    let q : Fin k := ⟨r-1, by omega⟩
    factorialNormalizedCoeff α (RStar (ψ t) N l r i) =
      (-1 : ℂ)^r * (-(N : ℂ)/2*deriv (F α r) t + (N : ℂ)/2*F α r t) +
      (N : ℂ)*F (α+Finsupp.single q 1) 0 t +
      (N : ℂ)*∑ h ∈ Icc 2 r, if hh : 2 ≤ h ∧ h ≤ r then
        (-1 : ℂ)^(h+r+1) * F (α+Finsupp.single ⟨h-2, by omega⟩ 1) (r+1-h) t else 0 := by
  dsimp only
  rw [RStar_eq_three_terms _ _ _ _ hr]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_add, map_sum,
    factorialNormalizedCoeff_sign_mul, factorialNormalizedCoeff_paddedHookTrace_one _ _ _ _ _ hN]
  let q : Fin k := ⟨r-1, by omega⟩
  have hq : q.val+2=r+1 := by dsimp [q]; omega
  have h := factorialNormalizedCoeff_paddedHookTrace_higher k N d l 0 hN (t : ℂ) α q i
  dsimp only at h
  rw [hq] at h
  rw [h, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro u hu
  have hu' := mem_Icc.mp hu
  rw [dite_eq_left hu']
  let j : Fin k := ⟨u-2, by omega⟩
  have hj : j.val+2=u := by dsimp [j]; omega
  have h₁ := factorialNormalizedCoeff_paddedHookTrace_higher k N d l (r+1-u) hN (t : ℂ) α j i
  dsimp only at h₁
  rw [hj] at h₁
  rw [h₁]
  change (-1 : ℂ)^(u+r+1)*_ = _
  simp only [j, mul_left_comm]

/-- The signed Q term and the starred B term for a single step of (54). -/
def hookVectorNumeratorStep {R : Type*} [CommRing R] [Algebra ℂ R]
    (ψ : ℕ → R) (N l r : ℕ) : Fin l → R :=
  (-1 : R)^r • appendixMulVec (higherQ l r) (hankelHookDet ψ N (l+r)) +
    appendixMulVec (B l) (RStar ψ N l r)

private theorem hookVectorNumeratorStep_apply {R : Type*} [CommRing R] [Algebra ℂ R]
    (ψ : ℕ → R) (N l r : ℕ) (i : Fin l) :
    hookVectorNumeratorStep ψ N l r i =
      (-1 : R)^r * appendixMulVec (higherQ l r) (hankelHookDet ψ N (l+r)) i +
        appendixMulVec (B l) (RStar ψ N l r) i := rfl

theorem factorialNormalizedCoeff_hookVectorNumeratorStep {k : ℕ} (α : Fin k →₀ ℕ)
    (ψ : ℕ → MvPowerSeries (Fin k) ℂ) (N l r : ℕ) (i : Fin l) :
    factorialNormalizedCoeff α (hookVectorNumeratorStep ψ N l r i) =
      (-1 : ℂ)^r * (higherQ l r).mulVec (hookVectorCoefficient α (hankelHookDet ψ N (l+r))) i +
        (B l).mulVec (hookVectorCoefficient α (RStar ψ N l r)) i := by
  simp only [hookVectorNumeratorStep_apply, map_add, factorialNormalizedCoeff_sign_mul,
    factorialNormalizedCoeff_appendixMulVec]

/-- Each time factor in the numerator lowers the corresponding coefficient index.
The two parts of an adjacent difference and the final time are exposed separately. -/
theorem factorialNormalizedCoeff_hookVectorNumerator (k N d l : ℕ) (t : ℂ) (s : ℂ)
    (α : Fin (k+1) →₀ ℕ) (i : Fin l) :
    let ψ := fun m => integerLaguerreJet (k+1) N d m t
    let F (r : ℕ) := hookVectorCoefficient α (hankelHookDet ψ N r)
    let S (r : ℕ) (j : Fin (k+1)) :=
      ((j.val+2 : ℕ) : ℂ)*(α j : ℂ) *
        factorialNormalizedCoeff (α-Finsupp.single j 1) (hookVectorNumeratorStep ψ N l r i)
    factorialNormalizedCoeff α (hookVectorNumerator ψ N l s t
      (formalHankelStepShift k) (formalHankelStepCoefficient k) i) =
      (2*t)*(Q1 l).mulVec (F (l-1)) i + (N : ℂ)*(Q0 l s).mulVec (F (l-1)) i +
      (N : ℂ)*(Q2 l N s).mulVec (F (l-2)) i +
      ((∑ j : Fin k, (S (j.val+1) j.castSucc - S (j.val+1) j.succ)) +
        S (k+1) (Fin.last k)) := by
  dsimp only
  simp only [hookVectorNumerator, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ← MvPowerSeries.c_eq_algebraMap, ← map_natCast (C (σ := Fin (k+1)) (R := ℂ)),
    map_add, map_sum, factorialNormalizedCoeff_C_mul, factorialNormalizedCoeff_appendixMulVec]
  congr 1
  rw [Fintype.sum_sum_type]
  simp only [formalHankelStepCoefficient, formalHankelStepShift, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, ← hookVectorNumeratorStep_apply]
  have he (r : ℕ) (j : Fin (k+1)) :
      factorialNormalizedCoeff α
        (formalTimeMonomial k j * hookVectorNumeratorStep (fun m => integerLaguerreJet (k+1) N d m t) N l r i) =
      ((j.val+2 : ℕ) : ℂ)*(α j : ℂ) * factorialNormalizedCoeff (α-Finsupp.single j 1)
        (hookVectorNumeratorStep (fun m => integerLaguerreJet (k+1) N d m t) N l r i) := by
    simp only [formalTimeMonomial, ← map_natCast (C (σ := Fin (k+1)) (R := ℂ)), mul_assoc,
      factorialNormalizedCoeff_C_mul, factorialNormalizedCoeff_X_mul]
  simp only [sub_mul, map_sub, he]

end ExchangeableArrays.HankelAppendix
