import ExchangeableArrays.HankelAppendixLowerMatrices
import ExchangeableArrays.HankelAppendixTraceProducts
import ExchangeableArrays.LaguerreAnalyticCoefficientBridge
import ExchangeableArrays.LaguerreAnalyticRecurrence

/-! The hook-vector recurrence of Proposition 4.11, with the time denominator cleared. -/

noncomputable section

open Finset Matrix
open scoped BigOperators

namespace ExchangeableArrays.HankelAppendix

private def evaluateTrace (lam : HankelPartition) (h : ℕ) :
    (HankelPartition → ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := f lam h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In the nonfinal coordinates we omit the first translate. The range of the
last coordinate is the empty-partition trace. -/
private def hookTail (l : ℕ) : (HankelPartition → ℕ → ℂ) →ₗ[ℂ] (Fin l → ℂ) :=
  LinearMap.pi fun j =>
    if hlast : j.val+1 = l then evaluateTrace emptyHankelPartition l
    else ∑ h ∈ Icc 2 (j.val+1), if hh : h ≤ j.val+1 then
      (-1 : ℂ)^h • evaluateTrace (hookHankelPartition (l-h) (j.val+1-h+1)
        (by omega) (by have := j.isLt; omega)) h
      else 0

private theorem hookTail_apply (l : ℕ) (F : HankelPartition → ℕ → ℂ) (j : Fin l) :
    hookTail l F j = if hlast : j.val+1 = l then F emptyHankelPartition l
      else ∑ h ∈ Icc 2 (j.val+1), if hh : h ≤ j.val+1 then
        (-1 : ℂ)^h * F (hookHankelPartition (l-h) (j.val+1-h+1)
          (by omega) (by have := j.isLt; omega)) h else 0 := by
  unfold hookTail
  simp only [LinearMap.pi_apply]
  split_ifs with hj
  · rfl
  · simp only [LinearMap.sum_apply]
    apply sum_congr rfl
    intro h hm
    rw [dite_eq_left (mem_Icc.mp hm).2, dite_eq_left (mem_Icc.mp hm).2]
    rfl

private theorem hookTail_congr (l : ℕ) (hl : 2 ≤ l) {F G : HankelPartition → ℕ → ℂ}
    (h : ∀ lam r, 2 ≤ r → F lam r = G lam r) : hookTail l F = hookTail l G := by
  funext j
  rw [hookTail_apply, hookTail_apply]
  split_ifs
  · exact h _ _ hl
  · apply sum_congr rfl
    intro k hk
    rw [dite_eq_left (mem_Icc.mp hk).2, dite_eq_left (mem_Icc.mp hk).2, h _ _ (mem_Icc.mp hk).1]

/-- A vector of `l-1` successive hook shapes followed by zero. The first
hook has `offset+1` rows and total size `l-1+offset`. -/
def paddedHookTrace {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N l offset h : ℕ) (j : Fin l) : R :=
  if hj : j.val+1 < l then
    hankelHookTrace ψ N (l-1+offset) ⟨j.val+offset, by omega⟩ h
  else 0

/-- The higher trace vector before the split into its primed and starred parts. -/
def RShift (ψ : ℕ → ℂ) (N l r : ℕ) : Fin l → ℂ :=
  hookTail l (fun lam h => shiftedHankelTrace ψ N lam (h+r))

/-- The weighted versions of `R₁` and `R₂`, indexed by the delay. -/
def weightedRLower (ψ : ℕ → ℂ) (N l d : ℕ) : Fin l → ℂ :=
  hookTail l (fun lam h => weightedShiftedHankelTrace ψ N lam (h-d))

/-- The weighted lower vector, expanded on each hook coordinate. -/
theorem weightedRLower_apply (ψ : ℕ → ℂ) (N l d : ℕ) (j : Fin l) :
    weightedRLower ψ N l d j = if hlast : j.val+1 = l then
      weightedShiftedHankelTrace ψ N emptyHankelPartition (l-d)
    else ∑ h ∈ Icc 2 (j.val+1), if hh : h ≤ j.val+1 then
      (-1 : ℂ)^h * weightedShiftedHankelTrace ψ N
        (hookHankelPartition (l-h) (j.val+1-h+1) (by omega) (by have := j.isLt; omega)) (h-d)
      else 0 := hookTail_apply _ _ _

/-- The starred vector in Proposition 4.11, expressed using the padded hook traces. -/
def RStar {R : Type*} [CommRing R] (ψ : ℕ → R) (N l r : ℕ) : Fin l → R :=
  ∑ h ∈ Icc 1 (r+1), (-1 : R)^(h+r+1) • paddedHookTrace ψ N l (r+1-h) h

/-- The first, last, and intermediate terms of the starred combination. -/
theorem RStar_eq_three_terms {R : Type*} [CommRing R] (ψ : ℕ → R) (N l r : ℕ)
    (hr : 0 < r) : RStar ψ N l r =
      (-1 : R)^r • paddedHookTrace ψ N l r 1 + paddedHookTrace ψ N l 0 (r+1) +
        ∑ h ∈ Icc 2 r, (-1 : R)^(h+r+1) • paddedHookTrace ψ N l (r+1-h) h := by
  have hfirst : Icc 1 (r+1) = insert 1 (Icc 2 (r+1)) := by
    ext h; simp only [mem_Icc, mem_insert]; omega
  have hlast : Icc 2 (r+1) = insert (r+1) (Icc 2 r) := by
    ext h; simp only [mem_Icc, mem_insert]; omega
  have hsign : (-1 : R)^(1+r+1) = (-1 : R)^r := by
    rw [show 1+r+1=r+2 by omega, pow_add]; simp
  have hend : (-1 : R)^((r+1)+r+1) = 1 := by
    rw [show (r+1)+r+1 = 2*(r+1) by omega, pow_mul]; simp
  rw [RStar, hfirst, sum_insert (by simp), hlast, sum_insert (by simp), hsign, hend]
  simp only [Nat.add_sub_cancel, Nat.sub_self, one_smul, add_assoc]

private theorem hankelHookTrace_congr (ψ : ℕ → ℂ) (N : ℕ) {l m h h' : ℕ}
    {j : Fin l} {i : Fin m} (hl : l=m) (hi : j.val=i.val) (hh : h=h') :
    hankelHookTrace ψ N l j h = hankelHookTrace ψ N m i h' := by
  subst m
  subst h'
  rw [Fin.ext hi]

/-- The primed and starred vectors exactly recover the higher trace vector. -/
theorem RShift_eq_RPrime_add_RStar (ψ : ℕ → ℂ) (N l r : ℕ) :
    RShift ψ N l r = RPrime ψ N l r + RStar ψ N l r := by
  funext j
  simp only [RShift, hookTail_apply, Pi.add_apply]
  by_cases hj : j.val+1 = l
  · simp only [dite_eq_left hj, RPrime, RStar, Finset.sum_apply, Pi.smul_apply, paddedHookTrace,
      dite_eq_right (not_lt_of_ge hj.ge), smul_zero, sum_const_zero, add_zero]
  · have hjl : j.val+1 < l := by have := j.isLt; omega
    simp only [dite_eq_right hj, RPrime, RStar, Finset.sum_apply, Pi.smul_apply, paddedHookTrace,
      dite_eq_left hjl, smul_eq_mul]
    let b := j.val+1+r
    let a (h : ℕ) : ℂ := if hh : h ≤ b then (-1 : ℂ)^(h+r) *
        hankelHookTrace ψ N (l+r-h) ⟨b-h, by dsimp [b]; omega⟩ h else 0
    change _ = (∑ h ∈ Icc 1 b, a h) + ∑ h ∈ Icc 1 (r+1), _
    have hsplit : (∑ h ∈ Icc 1 b, a h) =
        (∑ h ∈ Icc 1 (r+1), a h) + ∑ h ∈ Icc (r+2) b, a h := by
      simp only [← Ico_add_one_right_eq_Icc]
      exact (sum_Ico_consecutive a (by omega) (by dsimp [b]; omega)).symm
    have hcancel : (∑ h ∈ Icc 1 (r+1), (-1 : ℂ)^(h+r+1) *
        hankelHookTrace ψ N (l-1+(r+1-h)) ⟨j.val+(r+1-h), by omega⟩ h) =
        -(∑ h ∈ Icc 1 (r+1), a h) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro h hh
      have hv := (mem_Icc.mp hh).2
      have hb : h ≤ b := by dsimp [b]; omega
      unfold a
      rw [dite_eq_left hb, pow_succ, mul_neg_one, neg_mul]
      apply congrArg (fun z : ℂ => -((-1 : ℂ)^(h+r)*z))
      exact hankelHookTrace_congr ψ N (by omega) (by dsimp [b]; omega) rfl
    have hcancel' (x y : ℂ) : x+y+(-x) = y := by ring
    rw [hsplit, hcancel, hcancel']
    have htranslate : (∑ h ∈ Icc (r+2) b, a h) =
        ∑ h ∈ Icc 2 (j.val+1), a (h+r) := by
      simp only [← Ico_add_one_right_eq_Icc]
      have ht := sum_Ico_add' a 2 (j.val+1+1) r
      have h₀ : 2+r=r+2 := by omega
      have h₁ : j.val+1+1+r=b+1 := by dsimp [b]; omega
      rw [h₀,h₁] at ht
      exact ht.symm
    rw [htranslate]
    apply sum_congr rfl
    intro h hh
    have hle := (mem_Icc.mp hh).2
    have hb : h+r ≤ b := by dsimp [b]; omega
    simp only [a, dite_eq_left hle, dite_eq_left hb]
    have hs : (-1 : ℂ)^(h+r+r) = (-1 : ℂ)^h := by
      rw [pow_add (-1 : ℂ) (h+r) r, pow_add (-1 : ℂ) h r, mul_assoc, ← mul_pow]
      simp
    rw [hs]
    apply congrArg (fun z : ℂ => (-1 : ℂ)^h*z)
    change hankelHookTrace ψ N (l-h) ⟨j.val+1-h, by omega⟩ (h+r) = _
    exact hankelHookTrace_congr ψ N (by omega) (by dsimp [b]; omega) rfl

private theorem hookTail_unweighted_one (ψ : ℕ → ℂ) (N l : ℕ) :
    hookTail l (fun lam h => shiftedHankelTrace ψ N lam (h-1)) = R1 ψ N l := by
  funext j
  rw [hookTail_apply, R1, lowerTraceVector]
  split_ifs with hj
  · rfl
  · apply sum_congr rfl
    intro h hh
    rw [dite_eq_left (mem_Icc.mp hh).2, dite_eq_left (mem_Icc.mp hh).2]
    rfl

private theorem hookTail_unweighted_two (ψ : ℕ → ℂ) (N l : ℕ) :
    hookTail l (fun lam h => shiftedHankelTrace ψ N lam (h-2)) = R2 ψ N l := by
  funext j
  rw [hookTail_apply, R2, lowerTraceVector]
  split_ifs with hj
  · rfl
  · apply sum_congr rfl
    intro h hh
    rw [dite_eq_left (mem_Icc.mp hh).2, dite_eq_left (mem_Icc.mp hh).2]
    rfl

private theorem RPrime_zero (ψ : ℕ → ℂ) (N l : ℕ) :
    RPrime ψ N l 0 = -paddedHookTrace ψ N l 0 1 + RShift ψ N l 0 := by
  funext j
  have hj := j.isLt
  by_cases hj' : j.val+1=l
  · simp [RPrime, paddedHookTrace, RShift, hookTail_apply, hj']
  · have hjl : j.val+1<l := by omega
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [RPrime, dite_eq_right hj', RShift, hookTail_apply, dite_eq_right hj', paddedHookTrace,
      dite_eq_left hjl]
    simp only [Nat.add_zero]
    have hEq : Icc 1 (j.val+1) = insert 1 (Icc 2 (j.val+1)) := by
      ext h
      simp only [mem_Icc, mem_insert]
      omega
    rw [hEq, sum_insert (by simp), dite_eq_left (show 1 ≤ j.val+1 by omega)]
    simp only [pow_one, neg_one_mul, Nat.add_sub_cancel]
    congr 1

/-- The zero-delay alternating trace vector recovers the original hook vector. -/
theorem B_mulVec_RPrime_zero (ψ : ℕ → ℂ) (N l : ℕ) :
    (B l).mulVec (RPrime ψ N l 0) = hankelHookDet ψ N l := by
  rw [RPrime_eq_shiftedSignedHookCombination]
  change (B l).mulVec (signedHookCombination l (signedHookDetData ψ N l)) = _
  rw [B_mulVec_signedHookCombination]
  funext j
  rw [signedHookDetData, dite_eq_left j.isLt, ← mul_assoc, ← mul_pow]
  simp

/-- The unexpanded cleared hook recurrence in the proof of Proposition 4.11. -/
theorem shiftedHankelHookVector_cleared_tail {J : Type*} [Fintype J]
    (ψ : ℕ → ℂ) (N l : ℕ) (hl : 2 ≤ l) (a s t : ℂ) (δ : J → ℕ) (c : J → ℂ)
    (hrec : ∀ lam r, a*shiftedHankelTrace ψ N lam (r+2) =
      hankelTraceForcing ψ N lam s t r + ∑ j, c j*shiftedHankelTrace ψ N lam (r+2+δ j)) :
    a • hankelHookDet ψ N l = (B l).mulVec
      (-a • paddedHookTrace ψ N l 0 1 +
      (((N : ℂ)*((N : ℂ)+s-1)) • R2 ψ N l - (N : ℂ) • weightedRLower ψ N l 2 +
      ((N : ℂ)*(1-2*(N : ℂ)-2*s)+2*t) • R1 ψ N l + (N : ℂ) • weightedRLower ψ N l 1 +
      ∑ j, c j • RShift ψ N l (δ j))) := by
  have hR := congrArg (fun v : Fin l → ℂ => a • v) (RPrime_zero ψ N l)
  rw [smul_add, smul_neg, ← neg_smul] at hR
  have hTail : a • RShift ψ N l 0 =
      ((N : ℂ)*((N : ℂ)+s-1)) • R2 ψ N l - (N : ℂ) • weightedRLower ψ N l 2 +
      ((N : ℂ)*(1-2*(N : ℂ)-2*s)+2*t) • R1 ψ N l + (N : ℂ) • weightedRLower ψ N l 1 +
      ∑ j, c j • RShift ψ N l (δ j) := by
    simp only [RShift, weightedRLower, ← hookTail_unweighted_one ψ N l,
      ← hookTail_unweighted_two ψ N l, ← map_smul, ← map_add, ← map_sub, ← map_sum]
    apply hookTail_congr l hl
    intro lam h hh
    have he : h-2+2 = h := Nat.sub_add_cancel hh
    have he' : h-2+1 = h-1 := by omega
    simpa only [hankelTraceForcing, he, he', Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      Finset.sum_apply, smul_eq_mul, Nat.add_zero] using hrec lam (h-2)
  rw [hTail] at hR
  have hB := congrArg ((B l).mulVec) hR
  rw [mulVec_smul, B_mulVec_RPrime_zero] at hB
  simpa only [add_assoc] using hB

/-- Apply a complex Appendix matrix after embedding its coefficients into a
complex algebra. This also applies to the formal higher-time series. -/
def appendixMulVec {R : Type*} [CommRing R] [Algebra ℂ R] {l m : ℕ}
    (M : Matrix (Fin l) (Fin m) ℂ) (v : Fin m → R) : Fin l → R :=
  (M.map (algebraMap ℂ R)).mulVec v

@[simp] theorem appendixMulVec_complex {l m : ℕ} (M : Matrix (Fin l) (Fin m) ℂ)
    (v : Fin m → ℂ) : appendixMulVec M v = M.mulVec v := by
  unfold appendixMulVec
  congr 1

/-- The numerator of the hook recurrence, with final-time and adjacent
translations indexed by the same letters as (50). -/
def hookVectorNumerator {J R : Type*} [Fintype J] [CommRing R] [Algebra ℂ R]
    (ψ : ℕ → R) (N l : ℕ) (s t : ℂ) (δ : J → ℕ) (c : J → R) : Fin l → R :=
  algebraMap ℂ R (2*t) • appendixMulVec (Q1 l) (hankelHookDet ψ N (l-1)) +
    (N : R) • appendixMulVec (Q0 l s) (hankelHookDet ψ N (l-1)) +
    (N : R) • appendixMulVec (Q2 l N s) (hankelHookDet ψ N (l-2)) +
    ∑ j, c j • ((-1 : R)^(δ j) • appendixMulVec (higherQ l (δ j)) (hankelHookDet ψ N (l+δ j)) +
      appendixMulVec (B l) (RStar ψ N l (δ j)))

/-- The four lower matrix products turn the tail recurrence into its
source numerator, with the signed higher matrix contributions. -/
theorem shiftedHankelHookVector_cleared_of_weightedProducts {J : Type*} [Fintype J]
    (ψ : ℕ → ℂ) (N l : ℕ) (hl : 3 ≤ l) (a s t : ℂ) (δ : J → ℕ) (c : J → ℂ)
    (hrec : ∀ lam r, a*shiftedHankelTrace ψ N lam (r+2) =
      hankelTraceForcing ψ N lam s t r + ∑ j, c j*shiftedHankelTrace ψ N lam (r+2+δ j))
    (hw₁ : (B l).mulVec (weightedRLower ψ N l 1) = (tildeQ1 l N).mulVec (hankelHookDet ψ N (l-1)))
    (hw₂ : (B l).mulVec (weightedRLower ψ N l 2) = (tildeQ2 l N).mulVec (hankelHookDet ψ N (l-2))) :
    a • (hankelHookDet ψ N l + (B l).mulVec (paddedHookTrace ψ N l 0 1)) =
      hookVectorNumerator ψ N l s t δ c := by
  have h := shiftedHankelHookVector_cleared_tail ψ N l (by omega) a s t δ c hrec
  have hhigher (j : J) : (B l).mulVec (RShift ψ N l (δ j)) =
      (-1 : ℂ)^(δ j) • (higherQ l (δ j)).mulVec (hankelHookDet ψ N (l+δ j)) +
      (B l).mulVec (RStar ψ N l (δ j)) := by
    rw [RShift_eq_RPrime_add_RStar, mulVec_add, B_mulVec_RPrime_eq_higherQ]
  simp only [mulVec_add, mulVec_sub, mulVec_smul, mulVec_sum,
    B_mulVec_R1_eq_Q1 ψ N l (by omega), B_mulVec_R2_eq_hatQ2 ψ N l hl, hw₁, hw₂, hhigher] at h
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] at hi
  simp only [hookVectorNumerator, appendixMulVec_complex]
  rw [Q0_eq l (N : ℂ) s, Q2_eq l (N : ℂ) s]
  simp only [add_mulVec, sub_mulVec, smul_mulVec, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    Finset.sum_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  linear_combination hi

theorem map_hankelHookDet {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N l : ℕ) (i : Fin l) :
    f (hankelHookDet ψ N l i) = hankelHookDet (fun u => f (ψ u)) N l i := by
  exact map_shiftedHankelDet f ψ N _

theorem map_paddedHookTrace {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N l n h : ℕ) (i : Fin l) :
    f (paddedHookTrace ψ N l n h i) = paddedHookTrace (fun u => f (ψ u)) N l n h i := by
  unfold paddedHookTrace
  split_ifs
  · exact map_shiftedHankelTrace f ψ N _ h
  · exact map_zero f

theorem map_RStar {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N l r : ℕ) (i : Fin l) :
    f (RStar ψ N l r i) = RStar (fun u => f (ψ u)) N l r i := by
  simp only [RStar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow,
    map_neg, map_one, map_paddedHookTrace]

theorem map_appendixMulVec {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →+* S) (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c) {l m : ℕ}
    (M : Matrix (Fin l) (Fin m) ℂ) (v : Fin m → R) (i : Fin l) :
    f (appendixMulVec M v i) = appendixMulVec M (fun j => f (v j)) i := by
  simp only [appendixMulVec, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hf]

theorem map_hookVectorNumerator {J R S : Type*} [Fintype J] [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →+* S)
    (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c)
    (ψ : ℕ → R) (N l : ℕ) (s t : ℂ) (δ : J → ℕ) (c : J → R) (i : Fin l) :
    f (hookVectorNumerator ψ N l s t δ c i) =
      hookVectorNumerator (fun u => f (ψ u)) N l s t δ (fun j => f (c j)) i := by
  simp only [hookVectorNumerator, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    map_add, map_sum, map_mul, map_natCast, map_pow, map_neg, map_one, hf, map_appendixMulVec f hf,
    map_hankelHookDet, map_RStar]

end ExchangeableArrays.HankelAppendix
