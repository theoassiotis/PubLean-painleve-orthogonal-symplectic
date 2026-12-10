import ExchangeableArrays.HankelHookJetNumerator
import ExchangeableArrays.HankelHookInductionBase

/-! The coefficient recursion (54) after dividing each positive-size hook by rank. -/

noncomputable section

open Finset MvPowerSeries Matrix
open scoped BigOperators

namespace ExchangeableArrays.HankelAppendix

/-- A vector of normalized hook jets with one final zero. -/
def sourcePaddedHookJet (k N S l r : ℕ) (α : Fin k →₀ ℕ) (t : ℝ) (i : Fin l) : ℂ :=
  if hi : i.val+1 < l then normalizedSourceHookJet k N S α (l-1+r) ⟨i.val+r, by omega⟩ t else 0

/-- The normalized first-time trace of the padded vector. -/
def sourcePaddedFirstTraceJet (k N S l r : ℕ) (α : Fin k →₀ ℕ) (t : ℝ) (i : Fin l) : ℂ :=
  -(N : ℂ)/2 * deriv (fun u => sourcePaddedHookJet k N S l r α u i) t +
    (N : ℂ)/2 * sourcePaddedHookJet k N S l r α t i

/-- The normalized higher-time trace, with the derivative order in the paper's indexing. -/
def sourcePaddedHigherTraceJet (k N S l r h : ℕ) (α : Fin k →₀ ℕ) (t : ℝ) (i : Fin l) : ℂ :=
  if hh : 2 ≤ h ∧ h ≤ k+1 then
    (N : ℂ)*sourcePaddedHookJet k N S l r (α+Finsupp.single ⟨h-2, by omega⟩ 1) t i
  else 0

/-- The normalized starred sum in the numerator of (54). -/
def sourceRStarJet (k N S l r : ℕ) (α : Fin k →₀ ℕ) (t : ℝ) (i : Fin l) : ℂ :=
  (-1 : ℂ)^r*sourcePaddedFirstTraceJet k N S l r α t i +
    sourcePaddedHigherTraceJet k N S l 0 (r+1) α t i +
    ∑ h ∈ Icc 2 r, (-1 : ℂ)^(h+r+1)*sourcePaddedHigherTraceJet k N S l (r+1-h) h α t i

private theorem sourcePaddedHookJet_eq_inv_mul_coeff (k N S l r : ℕ) (α : Fin k →₀ ℕ)
    (t : ℝ) (i : Fin l) :
    sourcePaddedHookJet k N S l r α t i = (N : ℂ)⁻¹ *
      factorialNormalizedCoeff α (paddedHookDet (sourceLaguerreJetEntries k N S t) N l r i) := by
  unfold sourcePaddedHookJet paddedHookDet
  split_ifs <;> simp [normalizedSourceHookJet, sourceHookJet, div_eq_mul_inv, mul_comm]

theorem inv_rank_mul_paddedTrace_one (k N S l r : ℕ) (hN : 0 < N) (α : Fin k →₀ ℕ)
    (t : ℝ) (i : Fin l) :
    (N : ℂ)⁻¹ * factorialNormalizedCoeff α
      (paddedHookTrace (sourceLaguerreJetEntries k N S t) N l r 1 i) =
    sourcePaddedFirstTraceJet k N S l r α t i := by
  unfold sourceLaguerreJetEntries
  rw [factorialNormalizedCoeff_paddedHookTrace_one _ _ _ _ _ hN]
  simp only [sourcePaddedFirstTraceJet, sourcePaddedHookJet_eq_inv_mul_coeff, deriv_const_mul_field]
  unfold sourceLaguerreJetEntries
  ring

theorem inv_rank_mul_RStar (k N S l r : ℕ) (hN : 0 < N) (hr : 0 < r) (hrk : r ≤ k)
    (α : Fin k →₀ ℕ) (t : ℝ) (i : Fin l) :
    (N : ℂ)⁻¹ * factorialNormalizedCoeff α
      (RStar (sourceLaguerreJetEntries k N S t) N l r i) = sourceRStarJet k N S l r α t i := by
  unfold sourceLaguerreJetEntries
  rw [factorialNormalizedCoeff_RStar _ _ _ _ _ hN hr hrk]
  simp only [sourceRStarJet, sourcePaddedFirstTraceJet, sourcePaddedHookJet_eq_inv_mul_coeff,
    sourcePaddedHigherTraceJet, dite_eq_left (show 2 ≤ r+1 ∧ r+1 ≤ k+1 by omega),
    deriv_const_mul_field, mul_add]
  unfold sourceLaguerreJetEntries
  have he : (r+1-2 : ℕ) = r-1 := by omega
  have hfin : (⟨r+1-2, by omega⟩ : Fin k) = ⟨r-1, by omega⟩ := Fin.ext he
  simp only [hfin]
  rw [mul_comm (N : ℂ)⁻¹ ((N : ℂ)*∑ h ∈ Icc 2 r, _)]
  have hS : ((N : ℂ)*∑ h ∈ Icc 2 r, if hh : 2 ≤ h ∧ h ≤ r then
        (-1 : ℂ)^(h+r+1)*factorialNormalizedCoeff (α+Finsupp.single ⟨h-2, by omega⟩ 1)
          (paddedHookDet (fun m => integerLaguerreJet k N (N+S-1) m (t : ℂ)) N l (r+1-h) i) else 0) *
      (N : ℂ)⁻¹ =
      ∑ h ∈ Icc 2 r, (-1 : ℂ)^(h+r+1) * (if hh : 2 ≤ h ∧ h ≤ k+1 then
          (N : ℂ)*((N : ℂ)⁻¹*factorialNormalizedCoeff (α+Finsupp.single ⟨h-2, by omega⟩ 1)
            (paddedHookDet (fun m => integerLaguerreJet k N (N+S-1) m (t : ℂ)) N l (r+1-h) i)) else 0) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro h hh
    have hh' := mem_Icc.mp hh
    rw [dite_eq_left hh', dite_eq_left (by omega : 2 ≤ h ∧ h ≤ k+1)]
    ring
  rw [hS]
  ring

private theorem inv_rank_mulVec {l m : ℕ} (N : ℕ) (M : Matrix (Fin l) (Fin m) ℂ)
    (v : Fin m → ℂ) (i : Fin l) :
    (N : ℂ)⁻¹ * M.mulVec v i = M.mulVec (fun j => (N : ℂ)⁻¹*v j) i := by
  exact (congrFun (Matrix.mulVec_smul M (N : ℂ)⁻¹ v) i).symm

theorem inv_rank_mul_numeratorStep (k N S l r : ℕ) (hN : 0 < N) (hr : 0 < r) (hrk : r ≤ k)
    (α : Fin k →₀ ℕ) (t : ℝ) (i : Fin l) :
    (N : ℂ)⁻¹ * factorialNormalizedCoeff α
      (hookVectorNumeratorStep (sourceLaguerreJetEntries k N S t) N l r i) =
    (-1 : ℂ)^r*(higherQ l r).mulVec (fun j => normalizedSourceHookJet k N S α (l+r) j t) i +
      (B l).mulVec (sourceRStarJet k N S l r α t) i := by
  rw [factorialNormalizedCoeff_hookVectorNumeratorStep, mul_add, mul_left_comm (N : ℂ)⁻¹,
    inv_rank_mulVec, inv_rank_mulVec]
  simp only [hookVectorCoefficient, inv_rank_mul_RStar _ _ _ _ _ hN hr hrk,
    normalizedSourceHookJet, sourceHookJet, div_eq_mul_inv, mul_comm (N : ℂ)⁻¹]

/-- One adjacent or final step, at an already lowered multidegree. -/
def sourceHookNumeratorStep (k N S l r : ℕ) (α : Fin k →₀ ℕ) (t : ℝ) (i : Fin l) : ℂ :=
  (-1 : ℂ)^r*(higherQ l r).mulVec (fun j => normalizedSourceHookJet k N S α (l+r) j t) i +
    (B l).mulVec (sourceRStarJet k N S l r α t) i

private theorem inv_rank_mul_hookCoefficients {k l r : ℕ} (N S : ℕ) (α : Fin k →₀ ℕ) (t : ℝ)
    (M : Matrix (Fin l) (Fin r) ℂ) (i : Fin l) :
    (N : ℂ)⁻¹*M.mulVec (hookVectorCoefficient α (hankelHookDet (sourceLaguerreJetEntries k N S t) N r)) i =
    M.mulVec (fun j => normalizedSourceHookJet k N S α r j t) i := by
  rw [inv_rank_mulVec]
  simp only [normalizedSourceHookJet, sourceHookJet, hookVectorCoefficient, div_eq_mul_inv,
    mul_comm (N : ℂ)⁻¹]

/-- The expanded numerator in (54), with the lower matrices and each adjacent
or final time contribution displayed at its own multidegree. -/
def sourceHookNumerator (d N S l : ℕ) (α : Fin (d+1) →₀ ℕ) (t : ℝ) (i : Fin l) : ℂ :=
  let F r := fun j => normalizedSourceHookJet (d+1) N S α r j t
  let L r (j : Fin (d+1)) := ((j.val+2 : ℕ) : ℂ)*(α j : ℂ) *
    sourceHookNumeratorStep (d+1) N S l r (α-Finsupp.single j 1) t i
  (2*(t : ℂ))*(Q1 l).mulVec (F (l-1)) i +
    (N : ℂ)*(Q0 l S).mulVec (F (l-1)) i + (N : ℂ)*(Q2 l N S).mulVec (F (l-2)) i +
    ((∑ j : Fin d, (L (j.val+1) j.castSucc - L (j.val+1) j.succ)) + L (d+1) (Fin.last d))

theorem inv_rank_mul_hookVectorNumerator (d N S l : ℕ) (hN : 0 < N)
    (α : Fin (d+1) →₀ ℕ) (t : ℝ) (i : Fin l) :
    (N : ℂ)⁻¹*factorialNormalizedCoeff α (hookVectorNumerator (sourceLaguerreJetEntries (d+1) N S t)
      N l (S : ℂ) (t : ℂ) (formalHankelStepShift d) (formalHankelStepCoefficient d) i) =
    sourceHookNumerator d N S l α t i := by
  have h := factorialNormalizedCoeff_hookVectorNumerator d N (N+S-1) l (t : ℂ) (S : ℂ) α i
  dsimp only at h
  change factorialNormalizedCoeff α (hookVectorNumerator (sourceLaguerreJetEntries (d+1) N S t)
    N l (S : ℂ) (t : ℂ) (formalHankelStepShift d) (formalHankelStepCoefficient d) i) = _ at h
  rw [h]
  unfold sourceHookNumerator
  simp only [mul_add, Finset.mul_sum, mul_sub]
  have hQ (r : ℕ) (M : Matrix (Fin l) (Fin r) ℂ) (a : ℂ) :
      (N : ℂ)⁻¹*(a*M.mulVec (hookVectorCoefficient α
        (hankelHookDet (fun m => integerLaguerreJet (d+1) N (N+S-1) m (t : ℂ)) N r)) i) =
      a*M.mulVec (fun j => normalizedSourceHookJet (d+1) N S α r j t) i := by
    rw [mul_left_comm (N : ℂ)⁻¹ a]
    exact congrArg (a*·) (inv_rank_mul_hookCoefficients N S α t M i)
  simp only [hQ]
  have hStep (r : ℕ) (j : Fin (d+1)) (hr : 0 < r) (hrk : r ≤ d+1) :
      (N : ℂ)⁻¹*(((j.val+2 : ℕ) : ℂ)*(α j : ℂ) *
        factorialNormalizedCoeff (α-Finsupp.single j 1)
          (hookVectorNumeratorStep (fun m => integerLaguerreJet (d+1) N (N+S-1) m (t : ℂ)) N l r i)) =
      ((j.val+2 : ℕ) : ℂ)*(α j : ℂ) *
        sourceHookNumeratorStep (d+1) N S l r (α-Finsupp.single j 1) t i := by
    rw [mul_left_comm (N : ℂ)⁻¹ (((j.val+2 : ℕ) : ℂ)*(α j : ℂ))]
    exact congrArg ((((j.val+2 : ℕ) : ℂ)*(α j : ℂ))*·)
      (inv_rank_mul_numeratorStep (d+1) N S l r hN hr hrk (α-Finsupp.single j 1) t i)
  simp only [hStep (d+1) (Fin.last d) (Nat.succ_pos _) le_rfl]
  congr 1
  congr 1
  apply sum_congr rfl
  intro j _
  rw [hStep (j.val+1) j.castSucc (Nat.succ_pos _) (by omega),
    hStep (j.val+1) j.succ (Nat.succ_pos _) (by omega)]

/-- The complete coefficient recursion (54) on the actual integer Laguerre
hooks, in the rank normalization used for the coefficient induction. -/
theorem normalizedSourceHookJet_eq_recurrence (d N S l : ℕ) (hN : 0 < N) (hl : 3 ≤ l)
    (α : Fin (d+1) →₀ ℕ) (t : ℝ) (ht : 0 < t) (i : Fin l) :
    normalizedSourceHookJet (d+1) N S α l i t =
      -(B l).mulVec (sourcePaddedFirstTraceJet (d+1) N S l 0 α t) i +
        ∑ a ∈ range (α 0+1),
          ((-1 : ℂ)^(α 0-a) * ((α 0).choose (α 0-a) : ℂ) * ((α 0-a).factorial : ℂ) /
            (2*(t : ℂ)^(α 0-a+1))) *
            sourceHookNumerator d N S l (α.erase 0+Finsupp.single 0 a) t i := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := integerLaguerreFormalHookCoefficients_eq d N (N+S-1) l hN hl (t : ℂ) ht' α i
  dsimp only at h
  rw [sourceLaguerreShape_parameter N S hN] at h
  have h' := congrArg (fun z : ℂ => (N : ℂ)⁻¹*z) h
  simp only [mul_add, mul_neg, Finset.mul_sum, factorialNormalizedCoeff_appendixMulVec,
    inv_rank_mulVec, hookVectorCoefficient] at h'
  have hA : (fun j => (N : ℂ)⁻¹ * factorialNormalizedCoeff α
      (paddedHookTrace (fun m => integerLaguerreJet (d+1) N (N+S-1) m (t : ℂ)) N l 0 1 j)) =
      sourcePaddedFirstTraceJet (d+1) N S l 0 α t := by
    funext j
    exact inv_rank_mul_paddedTrace_one (d+1) N S l 0 hN α t j
  rw [hA] at h'
  change normalizedSourceHookJet (d+1) N S α l i t = _
  have hLeft : (N : ℂ)⁻¹*factorialNormalizedCoeff α
      (hankelHookDet (fun m => integerLaguerreJet (d+1) N (N+S-1) m (t : ℂ)) N l i) =
        normalizedSourceHookJet (d+1) N S α l i t := by
    unfold normalizedSourceHookJet sourceHookJet sourceLaguerreJetEntries
    rw [div_eq_mul_inv, mul_comm]
  rw [hLeft] at h'
  rw [h']
  congr 1
  apply sum_congr rfl
  intro a _
  rw [mul_left_comm (N : ℂ)⁻¹]
  exact congrArg (_*·) (inv_rank_mul_hookVectorNumerator d N S l hN (α.erase 0+Finsupp.single 0 a) t i)

end ExchangeableArrays.HankelAppendix
