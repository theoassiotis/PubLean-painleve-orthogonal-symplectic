import SymplecticOrthogonal.JacobiHankelScaledHookRecurrence

/-! The lower and higher parts of the scaled hook numerator in (66). -/

open Finset Matrix ExchangeableArrays MvPowerSeries
open ExchangeableArrays.HankelAppendix
open SymplecticOrthogonal.JacobiHankelAppendix

namespace SymplecticOrthogonal

noncomputable section

private def normalizedHookCoefficient {k : ℕ} (N : ℕ) (n : Fin k → ℕ) :
    MvPowerSeries (Fin k) ℝ →ₗ[ℝ] ℝ :=
  ((((N:ℝ)^2)^(∑ q, n q))⁻¹ * ((N:ℝ)^2)⁻¹) • jacobiHankelFactorialCoeffLinearMap n

private theorem normalizedHookCoefficient_apply {k : ℕ} (N : ℕ) (n : Fin k → ℕ)
    (p : MvPowerSeries (Fin k) ℝ) :
    normalizedHookCoefficient N n p = jacobiHankelFactorialCoeff n p /
      ((N:ℝ)^2)^(∑ q, n q) / (N:ℝ)^2 := by
  simp only [normalizedHookCoefficient, LinearMap.smul_apply, smul_eq_mul,
    jacobiHankelFactorialCoeffLinearMap_apply, div_eq_mul_inv]
  ring

private theorem normalizedHookCoefficient_C_mul {k : ℕ} (N : ℕ) (n : Fin k → ℕ)
    (s : ℝ) (p : MvPowerSeries (Fin k) ℝ) :
    normalizedHookCoefficient N n (C s * p) = s * normalizedHookCoefficient N n p := by
  simp only [normalizedHookCoefficient_apply, jacobiHankelFactorialCoeff_C_mul]
  ring

private theorem map_C_rat_mulVec {k m n : ℕ} (f : MvPowerSeries (Fin k) ℝ →ₗ[ℝ] ℝ)
    (hf : ∀ (c : ℝ) (p : MvPowerSeries (Fin k) ℝ), f (C c * p) = c * f p)
    (M : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → MvPowerSeries (Fin k) ℝ) (i : Fin m) :
    f (((M.map (algebraMap ℚ (MvPowerSeries (Fin k) ℝ))).mulVec v) i) =
      ((M.map (algebraMap ℚ ℝ)).mulVec (fun j => f (v j))) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, MvPowerSeries.algebraMap_apply, hf]

/-- The translated padded trace at the same rank normalization as the
nonempty padded hook determinants. -/
def jacobiScaledPaddedHookTrace {k : ℕ} (N l d h : ℕ) (a b : ℝ)
    (n : Fin k → ℕ) (t : ℝ) (i : Fin l) : ℝ :=
  jacobiHankelFactorialCoeff n (paddedHookTrace (jacobiHankelEntrySeries k N a b (t/(N:ℝ)^2))
    N l d h i) / ((N:ℝ)^2)^(∑ q, n q) / (N:ℝ)^2

theorem jacobiScaledPaddedHookTrace_one {k N : ℕ} (hN : 0 < N) (l d : ℕ) (a : ℝ)
    {b t : ℝ} (n : Fin k → ℕ) (i : Fin l) (hb : -1 < b) (ht : 0 < t) :
    jacobiScaledPaddedHookTrace N l d 1 a b n t i =
      -(N:ℝ)^2 * deriv (fun u => jacobiScaledPaddedHookJet N l d a b n u i) t := by
  let c := (N:ℝ)^2
  have hc : 0 < c := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  have hs : 0 < t/c := div_pos ht hc
  have hlin : HasDerivAt (fun u : ℝ => u/c) (1/c) t := (hasDerivAt_id t).div_const c
  have h0 := hasDerivAt_jacobiHankelFactorialCoeff_paddedHookDet k N l d a n i hb hs
  have h1 := (((h0.comp t hlin).div_const (c^(∑ q, n q))).div_const c).deriv
  change deriv (fun u => jacobiScaledPaddedHookJet N l d a b n u i) t = _ at h1
  rw [jacobiScaledPaddedHookTrace, h1]
  change _/c^(∑ q,n q)/c = -c * ((-_)*(1/c)/c^(∑ q,n q)/c)
  field_simp
  ring

private theorem sum_add_mark {k : ℕ} (n : Fin k → ℕ) (q : Fin k) :
    (∑ i : Fin k, (n i + if i=q then 1 else 0)) = (∑ i, n i) + 1 := by
  rw [sum_add_distrib]
  simp

/-- A higher shift increases the selected higher-time multiplicity, with
one factor of `N²` from undoing that time rescaling. -/
theorem jacobiScaledPaddedHookTrace_higher {k N : ℕ} (hN : 0 < N) (l d : ℕ) (a b t : ℝ)
    (n : Fin k → ℕ) (q : Fin k) (i : Fin l) :
    jacobiScaledPaddedHookTrace N l d (q.val+2) a b n t i =
      (N:ℝ)^2 * jacobiScaledPaddedHookJet N l d a b (fun j => n j + if j=q then 1 else 0) t i := by
  have hc : (N:ℝ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
  unfold jacobiScaledPaddedHookTrace jacobiScaledPaddedHookJet
  rw [← pderiv_jacobiHankelPaddedHookDet, jacobiHankelFactorialCoeff_pderiv,
    sum_add_mark n q, pow_succ ((N:ℝ)^2)]
  field_simp

/-- The normalized higher block, combined into the exact matrix part and
its padded trace terms. -/
def jacobiScaledHigherHookJet {k : ℕ} (N l d : ℕ) (a b : ℝ) (n : Fin k → ℕ)
    (t : ℝ) (i : Fin l) : ℝ :=
  normalizedHookCoefficient N n (jacobiHankelHigherHookVector
    (jacobiHankelEntrySeries k N a b (t/(N:ℝ)^2)) N l d i)

theorem jacobiScaledHigherHookJet_eq {k : ℕ} (N l d : ℕ) (hd : 0 < d)
    (a b : ℝ) (n : Fin k → ℕ) (t : ℝ) (i : Fin l) :
    jacobiScaledHigherHookJet N l d a b n t i =
      (-1 : ℝ)^d * ((higherQAlgebra ℝ l d).mulVec (fun j =>
        jacobiScaledHookJet N a b n (l+d) j t)) i +
      (-1 : ℝ)^d * ((BAlgebra ℝ l).mulVec (jacobiScaledPaddedHookTrace N l d 1 a b n t)) i +
      ((BAlgebra ℝ l).mulVec (jacobiScaledPaddedHookTrace N l 0 (d+1) a b n t)) i +
      ∑ h ∈ Icc 2 d, (-1 : ℝ)^(h+d+1) * ((BAlgebra ℝ l).mulVec
        (jacobiScaledPaddedHookTrace N l (d+1-h) h a b n t)) i := by
  let E := jacobiHankelEntrySeries k N a b (t/(N:ℝ)^2)
  have hR : (fun j => normalizedHookCoefficient N n (RStar E N l d j)) =
      (-1 : ℝ)^d • jacobiScaledPaddedHookTrace N l d 1 a b n t +
      jacobiScaledPaddedHookTrace N l 0 (d+1) a b n t +
      ∑ h ∈ Icc 2 d, (-1 : ℝ)^(h+d+1) • jacobiScaledPaddedHookTrace N l (d+1-h) h a b n t := by
    rw [RStar_eq_three_terms E N l d hd]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_add, map_sum,
      ← map_one (C (σ:=Fin k) (R:=ℝ)), ← map_neg (C (σ:=Fin k) (R:=ℝ)),
      ← map_pow (C (σ:=Fin k) (R:=ℝ)), normalizedHookCoefficient_C_mul]
    simp only [normalizedHookCoefficient_apply, jacobiScaledPaddedHookTrace, E]
  change normalizedHookCoefficient N n (jacobiHankelHigherHookVector E N l d i) = _
  unfold jacobiHankelHigherHookVector
  rw [Pi.add_apply, map_add, higherQAlgebra, BAlgebra]
  simp only [Pi.smul_apply, smul_eq_mul, ← map_one (C (σ:=Fin k) (R:=ℝ)),
    ← map_neg (C (σ:=Fin k) (R:=ℝ)), ← map_pow (C (σ:=Fin k) (R:=ℝ)),
    normalizedHookCoefficient_C_mul]
  simp only [map_C_rat_mulVec _ (normalizedHookCoefficient_C_mul N n)]
  rw [hR]
  simp only [normalizedHookCoefficient_apply, jacobiScaledHookJet, E, higherQAlgebra, BAlgebra,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Finset.sum_apply, add_assoc]

private theorem normalizedHookCoefficient_map_mulVec {k l m : ℕ} (N : ℕ) (n : Fin k → ℕ)
    (M : Matrix (Fin l) (Fin m) ℝ) (v : Fin m → MvPowerSeries (Fin k) ℝ) (i : Fin l) :
    normalizedHookCoefficient N n ((M.map (C (σ:=Fin k))).mulVec v i) =
      M.mulVec (fun j => normalizedHookCoefficient N n (v j)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, normalizedHookCoefficient_C_mul]

private theorem jacobiHankelP2_map_C {k : ℕ} (l N : ℕ) (a b : ℝ) :
    (jacobiHankelP2 ℝ l N a b).map (C (σ:=Fin k)) =
      jacobiHankelP2 (MvPowerSeries (Fin k) ℝ) l N (C a) (C b) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, jacobiHankelP2, hatQ2Algebra, tildeQ2Algebra,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_add, map_mul, map_one,
    MvPowerSeries.algebraMap_apply]

private theorem jacobiHankelP0_with_time_map_C {k : ℕ} (l : ℕ) (a u : ℝ) :
    (u • Q1Algebra ℝ l + jacobiHankelP0 ℝ l a).map (C (σ:=Fin k)) =
      (C u : MvPowerSeries (Fin k) ℝ) • Q1Algebra (MvPowerSeries (Fin k) ℝ) l +
        jacobiHankelP0 (MvPowerSeries (Fin k) ℝ) l (C a) := by
  ext i j
  simp only [Matrix.map_apply, jacobiHankelP0, Q1Algebra, tildeQ1Algebra, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub, map_add, map_mul, map_one,
    MvPowerSeries.algebraMap_apply]

private theorem normalizedHookCoefficient_X_mul {k : ℕ} {N : ℕ} (hN : 0 < N)
    (n : Fin k → ℕ) (q : Fin k) (p : MvPowerSeries (Fin k) ℝ) :
    (N:ℝ)^2 * normalizedHookCoefficient N n (X q * p) =
      (n q : ℝ) * normalizedHookCoefficient N (Function.update n q (n q-1)) p := by
  simp only [normalizedHookCoefficient_apply, jacobiHankelFactorialCoeff_X_mul]
  by_cases hq : n q = 0
  · simp [hq]
  · have hc : (N:ℝ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
    have hs : (∑ i, Function.update n q (n q-1) i) + 1 = ∑ i, n i := by
      classical
      rw [← sum_erase_add _ _ (mem_univ q), ← sum_erase_add _ n (mem_univ q), Function.update_self]
      have hP : (∑ i ∈ univ.erase q, Function.update n q (n q-1) i) =
          ∑ i ∈ univ.erase q, n i := by
        apply sum_congr rfl
        intro i hi
        rw [Function.update_of_ne (ne_of_mem_erase hi)]
      rw [hP]
      omega
    nth_rw 1 [← hs]
    rw [pow_succ]
    field_simp
    ring

set_option maxHeartbeats 1000000 in
/-- The numerator of (66), in signed hook matrix blocks. The rank scale
has cancelled in the terms that consume one marked higher time. -/
theorem jacobiScaledHookNumerator_eq {k N : ℕ} (hN : 0 < N) (l : ℕ) (a b : ℝ)
    (n : Fin (k+1) → ℕ) (t : ℝ) (i : Fin l) :
    jacobiScaledHookNumerator N l a b n t i =
      (N:ℝ)^2 * (jacobiHankelP2 ℝ l N a b).mulVec (fun j =>
        jacobiScaledHookJet N a b n (l-2) j t) i +
      (t • Q1Algebra ℝ l + (N:ℝ)^2 • jacobiHankelP0 ℝ l a).mulVec (fun j =>
        jacobiScaledHookJet N a b n (l-1) j t) i +
      2 * (n 0 : ℝ) * jacobiScaledHigherHookJet N l 1 a b
        (Function.update n 0 (n 0-1)) t i +
      ∑ q : Fin k, ((q.val+3 : ℕ) : ℝ) * (n q.succ : ℝ) *
        (jacobiScaledHigherHookJet N l (q.val+2) a b (Function.update n q.succ (n q.succ-1)) t i -
          jacobiScaledHigherHookJet N l (q.val+1) a b (Function.update n q.succ (n q.succ-1)) t i) := by
  let c := (N:ℝ)^2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
  have he (p) : jacobiHankelFactorialCoeff n p / c^(∑ q, n q) =
      c * normalizedHookCoefficient N n p := by
    rw [normalizedHookCoefficient_apply]
    change _ = c * (_ / c)
    field_simp
    rfl
  have hscale (q : Fin (k+1)) (x : ℝ) (p : MvPowerSeries (Fin (k+1)) ℝ) :
      c * normalizedHookCoefficient N n ((C x * X q) * p) = x * (n q : ℝ) *
        normalizedHookCoefficient N (Function.update n q (n q-1)) p := by
    rw [mul_assoc, normalizedHookCoefficient_C_mul, mul_left_comm,
      normalizedHookCoefficient_X_mul hN]
    ring
  unfold jacobiScaledHookNumerator jacobiHankelHookNumerator
  rw [he, ← jacobiHankelP2_map_C, ← jacobiHankelP0_with_time_map_C]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply, map_add,
    map_sum, normalizedHookCoefficient_map_mulVec, mul_add, mul_sum, hscale, map_sub]
  have hm (m : ℕ) : (fun j => normalizedHookCoefficient N n (hankelHookDet
      (jacobiHankelEntrySeries (k+1) N a b (t/c)) N m j)) =
      (fun j => jacobiScaledHookJet N a b n m j t) := by
    funext j
    exact normalizedHookCoefficient_apply N n _
  rw [hm, hm]
  have htM (v : Fin (l-1) → ℝ) :
      c * (((t/c) • Q1Algebra ℝ l + jacobiHankelP0 ℝ l a).mulVec v) i =
        ((t • Q1Algebra ℝ l + c • jacobiHankelP0 ℝ l a).mulVec v) i := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [← mul_assoc, mul_div_cancel₀ _ hc]
  rw [htM]
  rfl

end
end SymplecticOrthogonal
