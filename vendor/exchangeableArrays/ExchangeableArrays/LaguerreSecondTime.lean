module

public import ExchangeableArrays.HankelHookTraces
public import ExchangeableArrays.IntegerLaguerreEntries

/-! The first (t_2)-derivative as a first-order differential expression in
the undeformed Laguerre determinant. The weighted traces of the
empty partition cancel the apparent quadratic rank contributions. -/

@[expose] public section
noncomputable section

namespace ExchangeableArrays

/-- The undeformed Laguerre determinant in the scaled first time. -/
def integerLaguerreHankel (N d : ℕ) (t : ℝ) : ℂ :=
  shiftedHankelDet (fun m => integerLaguerreEntry N d m (t : ℂ)) N emptyHankelPartition

/-- The (n_2=1) instance of the first recursion, before replacing the
Hankel entries by the Fourier integrals. -/
theorem integerLaguerreHankel_secondTime (N S : ℕ) (hN : 0 < N) (t : ℝ) (ht : t ≠ 0) :
    ((N : ℂ)⁻¹ * shiftedHankelTrace
      (fun m => integerLaguerreEntry N (N+S-1) m (t : ℂ)) N emptyHankelPartition 2) =
      ((t : ℂ) * integerLaguerreHankel N (N+S-1) t +
        ((N : ℂ)*(S : ℂ)-(t : ℂ)) * deriv (integerLaguerreHankel N (N+S-1)) t) /
        (2*(t : ℂ)) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hd : ((N+S-1 : ℕ) : ℂ) = (N : ℂ)+(S : ℂ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N+S)]
    push_cast
    ring
  have hNm : ((N-1 : ℕ) : ℂ) = (N : ℂ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hrec := integerLaguerreHankelTrace_contiguous
    N (N+S-1) hN emptyHankelPartition 0 (t : ℂ) htc
  dsimp only at hrec
  simp only [Nat.zero_add] at hrec
  rw [shiftedHankelTrace_zero, weightedShiftedHankelTrace_empty_zero,
    weightedShiftedHankelTrace_empty_one,
    integerLaguerreHankelTrace_one_eq_deriv, hd] at hrec
  rw [hrec]
  unfold integerLaguerreHankel
  push_cast
  rw [hNm]
  field_simp
  ring

end ExchangeableArrays
