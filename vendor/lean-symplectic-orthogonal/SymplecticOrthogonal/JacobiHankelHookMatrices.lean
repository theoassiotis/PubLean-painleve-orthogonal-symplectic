module

public import SymplecticOrthogonal.JacobiHankelAppendixB

/-! The Jacobi combinations of the lower-shift Appendix matrices. Their
rank dependence is the one used in (77). -/

open Matrix
open SymplecticOrthogonal.JacobiHankelAppendix

@[expose] public noncomputable section

namespace SymplecticOrthogonal

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The rank-independent combination `P₀⁽ˡ⁾` of Proposition 4.9. -/
def jacobiHankelP0 (l : ℕ) (a : R) : Matrix (Fin l) (Fin (l-1)) R :=
  (1-a) • Q1Algebra R l + tildeQ1Algebra R l 0

/-- The rank-quadratic combination `P₂⁽ˡ⁾` of Proposition 4.9. -/
def jacobiHankelP2 (l : ℕ) (N : ℚ) (a b : R) : Matrix (Fin l) (Fin (l-2)) R :=
  (a + algebraMap ℚ R (2*N) + b - 1) • hatQ2Algebra R l N - tildeQ2Algebra R l N

/-- The rank-quadratic coefficient of `P₂⁽ˡ⁾`, equivalently the
rank-linear coefficient of the unweighted second lower-shift matrix. -/
def jacobiHankelP2Leading (l : ℕ) : Matrix (Fin l) (Fin (l-2)) R :=
  hatQ2Algebra R l 1 - hatQ2Algebra R l 0

theorem jacobiHankelP0_eq_combination (l : ℕ) (N : ℚ) (a : R) :
    jacobiHankelP0 R l a = (1-a-algebraMap ℚ R (2*N)) • Q1Algebra R l + tildeQ1Algebra R l N := by
  rw [jacobiHankelP0, tildeQ1Algebra_eq R l N]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem jacobiHankelP0_add_time (l : ℕ) (N : ℚ) (a t : R) :
    t • Q1Algebra R l + jacobiHankelP0 R l a =
      (t-a-algebraMap ℚ R (2*N)+1) • Q1Algebra R l + tildeQ1Algebra R l N := by
  rw [jacobiHankelP0_eq_combination R l N a]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem hatQ2Rat_rank (l : ℕ) (N : ℚ) :
    hatQ2Rat l N = N • (hatQ2Rat l 1 - hatQ2Rat l 0) + hatQ2Rat l 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hatQ2Rat]
  split_ifs <;> ring

private theorem tildeQ2Rat_rank (l : ℕ) (N : ℚ) :
    tildeQ2Rat l N = N^2 • (hatQ2Rat l 1 - hatQ2Rat l 0) +
      N • ((2 : ℚ) • hatQ2Rat l 0 - (hatQ2Rat l 1 - hatQ2Rat l 0)) + tildeQ2Rat l 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    hatQ2Rat, tildeQ2Rat]
  split_ifs <;> ring

/-- The quadratic and linear rank coefficients of `P₂⁽ˡ⁾` share the same
matrix. In particular the leading coefficient is independent of `a,b`. -/
theorem jacobiHankelP2_rank_expansion (l : ℕ) (N : ℚ) (a b : R) :
    jacobiHankelP2 R l N a b =
      ((algebraMap ℚ R N)^2 + (a+b)*algebraMap ℚ R N) • jacobiHankelP2Leading R l +
      (a+b-1) • hatQ2Algebra R l 0 - tildeQ2Algebra R l 0 := by
  ext i j
  simp only [jacobiHankelP2, jacobiHankelP2Leading, hatQ2Algebra, tildeQ2Algebra,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  nth_rw 1 [hatQ2Rat_rank l N, tildeQ2Rat_rank l N]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

end SymplecticOrthogonal
