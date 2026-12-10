module

public import SymplecticOrthogonal.Painleve
import Mathlib.Data.Nat.Choose.Multinomial

/-! The column multiplicities in the mixed Jacobi determinant expansion. -/

open Finset

@[expose] public noncomputable section

namespace SymplecticOrthogonal

abbrev JacobiHankelLayout (N : ℕ) {k : ℕ} (n : Fin k → ℕ) :=
  (i : Fin k) → Fin N → Fin (n i + 1)

/-- A layout assigns the factors of each power sum to the determinant columns. -/
def jacobiHankelLayouts (N : ℕ) {k : ℕ} (n : Fin k → ℕ) :
    Finset (JacobiHankelLayout N n) := by
  classical
  exact univ.filter fun l => ∀ i, (∑ j, (l i j).val) = n i

/-- Product of the multinomial coefficients for the separate power sums. -/
def jacobiHankelLayoutCoefficient {N k : ℕ} {n : Fin k → ℕ}
    (l : JacobiHankelLayout N n) : ℝ :=
  ∏ i, ((n i).factorial : ℝ) / ∏ j, ((l i j).val.factorial : ℝ)

/-- The total shift in a column is the sum of the orders assigned there. -/
def jacobiHankelLayoutShift {N k : ℕ} {n : Fin k → ℕ}
    (l : JacobiHankelLayout N n) (j : Fin N) : ℕ :=
  ∑ i, (i.val + 2) * (l i j).val

theorem jacobiHankelLayoutShift_le {N k : ℕ} {n : Fin k → ℕ}
    (l : JacobiHankelLayout N n) (j : Fin N) :
    jacobiHankelLayoutShift l j ≤ insertionWeight n := by
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (l i j).isLt)

theorem jacobiMixedHankel_eq_layoutSum {k : ℕ} (N : ℕ) (a b t : ℝ) (n : Fin k → ℕ) :
    jacobiMixedHankel N a b t n = ∑ l ∈ jacobiHankelLayouts N n,
      jacobiHankelLayoutCoefficient l * jacobiShiftedHankel N a b t (jacobiHankelLayoutShift l) :=
  rfl

private theorem sum_pow_eq_sum_boundedLayouts {N : ℕ} (r : ℕ) (f : Fin N → ℝ) :
    (∑ j, f j) ^ r =
      ∑ l ∈ (univ : Finset (Fin N → Fin (r + 1))).filter
        (fun l => (∑ j, (l j).val) = r),
        ((r.factorial : ℝ) / ∏ j, ((l j).val.factorial : ℝ)) *
          ∏ j, f j ^ (l j).val := by
  classical
  rw [sum_pow_eq_sum_piAntidiag]
  have hsum (z : Fin N → ℕ) (hz : z ∈ piAntidiag univ r) : ∑ j, z j = r :=
    (mem_piAntidiag.mp hz).1
  let pack (z : Fin N → ℕ) (hz : z ∈ piAntidiag univ r) (j : Fin N) : Fin (r + 1) :=
    ⟨z j, Nat.lt_succ_of_le ((single_le_sum (fun (i : Fin N) _ => Nat.zero_le (z i))
      (mem_univ j)).trans_eq (hsum z hz))⟩
  let unpack (l : Fin N → Fin (r + 1)) (j : Fin N) := (l j).val
  refine sum_bij' pack (fun l _ => unpack l) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simpa [pack] using hsum z hz
  · intro l hl
    exact mem_piAntidiag.mpr ⟨(mem_filter.mp hl).2, fun _ _ => mem_univ _⟩
  · intro z hz
    rfl
  · intro l hl
    funext j
    exact Fin.ext rfl
  · intro z hz
    congr 1
    have hden : 0 < ∏ j, ((z j).factorial : ℝ) := prod_pos (fun _ _ => by positivity)
    apply (eq_div_iff hden.ne').mpr
    have hs := Nat.multinomial_spec (univ : Finset (Fin N)) z
    rw [hsum z hz] at hs
    exact_mod_cast (mul_comm (Nat.multinomial univ z) (∏ j, (z j).factorial)).trans hs

/-- Apply the multinomial theorem independently to each power sum, then
collect the exponents of a given coordinate. -/
theorem prod_finitePowerSum_pow_eq_layoutSum {N k : ℕ} (n : Fin k → ℕ) (x : Fin N → ℝ) :
    (∏ i, finitePowerSum (i.val + 2) x ^ n i) =
      ∑ l ∈ jacobiHankelLayouts N n,
        jacobiHankelLayoutCoefficient l * ∏ j, (x j)⁻¹ ^ jacobiHankelLayoutShift l j := by
  classical
  let t (i : Fin k) := (univ : Finset (Fin N → Fin (n i + 1))).filter
    (fun l => (∑ j, (l j).val) = n i)
  have ht : Fintype.piFinset t = jacobiHankelLayouts N n := by
    ext l
    simp [Fintype.mem_piFinset, t, jacobiHankelLayouts]
  simp only [finitePowerSum, sum_pow_eq_sum_boundedLayouts]
  rw [Finset.prod_univ_sum, ht]
  refine sum_congr rfl fun l _ => ?_
  unfold jacobiHankelLayoutCoefficient jacobiHankelLayoutShift
  rw [prod_mul_distrib, prod_comm]
  refine congrArg (_ * ·) (prod_congr rfl fun j _ => ?_)
  simp only [← pow_mul, prod_pow_eq_pow_sum]


/-- Power sums depend on the coordinates only through their unordered list. -/
theorem finitePowerSum_comp_perm {N : ℕ} (q : ℕ) (x : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) : finitePowerSum q (x ∘ σ) = finitePowerSum q x :=
  Equiv.sum_comp σ (fun j => (x j)⁻¹ ^ q)

/-- Summing the column-shifted determinants produces the symmetric product
of powers of the power sums times the original determinant. Each determinant
permutation sees the same multinomial expansion with permuted coordinates. -/
theorem jacobiHankel_sum_layoutDet_eq {N k : ℕ} (n : Fin k → ℕ) (x : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (∑ l ∈ jacobiHankelLayouts N n, jacobiHankelLayoutCoefficient l *
      Matrix.det (Matrix.of fun i j => A i j * (x i)⁻¹ ^ jacobiHankelLayoutShift l j)) =
      A.det * ∏ i, finitePowerSum (i.val + 2) x ^ n i := by
  classical
  have hdet (l : JacobiHankelLayout N n) :
      Matrix.det (Matrix.of fun i j => A i j * (x i)⁻¹ ^ jacobiHankelLayoutShift l j) =
        ∑ σ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i) *
            (∏ j, (x (σ j))⁻¹ ^ jacobiHankelLayoutShift l j) := by
    rw [Matrix.det_apply']
    refine sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply, prod_mul_distrib, mul_assoc]
  conv_rhs => rw [Matrix.det_apply', sum_mul]
  simp_rw [hdet, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  calc
    _ = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i) *
        (∑ l ∈ jacobiHankelLayouts N n, jacobiHankelLayoutCoefficient l *
          ∏ j, ((x ∘ σ) j)⁻¹ ^ jacobiHankelLayoutShift l j) := by
      rw [mul_sum]
      exact sum_congr rfl (fun l _ => by dsimp only [Function.comp_apply]; ring)
    _ = _ := by
      rw [← prod_finitePowerSum_pow_eq_layoutSum]
      simp only [finitePowerSum_comp_perm, mul_assoc]

theorem jacobiMixedHankel_empty (N : ℕ) (a b t : ℝ) (n : Fin 0 → ℕ) :
    jacobiMixedHankel N a b t n = jacobiShiftedHankel N a b t (fun _ => 0) := by
  classical
  rw [jacobiMixedHankel_eq_layoutSum]
  have hLayout : jacobiHankelLayouts N n = (univ : Finset (JacobiHankelLayout N n)) := by
    ext l
    simp [jacobiHankelLayouts]
  rw [hLayout]
  have hz (l : JacobiHankelLayout N n) : jacobiHankelLayoutShift l = fun _ => 0 := by
    funext j
    simp [jacobiHankelLayoutShift]
  simp [jacobiHankelLayoutCoefficient, hz]

end SymplecticOrthogonal
