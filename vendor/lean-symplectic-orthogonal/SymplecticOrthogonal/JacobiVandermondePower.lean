module

public import SymplecticOrthogonal.JacobiFirstMean
import Mathlib.Algebra.Ring.GeomSum

/-! The Vandermonde interaction for an inverse monomial in one coordinate.
A finite geometric sum cancels the pairwise gap without assuming the
coordinates are distinct. -/

open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The off-diagonal power-sum interaction of an inverse monomial of order `k`. -/
def jacobiInversePowerInteraction {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,
    (finitePowerSum (j + 1) x * finitePowerSum (k - j) x - finitePowerSum (k + 1) x)

private def inversePowerPair (k : ℕ) (u v : ℝ) : ℝ :=
  u * v * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)

private theorem inversePowerPair_comm (k : ℕ) (u v : ℝ) :
    inversePowerPair k u v = inversePowerPair k v u := by
  unfold inversePowerPair
  rw [geom_sum₂_comm, mul_comm u v]

private theorem inversePowerPair_eq_sum (k : ℕ) (u v : ℝ) :
    inversePowerPair k u v = ∑ j ∈ Finset.range k, u ^ (j + 1) * v ^ (k - j) := by
  unfold inversePowerPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hk : k - j = (k - 1 - j) + 1 := by
    have := Finset.mem_range.mp hj
    omega
  rw [hk, pow_succ, pow_succ]
  ring

private theorem inv_pow_sub_inv_pow (k : ℕ) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (s⁻¹) ^ k - (t⁻¹) ^ k = -(s - t) * inversePowerPair k s⁻¹ t⁻¹ := by
  have hInv : s⁻¹ - t⁻¹ = -(s - t) * (s⁻¹ * t⁻¹) := by
    field_simp [hs, ht]
    ring
  calc
    _ = (s⁻¹ - t⁻¹) * ∑ j ∈ Finset.range k, (s⁻¹) ^ j * (t⁻¹) ^ (k - 1 - j) :=
      ((Commute.all s⁻¹ t⁻¹).mul_geom_sum₂ k).symm
    _ = _ := by rw [hInv, inversePowerPair]; ring

private theorem twice_sum_indexPairs_of_symmetric {N : ℕ}
    (f : Fin N → Fin N → ℝ) (hsymm : ∀ i j, f i j = f j i) :
    (2 : ℝ) * (∑ p ∈ InverseWishart.indexPairs N, f p.1 p.2) =
      (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  classical
  let pval (p : Fin N × Fin N) := f p.1 p.2
  let lower (p : Fin N × Fin N) := if p.1 < p.2 then pval p else 0
  let upper (p : Fin N × Fin N) := if p.2 < p.1 then pval p else 0
  let diag (p : Fin N × Fin N) := if p.1 = p.2 then pval p else 0
  have hlower : (∑ p, lower p) = ∑ p ∈ InverseWishart.indexPairs N, f p.1 p.2 := by
    simp [InverseWishart.indexPairs, Finset.sum_filter, lower, pval]
  have hupper : (∑ p, upper p) = ∑ p, lower p := by
    calc
      _ = ∑ p, upper (Equiv.prodComm (Fin N) (Fin N) p) :=
        (Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) upper).symm
      _ = _ := Finset.sum_congr rfl fun p _ => by
        simp only [upper, lower, pval, Equiv.prodComm_apply, Prod.swap, hsymm p.2 p.1]
  have hdiag : (∑ p, diag p) = ∑ i, f i i := by
    rw [Fintype.sum_prod_type]
    simp [diag, pval]
  have hall : (∑ p, pval p) = ∑ i, ∑ j, f i j := Fintype.sum_prod_type pval
  have hsplit : (∑ p, pval p) = (∑ p, lower p) + (∑ p, upper p) + ∑ p, diag p := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rcases lt_trichotomy p.1 p.2 with hp | hp | hp
    · simp [lower, upper, diag, hp, hp.ne, not_lt_of_ge hp.le]
    · simp [lower, upper, diag, hp]
    · simp [lower, upper, diag, hp, hp.ne', not_lt_of_ge hp.le]
  rw [hupper, hlower, hdiag, hall] at hsplit
  linarith only [hsplit]

private theorem two_mul_sum_inversePowerPair {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    (2 : ℝ) * (∑ p ∈ InverseWishart.indexPairs N, inversePowerPair k (x p.1)⁻¹ (x p.2)⁻¹) =
      jacobiInversePowerInteraction k x := by
  rw [twice_sum_indexPairs_of_symmetric _ (fun i j => inversePowerPair_comm k (x i)⁻¹ (x j)⁻¹)]
  have hall :
      (∑ i, ∑ j, inversePowerPair k (x i)⁻¹ (x j)⁻¹) =
        ∑ l ∈ Finset.range k, finitePowerSum (l + 1) x * finitePowerSum (k - l) x := by
    simp_rw [inversePowerPair_eq_sum]
    have hinner (i : Fin N) :
        (∑ j : Fin N, ∑ l ∈ Finset.range k, (x i)⁻¹ ^ (l + 1) * (x j)⁻¹ ^ (k - l)) =
          ∑ l ∈ Finset.range k, ∑ j : Fin N, (x i)⁻¹ ^ (l + 1) * (x j)⁻¹ ^ (k - l) :=
      Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    unfold finitePowerSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hdiag : (∑ i, inversePowerPair k (x i)⁻¹ (x i)⁻¹) =
      ∑ _l ∈ Finset.range k, finitePowerSum (k + 1) x := by
    simp_rw [inversePowerPair_eq_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := Finset.mem_range.mp hl
    have he : l + 1 + (k - l) = k + 1 := by omega
    simp only [← pow_add, he, finitePowerSum]
  rw [hall, hdiag, jacobiInversePowerInteraction, Finset.sum_sub_distrib]

/-- Summing the Vandermonde derivatives with the inverse monomial weight
leaves a finite symmetric interaction with every diagonal term removed. -/
theorem sum_inv_pow_mul_jacobiVandermondePartial {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, x i ≠ 0) (k : ℕ) :
    (∑ i, (x i)⁻¹ ^ k * jacobiVandermondePartial i x) =
      -jacobiInversePowerInteraction k x * InverseWishart.vandermonde x ^ 2 := by
  classical
  let v (i : Fin N) := (x i)⁻¹
  have hpair (p : Fin N × Fin N) :
      (∑ i, v i ^ k * jacobiGapSlope i p) =
        -jacobiGap x p * inversePowerPair k (v p.1) (v p.2) := by
    simp only [jacobiGapSlope, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact inv_pow_sub_inv_pow k (hx p.1) (hx p.2)
  unfold jacobiVandermondePartial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p ∈ InverseWishart.indexPairs N,
        (∏ q ∈ (InverseWishart.indexPairs N).erase p, jacobiGap x q ^ 2) *
          (2 * jacobiGap x p * ∑ i, v i ^ k * jacobiGapSlope i p) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl ?_
      intro i _
      dsimp only [v]
      ring
    _ = ∑ p ∈ InverseWishart.indexPairs N,
        (-2 * InverseWishart.vandermonde x ^ 2) * inversePowerPair k (v p.1) (v p.2) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hpair]
      have hprod := Finset.prod_erase_mul _ (fun q => jacobiGap x q ^ 2) hp
      rw [show InverseWishart.vandermonde x ^ 2 =
        ∏ q ∈ InverseWishart.indexPairs N, jacobiGap x q ^ 2 by
          simp [InverseWishart.vandermonde, jacobiGap, ← Finset.prod_pow], ← hprod]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← two_mul_sum_inversePowerPair x k]
      dsimp only [v]
      ring

/-- The flux `(1-x)x^{-(k+1)}` gives successive interaction orders. -/
theorem sum_shifted_inv_pow_mul_jacobiVandermondePartial {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, x i ≠ 0) (k : ℕ) :
    (∑ i, ((1 - x i) * (x i)⁻¹ ^ (k + 1)) * jacobiVandermondePartial i x) =
      -(jacobiInversePowerInteraction (k + 1) x - jacobiInversePowerInteraction k x) *
        InverseWishart.vandermonde x ^ 2 := by
  have h (i : Fin N) : (1 - x i) * (x i)⁻¹ ^ (k + 1) =
      (x i)⁻¹ ^ (k + 1) - (x i)⁻¹ ^ k := by
    rw [pow_succ]
    field_simp [hx i]
  simp_rw [h, sub_mul, Finset.sum_sub_distrib, sum_inv_pow_mul_jacobiVandermondePartial hx]
  ring

end SymplecticOrthogonal
