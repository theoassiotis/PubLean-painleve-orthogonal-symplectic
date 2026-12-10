module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring

/-! Positive definiteness of the monomial moment matrix used in the Laguerre Toda identity. -/

open Matrix MeasureTheory Set
open scoped Matrix

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The Gram matrix of the monomials for a weight on the positive half-line. -/
def positiveMonomialGram (n : ℕ) (w : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x in Ioi (0 : ℝ), x ^ (i.val + j.val) * w x

private theorem exists_monomial_sum_ne_zero {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) :
    ∃ x ∈ Ioi (0 : ℝ), (∑ i : Fin n, c i * x ^ i.val) ≠ 0 := by
  by_contra! h
  apply hc
  let p : Polynomial ℝ := ∑ i : Fin n, Polynomial.monomial i.val (c i)
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioi_infinite (0 : ℝ)).mono
    intro x hx
    simpa only [Set.mem_ofPred_eq, Polynomial.IsRoot, p, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial] using h x hx
  funext i
  have hp' := congrArg (fun q : Polynomial ℝ => q.coeff i.val) hp
  simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Polynomial.coeff_zero, Pi.zero_apply] using hp'

/-- A positive weight with finite monomial moments gives a positive-definite Gram matrix. -/
theorem positiveMonomialGram_posDef {n : ℕ} {w : ℝ → ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < w x)
    (hI : ∀ i j : Fin n, IntegrableOn (fun x => x ^ (i.val + j.val) * w x) (Ioi (0 : ℝ))) :
    (positiveMonomialGram n w).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [positiveMonomialGram, Matrix.conjTranspose_apply, Nat.add_comm]
  intro c hc
  let μ := volume.restrict (Ioi (0 : ℝ))
  let p (x : ℝ) : ℝ := ∑ i : Fin n, c i * x ^ i.val
  let f (x : ℝ) : ℝ := p x ^ 2 * w x
  let q (i j : Fin n) (x : ℝ) : ℝ := (c i * c j) * (x ^ (i.val + j.val) * w x)
  have hq (i j : Fin n) : Integrable (q i j) μ := (hI i j).const_mul _
  have hs (i : Fin n) : Integrable (fun x => ∑ j, q i j x) μ :=
    integrable_finsetSum _ (fun j _ => hq i j)
  have hf (x : ℝ) : f x = ∑ i, ∑ j, q i j x := by
    unfold f p q
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  have hfI : Integrable f μ :=
    (integrable_finsetSum Finset.univ (fun i _ => hs i)).congr (.of_forall (fun x => (hf x).symm))
  have hcont : Continuous p :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_id.pow i.val))
  let U := Ioi (0 : ℝ) ∩ p ⁻¹' ({0} : Set ℝ)ᶜ
  have hU : IsOpen U :=
    isOpen_Ioi.inter (isClosed_singleton.isOpen_compl.preimage hcont)
  obtain ⟨x, hx, hpx⟩ := exists_monomial_sum_ne_zero hc
  have hUp : 0 < μ U := by
    rw [show μ U = volume U by
      unfold μ
      rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr inter_subset_left]]
    exact hU.measure_pos volume ⟨x, hx, hpx⟩
  have hsubset : U ≤ᵐ[μ] Function.support f := by
    filter_upwards [hw] with y hwy hy
    exact mul_ne_zero (pow_ne_zero _ hy.2) hwy.ne'
  have hfnonneg : 0 ≤ᵐ[μ] f := by
    filter_upwards [hw] with y hwy
    exact mul_nonneg (sq_nonneg _) hwy.le
  have hpos : 0 < ∫ x, f x ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hfnonneg hfI).2
      (hUp.trans_le (measure_mono_ae hsubset))
  have hintegral : (∫ x, f x ∂μ) =
      ∑ i, ∑ j, (c i * c j) * positiveMonomialGram n w i j := by
    simp_rw [hf]
    rw [integral_finsetSum _ (fun i _ => hs i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hq i j)]
    simp only [q, integral_const_mul, positiveMonomialGram, μ, Matrix.of_apply]
  rw [hintegral] at hpos
  convert hpos using 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The positive monomial Gram determinant cannot vanish. -/
theorem positiveMonomialGram_det_pos {n : ℕ} {w : ℝ → ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < w x)
    (hI : ∀ i j : Fin n, IntegrableOn (fun x => x ^ (i.val + j.val) * w x) (Ioi (0 : ℝ))) :
    0 < (positiveMonomialGram n w).det :=
  (positiveMonomialGram_posDef hw hI).det_pos

end SymplecticOrthogonal
