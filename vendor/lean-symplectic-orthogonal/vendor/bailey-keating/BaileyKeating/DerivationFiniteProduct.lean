import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! # Derivatives of finite products with one varying factor -/

noncomputable section
namespace BaileyKeating
open Finset

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [DecidableEq ι]

theorem derivation_prod_eq_zero (D : Derivation R A A) (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, D (f i) = 0) : D (∏ i ∈ s, f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Derivation.leibniz,
      h i (Finset.mem_insert_self i s), ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
    simp

theorem derivation_prod_single (D : Derivation R A A) (s : Finset ι) (f : ι → A) (i : ι)
    (hi : i ∈ s) (h : ∀ j ∈ s, j ≠ i → D (f j) = 0) :
    D (∏ j ∈ s, f j) = D (f i) * ∏ j ∈ s.erase i, f j := by
  have he : D (∏ j ∈ s.erase i, f j) = 0 :=
    derivation_prod_eq_zero D _ f (fun j hj => h j (Finset.mem_of_mem_erase hj)
      (Finset.ne_of_mem_erase hj))
  rw [← Finset.mul_prod_erase s f hi, Derivation.leibniz, he]
  simp only [smul_eq_mul]
  ring

theorem derivation_prod_single_twice (D : Derivation R A A) (s : Finset ι) (f : ι → A) (i : ι)
    (hi : i ∈ s) (h : ∀ j ∈ s, j ≠ i → D (f j) = 0) :
    D (D (∏ j ∈ s, f j)) = D (D (f i)) * ∏ j ∈ s.erase i, f j := by
  have he : D (∏ j ∈ s.erase i, f j) = 0 :=
    derivation_prod_eq_zero D _ f (fun j hj => h j (Finset.mem_of_mem_erase hj)
      (Finset.ne_of_mem_erase hj))
  rw [derivation_prod_single D s f i hi h, Derivation.leibniz, he]
  simp only [smul_eq_mul]
  ring

theorem derivation_twice_mul (D : Derivation R A A) (p q : A) :
    D (D (p*q)) = D (D p) * q + 2 * (D p * D q) + p * D (D q) := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  ring

end BaileyKeating
