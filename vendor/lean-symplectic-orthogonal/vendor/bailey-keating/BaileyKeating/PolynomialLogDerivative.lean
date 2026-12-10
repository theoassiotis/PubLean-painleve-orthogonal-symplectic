import BaileyKeating.DerivationPolynomialChain
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Finite logarithmic derivative calculations at nonzero polynomial factors -/

noncomputable section
namespace BaileyKeating
open Finset MvPolynomial

variable {A κ : Type*} [CommRing A] [Algebra ℂ A] [DecidableEq κ]

theorem eval_derivation_prod (φ : A →ₐ[ℂ] ℂ) (D : Derivation ℂ A A)
    (s : Finset κ) (f : κ → A) (hf : ∀ i ∈ s, φ (f i) ≠ 0) :
    φ (D (∏ i ∈ s, f i)) = φ (∏ i ∈ s, f i) * ∑ i ∈ s, φ (D (f i)) / φ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]
    field_simp
    ring

omit [DecidableEq κ] in
theorem derivation_fintype_sum_apply [Fintype κ] (D : κ → Derivation ℂ A A) (p : A) :
    (∑ i, D i) p = ∑ i, D i p := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom
    (R := ℂ) (A := A) (M := A)) D Finset.univ) p
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using h

variable {ι : Type*} [Fintype ι]

def finiteCoordinateDerivation (F : ι → ℂ) :
    Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) :=
  ∑ i, (MvPolynomial.C (F i) : MvPolynomial ι ℂ) •
    (MvPolynomial.pderiv i : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))

@[simp] theorem finiteCoordinateDerivation_apply (F : ι → ℂ) (p : MvPolynomial ι ℂ) :
    finiteCoordinateDerivation F p = ∑ i, MvPolynomial.C (F i) * MvPolynomial.pderiv i p := by
  have h := derivation_fintype_sum_apply (fun i =>
    (MvPolynomial.C (F i) : MvPolynomial ι ℂ) •
      (MvPolynomial.pderiv i : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))) p
  simpa only [finiteCoordinateDerivation, Derivation.smul_apply, smul_eq_mul] using h

@[simp] theorem finiteCoordinateDerivation_X [DecidableEq ι] (F : ι → ℂ) (i : ι) :
    finiteCoordinateDerivation F (MvPolynomial.X i) = MvPolynomial.C (F i) := by
  simp [finiteCoordinateDerivation_apply, MvPolynomial.pderiv_X, Pi.single_apply]

end BaileyKeating
