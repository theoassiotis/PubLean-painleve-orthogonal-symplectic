module

public import SymplecticOrthogonal.HaarTorusOrthogonality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Fin.Rev

/-! Evaluation of a finite character expansion on the normalized paired torus. -/

open Finset MeasureTheory Matrix Set
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The rescaled second-kind Chebyshev alternant in the spectral coordinate
`2 cos θ`. -/
def sineChebyshevAlternant {N : ℕ} (d : Fin N → ℕ) (θ : Fin N → ℝ) : ℂ :=
  (Matrix.of fun i j => (Polynomial.Chebyshev.S ℂ (d i : ℤ)).eval
    (2 * (Real.cos (θ j) : ℂ))).det

/-- The normalized rescaled first-kind Chebyshev alternant, with degree zero
represented by the constant one. -/
def cosineChebyshevAlternant {N : ℕ} (d : Fin N → ℕ) (θ : Fin N → ℝ) : ℂ :=
  (Matrix.of fun i j => if d i = 0 then 1 else
    (Polynomial.Chebyshev.C ℂ (d i : ℤ)).eval (2 * (Real.cos (θ j) : ℂ))).det

private def cosineRowScale (n : ℕ) : ℂ := if n = 0 then 1 else 2

private theorem cosineRowScale_ne_zero (n : ℕ) : cosineRowScale n ≠ 0 := by
  unfold cosineRowScale
  split <;> norm_num

private theorem complex_ofReal_det_eval {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ((Matrix.of f).det : ℂ) = (Matrix.of fun i j => (f i j : ℂ)).det := by
  rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
  rfl

private theorem sineChebyshevAlternant_mul_sin {N : ℕ} (d : Fin N → ℕ) (θ : Fin N → ℝ) :
    (∏ j, (Real.sin (θ j) : ℂ)) * sineChebyshevAlternant d θ =
      ((Matrix.of (fun i j => Real.sin ((d i + 1 : ℕ) * θ j))).det : ℂ) := by
  rw [complex_ofReal_det_eval, sineChebyshevAlternant, ← Matrix.det_mul_row]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [mul_comm, Complex.ofReal_cos, Complex.ofReal_sin,
    Polynomial.Chebyshev.S_two_mul_complex_cos]
  push_cast
  rfl

private theorem cosineChebyshevAlternant_eq_cos {N : ℕ} (d : Fin N → ℕ) (θ : Fin N → ℝ) :
    cosineChebyshevAlternant d θ =
      (∏ i, cosineRowScale (d i)) *
        ((Matrix.of (fun i j => Real.cos (d i * θ j))).det : ℂ) := by
  rw [complex_ofReal_det_eval, cosineChebyshevAlternant, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply, cosineRowScale]
  by_cases h : d i = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_cos,
      Polynomial.Chebyshev.C_two_mul_complex_cos]
    push_cast
    rfl

/-- Reversing the row indices identifies the descending zero-signature
degrees with the ascending baseline used in the analytic proof. -/
def descendingChebyshevDegrees (N : ℕ) (i : Fin N) : ℕ := (Fin.revPerm i).val

private theorem det_descendingChebyshevDegrees {N : ℕ}
    (f : ℕ → ℝ → ℝ) (θ : Fin N → ℝ) :
    ((Matrix.of (fun i j => f (descendingChebyshevDegrees N i) (θ j))).det : ℂ) =
      (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℂ)) *
        ((Matrix.of (fun i j => f i.val (θ j))).det : ℂ) := by
  have h := Matrix.det_permute (Fin.revPerm : Equiv.Perm (Fin N))
    (Matrix.of fun i j : Fin N => f i.val (θ j))
  change (Matrix.of (fun i j => f (descendingChebyshevDegrees N i) (θ j))).det = _ at h
  exact_mod_cast h

private theorem reverseSign_ne_zero (N : ℕ) :
    (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℂ)) ≠ 0 := by
  exact_mod_cast (Units.ne_zero (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N))))

/-- The exact spectral Chebyshev quotient for a nonzero symplectic signature
has zero average under the proposed normalized angular law. -/
theorem integral_usp_eigenangleLaw_eq_zero_of_chebyshev {N : ℕ}
    (F : (Fin N → ℝ) → ℂ) (d : Fin N → ℕ) (hd : ∃ i, N ≤ d i)
    (hF : ∀ θ, sineChebyshevAlternant (descendingChebyshevDegrees N) θ * F θ =
      sineChebyshevAlternant d θ) :
    (∫ θ, F θ ∂eigenangleLaw N (fun t => Real.sin t ^ (2 : ℕ))) = 0 := by
  let ε : ℂ := (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ)
  refine integral_usp_eigenangleLaw_complex_eq_zero_of_sineAlternant F d ε⁻¹ hd ?_
  intro θ
  have h := congrArg (fun a : ℂ => (∏ j, (Real.sin (θ j) : ℂ)) * a) (hF θ)
  change (∏ j, (Real.sin (θ j) : ℂ)) *
      (sineChebyshevAlternant (descendingChebyshevDegrees N) θ * F θ) =
    (∏ j, (Real.sin (θ j) : ℂ)) * sineChebyshevAlternant d θ at h
  rw [← mul_assoc, sineChebyshevAlternant_mul_sin, sineChebyshevAlternant_mul_sin,
    det_descendingChebyshevDegrees (fun n t => Real.sin ((n + 1 : ℕ) * t))] at h
  let B : ℂ := ((Matrix.of (fun i j : Fin N => Real.sin ((i.val + 1 : ℕ) * θ j))).det : ℝ)
  let A : ℂ := ((Matrix.of (fun i j : Fin N => Real.sin ((d i + 1 : ℕ) * θ j))).det : ℝ)
  change ε * B * F θ = A at h
  change F θ * B = ε⁻¹ * A
  have hε : ε ≠ 0 := reverseSign_ne_zero N
  apply mul_left_cancel₀ hε
  calc
    ε * (F θ * B) = ε * B * F θ := by ring
    _ = A := h
    _ = ε * (ε⁻¹ * A) := by rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul]

/-- The exact spectral Chebyshev quotient for a nonzero even orthogonal
signature has zero average under the proposed normalized angular law. -/
theorem integral_so_eigenangleLaw_eq_zero_of_chebyshev {N : ℕ}
    (F : (Fin N → ℝ) → ℂ) (d : Fin N → ℕ) (hd : ∃ i, N ≤ d i)
    (hF : ∀ θ, cosineChebyshevAlternant (descendingChebyshevDegrees N) θ * F θ =
      cosineChebyshevAlternant d θ) :
    (∫ θ, F θ ∂eigenangleLaw N (fun _ => 1)) = 0 := by
  let ε : ℂ := (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ)
  let c : ℂ := (∏ i, cosineRowScale (descendingChebyshevDegrees N i)) * ε
  let q : ℂ := ∏ i, cosineRowScale (d i)
  have hc : c ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => cosineRowScale_ne_zero _) (reverseSign_ne_zero N)
  refine integral_so_eigenangleLaw_complex_eq_zero_of_cosineAlternant F d (c⁻¹ * q) hd ?_
  intro θ
  have he := hF θ
  rw [cosineChebyshevAlternant_eq_cos, cosineChebyshevAlternant_eq_cos,
    det_descendingChebyshevDegrees (fun n t => Real.cos (n * t)), ← mul_assoc] at he
  let B : ℂ := ((Matrix.of (fun i j : Fin N => Real.cos ((i.val : ℝ) * θ j))).det : ℝ)
  let A : ℂ := ((Matrix.of (fun i j : Fin N => Real.cos (d i * θ j))).det : ℝ)
  change c * B * F θ = q * A at he
  change F θ * B = (c⁻¹ * q) * A
  apply mul_left_cancel₀ hc
  calc
    c * (F θ * B) = c * B * F θ := by ring
    _ = q * A := he
    _ = c * ((c⁻¹ * q) * A) := by
      rw [← mul_assoc c (c⁻¹ * q), ← mul_assoc c c⁻¹, mul_inv_cancel₀ hc, one_mul]


private theorem integrable_continuous_eigenangleLaw {N : ℕ} {w : ℝ → ℝ}
    [IsFiniteMeasure (eigenangleLaw N w)] {f : (Fin N → ℝ) → ℂ} (hf : Continuous f) :
    Integrable f (eigenangleLaw N w) := by
  let K : Set (Fin N → ℝ) := Icc 0 (fun _ => Real.pi)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_eigenangleLaw_mem N w] with θ hθ
  exact hB θ ⟨fun j => (hθ.2 j).1.le, fun j => (hθ.2 j).2.le⟩

private theorem integral_torus_characterExpansion {N k : ℕ} {L : Type*}
    [Fintype L] [DecidableEq L] (w : ℝ → ℝ) [IsProbabilityMeasure (eigenangleLaw N w)]
    (z : Fin k → ℂ) (trivial : L) (scale : ℂ) (c : L → ℂ)
    (χ : L → (Fin N → ℝ) → ℂ) (hχ : ∀ l, Continuous (χ l))
    (hzero : ∀ θ, χ trivial θ = 1)
    (hvanish : ∀ l ≠ trivial, (∫ θ, χ l θ ∂eigenangleLaw N w) = 0)
    (hexpand : ∀ θ,
      (∏ i, ∏ j, (1 + z i * Complex.exp (Complex.I * (θ j : ℂ))) *
        (1 + z i * (Complex.exp (Complex.I * (θ j : ℂ)))⁻¹)) =
      scale * ∑ l, c l * χ l θ) :
    (∫ θ, ∏ i, (1 - (-z i) • diagonalEigenangleMatrix θ).det
      ∂eigenangleLaw N w) = scale * c trivial := by
  have htest (θ : Fin N → ℝ) :
      (∏ i, (1 - (-z i) • diagonalEigenangleMatrix θ).det) =
        scale * ∑ l, c l * χ l θ := by
    simpa only [determinant_diagonalEigenangleMatrix_eq_phase_factors, neg_mul, sub_neg_eq_add]
      using hexpand θ
  simp_rw [htest]
  rw [integral_const_mul, integral_finsetSum _ (fun l _ =>
    (integrable_continuous_eigenangleLaw (hχ l)).const_mul _)]
  simp_rw [integral_const_mul]
  congr 1
  rw [Finset.sum_eq_single trivial]
  · simp [hzero]
  · intro l _ hl
    rw [hvanish l hl, mul_zero]
  · simp

/-- Integrate the source's paired factor expansion when every nontrivial
symplectic character is specified by its second-kind Chebyshev alternant. -/
theorem integral_usp_torusCharacteristicProduct_of_chebyshevExpansion {N k : ℕ} {L : Type*}
    [Fintype L] [DecidableEq L] (z : Fin k → ℂ) (trivial : L) (scale : ℂ) (c : L → ℂ)
    (χ : L → (Fin N → ℝ) → ℂ) (hχ : ∀ l, Continuous (χ l))
    (hzero : ∀ θ, χ trivial θ = 1)
    (degrees : L → Fin N → ℕ) (hdegrees : ∀ l ≠ trivial, ∃ i, N ≤ degrees l i)
    (hCheb : ∀ l ≠ trivial, ∀ θ,
      sineChebyshevAlternant (descendingChebyshevDegrees N) θ * χ l θ =
        sineChebyshevAlternant (degrees l) θ)
    (hexpand : ∀ θ,
      (∏ i, ∏ j, (1 + z i * Complex.exp (Complex.I * (θ j : ℂ))) *
        (1 + z i * (Complex.exp (Complex.I * (θ j : ℂ)))⁻¹)) =
      scale * ∑ l, c l * χ l θ) :
    (∫ θ, ∏ i, (1 - (-z i) • diagonalEigenangleMatrix θ).det
      ∂eigenangleLaw N (fun t => Real.sin t ^ (2 : ℕ))) = scale * c trivial := by
  have hMap : (eigenangleLaw N (fun t => Real.sin t ^ (2 : ℕ))).map eigenangleCoordinates =
      jacobiLaw N (1 / 2) (1 / 2) := by
    simpa only [Real.rpow_zero, one_mul, zero_add] using map_usp_eigenangleLaw_eq_jacobiLaw N 0
  let _ : IsProbabilityMeasure (eigenangleLaw N (fun t => Real.sin t ^ (2 : ℕ))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_eigenangleCoordinates N).aemeasurable).1
      (hMap ▸ jacobi_isProbability N (1 / 2) (1 / 2) (by norm_num) (by norm_num))
  exact integral_torus_characterExpansion _ z trivial scale c χ hχ hzero
    (fun l hl => integral_usp_eigenangleLaw_eq_zero_of_chebyshev (χ l) (degrees l)
      (hdegrees l hl) (hCheb l hl)) hexpand

/-- Integrate the source's paired factor expansion when every nontrivial
even orthogonal character is specified by its normalized cosine alternant. -/
theorem integral_so_torusCharacteristicProduct_of_chebyshevExpansion {N k : ℕ} {L : Type*}
    [Fintype L] [DecidableEq L] (z : Fin k → ℂ) (trivial : L) (scale : ℂ) (c : L → ℂ)
    (χ : L → (Fin N → ℝ) → ℂ) (hχ : ∀ l, Continuous (χ l))
    (hzero : ∀ θ, χ trivial θ = 1)
    (degrees : L → Fin N → ℕ) (hdegrees : ∀ l ≠ trivial, ∃ i, N ≤ degrees l i)
    (hCheb : ∀ l ≠ trivial, ∀ θ,
      cosineChebyshevAlternant (descendingChebyshevDegrees N) θ * χ l θ =
        cosineChebyshevAlternant (degrees l) θ)
    (hexpand : ∀ θ,
      (∏ i, ∏ j, (1 + z i * Complex.exp (Complex.I * (θ j : ℂ))) *
        (1 + z i * (Complex.exp (Complex.I * (θ j : ℂ)))⁻¹)) =
      scale * ∑ l, c l * χ l θ) :
    (∫ θ, ∏ i, (1 - (-z i) • diagonalEigenangleMatrix θ).det
      ∂eigenangleLaw N (fun _ => 1)) = scale * c trivial := by
  have hMap : (eigenangleLaw N (fun _ => 1)).map eigenangleCoordinates =
      jacobiLaw N (-1 / 2) (-1 / 2) := by
    simpa only [Real.rpow_zero, zero_sub, neg_div] using map_so_eigenangleLaw_eq_jacobiLaw N 0
  let _ : IsProbabilityMeasure (eigenangleLaw N (fun _ => 1)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_eigenangleCoordinates N).aemeasurable).1
      (hMap ▸ jacobi_isProbability N (-1 / 2) (-1 / 2) (by norm_num) (by norm_num))
  exact integral_torus_characterExpansion _ z trivial scale c χ hχ hzero
    (fun l hl => integral_so_eigenangleLaw_eq_zero_of_chebyshev (χ l) (degrees l)
      (hdegrees l hl) (hCheb l hl)) hexpand

end SymplecticOrthogonal
