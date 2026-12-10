import BaileyKeating.WeylRegularDensity

/-! # Signed-permutation invariance of every literal type-C GT sum -/

noncomputable section
namespace BaileyKeating.TypeC
open Matrix Finset

variable {m N : ℕ}

theorem weylDenominator_permute (x : Fin m → ℂˣ) (σ : Equiv.Perm (Fin m)) :
    (weylDenominator (x ∘ σ)).det = Equiv.Perm.sign σ * (weylDenominator x).det := by
  change ((weylDenominator x).submatrix id σ).det = _
  exact Matrix.det_permute' σ _

theorem characterAlternant_permute (lam : RectanglePartition m N)
    (x : Fin m → ℂˣ) (σ : Equiv.Perm (Fin m)) :
    (characterAlternant lam (x ∘ σ)).det =
      Equiv.Perm.sign σ * (characterAlternant lam x).det := by
  change ((characterAlternant lam x).submatrix id σ).det = _
  exact Matrix.det_permute' σ _

/-- Permuting arbitrary nonzero parameters preserves the actual GT sum. -/
theorem gtSymplecticSchur_permute (lam : RectanglePartition m N)
    (x : Fin m → ℂˣ) (σ : Equiv.Perm (Fin m)) :
    gtSymplecticSchur lam (x ∘ σ) = gtSymplecticSchur lam x := by
  have hc : Continuous (fun x : Fin m → ℂˣ => x ∘ σ) := by
    exact continuous_pi (fun i => continuous_apply (σ i))
  have he : (fun x : Fin m → ℂˣ => gtSymplecticSchur lam (x ∘ σ)) =
      gtSymplecticSchur lam := by
    apply weyl_regular_ext ((continuous_gtSymplecticSchur lam).comp hc)
      (continuous_gtSymplecticSchur lam)
    intro y hy
    have hs : (Equiv.Perm.sign σ : ℂ) ≠ 0 := by
      exact_mod_cast (Units.ne_zero (Equiv.Perm.sign σ))
    have h := gtSymplecticSchur_alternant lam (y ∘ σ)
    rw [weylDenominator_permute, characterAlternant_permute, mul_assoc] at h
    have h' := (mul_left_cancel₀ hs) h
    apply mul_left_cancel₀ hy
    exact h'.trans (gtSymplecticSchur_alternant lam y).symm
  exact congrFun he x

/-- Independently invert any selected coordinates. -/
def invertParameters (s : Fin m → Bool) (x : Fin m → ℂˣ) : Fin m → ℂˣ :=
  fun i => if s i then (x i)⁻¹ else x i

def inversionSign (s : Fin m → Bool) : Fin m → ℂ :=
  fun i => if s i then -1 else 1

theorem powerDifference_invertParameters (s : Fin m → Bool) (x : Fin m → ℂˣ)
    (i : Fin m) (d : ℕ) :
    (invertParameters s x i : ℂ) ^ d - ((invertParameters s x i : ℂ)⁻¹) ^ d =
      inversionSign s i * ((x i : ℂ) ^ d - ((x i : ℂ)⁻¹) ^ d) := by
  cases h : s i <;> simp [invertParameters, inversionSign, h]

theorem weylDenominator_invertParameters (s : Fin m → Bool) (x : Fin m → ℂˣ) :
    (weylDenominator (invertParameters s x)).det =
      (∏ i, inversionSign s i) * (weylDenominator x).det := by
  have he : weylDenominator (invertParameters s x) =
      Matrix.of (fun i j => inversionSign s j * weylDenominator x i j) := by
    ext i j
    exact powerDifference_invertParameters s x j (m - i.val)
  rw [he, Matrix.det_mul_row]

theorem characterAlternant_invertParameters (lam : RectanglePartition m N)
    (s : Fin m → Bool) (x : Fin m → ℂˣ) :
    (characterAlternant lam (invertParameters s x)).det =
      (∏ i, inversionSign s i) * (characterAlternant lam x).det := by
  have he : characterAlternant lam (invertParameters s x) =
      Matrix.of (fun i j => inversionSign s j * characterAlternant lam x i j) := by
    ext i j
    exact powerDifference_invertParameters s x j ((lam.val i).val + m - i.val)
  rw [he, Matrix.det_mul_row]

theorem continuous_invertParameters (s : Fin m → Bool) :
    Continuous (invertParameters s : (Fin m → ℂˣ) → (Fin m → ℂˣ)) := by
  apply continuous_pi
  intro i
  cases h : s i
  · simpa only [invertParameters, h, Bool.false_eq_true, ↓reduceIte] using continuous_apply i
  · simpa only [invertParameters, h, ↓reduceIte, Function.comp_def] using
      ((continuous_inv : Continuous (Inv.inv : ℂˣ → ℂˣ)).comp (continuous_apply i))

/-- Independent inversions preserve every GT sum, also at singular Weyl points. -/
theorem gtSymplecticSchur_invertParameters (lam : RectanglePartition m N)
    (s : Fin m → Bool) (x : Fin m → ℂˣ) :
    gtSymplecticSchur lam (invertParameters s x) = gtSymplecticSchur lam x := by
  have he : (fun x : Fin m → ℂˣ => gtSymplecticSchur lam (invertParameters s x)) =
      gtSymplecticSchur lam := by
    apply weyl_regular_ext
      ((continuous_gtSymplecticSchur lam).comp (continuous_invertParameters s))
      (continuous_gtSymplecticSchur lam)
    intro y hy
    have hs : (∏ i, inversionSign s i) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      cases h : s i <;> simp [inversionSign, h]
    have h := gtSymplecticSchur_alternant lam (invertParameters s y)
    rw [weylDenominator_invertParameters, characterAlternant_invertParameters,
      mul_assoc] at h
    have h' := (mul_left_cancel₀ hs) h
    apply mul_left_cancel₀ hy
    exact h'.trans (gtSymplecticSchur_alternant lam y).symm
  exact congrFun he x

/-- The full signed-permutation Weyl symmetry, for arbitrary source signatures. -/
theorem gtSymplecticSchur_signed_permute (lam : RectanglePartition m N)
    (s : Fin m → Bool) (σ : Equiv.Perm (Fin m)) (x : Fin m → ℂˣ) :
    gtSymplecticSchur lam (invertParameters s (x ∘ σ)) = gtSymplecticSchur lam x := by
  rw [gtSymplecticSchur_invertParameters, gtSymplecticSchur_permute]

end BaileyKeating.TypeC
