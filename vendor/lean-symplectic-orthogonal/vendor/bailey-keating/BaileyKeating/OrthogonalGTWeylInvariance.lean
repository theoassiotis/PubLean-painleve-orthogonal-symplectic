import BaileyKeating.OrthogonalWeylGT
import BaileyKeating.GTWeylInvariance

/-! # Weyl invariance of the literal signed orthogonal GT sum -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Matrix Finset
variable {m N : ℕ}

theorem continuous_patternMonomial {lam : TypeC.RectanglePartition m N} (p : TopPatterns lam) :
    Continuous (fun x : Fin m → ℂˣ => patternMonomial p x) := by
  unfold patternMonomial
  apply continuous_finset_prod
  intro j _
  exact (Units.continuous_val.comp (continuous_apply j)).zpow₀ _
    (fun x => Or.inl (Units.ne_zero (x j)))

theorem continuous_gtOrthogonalSchur (lam : TypeC.RectanglePartition m N) :
    Continuous (fun x : Fin m → ℂˣ => gtOrthogonalSchur lam x) := by
  unfold gtOrthogonalSchur
  apply continuous_finset_sum
  intro p _
  exact continuous_patternMonomial p

theorem normalizedDenominator_ne_zero_of_typeC (x : Fin m → ℂˣ)
    (hx : (TypeC.weylDenominator x).det ≠ 0) :
    (TypeD.normalizedDenominator x).det ≠ 0 := by
  rw [TypeC.weylDenominator_det_spectral] at hx
  rw [TypeD.normalizedDenominator_det]
  exact (mul_ne_zero_iff.mp hx).2

theorem gtOrthogonalSchur_permute (lam : TypeC.RectanglePartition m N)
    (x : Fin m → ℂˣ) (σ : Equiv.Perm (Fin m)) :
    gtOrthogonalSchur lam (x ∘ σ) = gtOrthogonalSchur lam x := by
  have hc : Continuous (fun x : Fin m → ℂˣ => x ∘ σ) :=
    continuous_pi (fun i => continuous_apply (σ i))
  have he : (fun x : Fin m → ℂˣ => gtOrthogonalSchur lam (x ∘ σ)) =
      gtOrthogonalSchur lam := by
    apply TypeC.weyl_regular_ext ((continuous_gtOrthogonalSchur lam).comp hc)
      (continuous_gtOrthogonalSchur lam)
    intro y hy
    have hd : (TypeD.normalizedDenominator (y ∘ σ)).det =
        (Equiv.Perm.sign σ : ℂ) * (TypeD.normalizedDenominator y).det :=
      by
        change ((TypeD.normalizedDenominator y).submatrix id σ).det = _
        exact Matrix.det_permute' σ _
    have ha : (TypeD.characterAlternant lam (y ∘ σ)).det =
        (Equiv.Perm.sign σ : ℂ) * (TypeD.characterAlternant lam y).det :=
      by
        change ((TypeD.characterAlternant lam y).submatrix id σ).det = _
        exact Matrix.det_permute' σ _
    have hs : (Equiv.Perm.sign σ : ℂ) ≠ 0 := by
      exact_mod_cast (Units.ne_zero (Equiv.Perm.sign σ))
    have h := gtOrthogonalSchur_alternant lam (y ∘ σ)
    rw [hd,ha,mul_assoc] at h
    apply mul_left_cancel₀ (normalizedDenominator_ne_zero_of_typeC y hy)
    exact ((mul_left_cancel₀ hs) h).trans (gtOrthogonalSchur_alternant lam y).symm
  exact congrFun he x

theorem normalizedLaurentPower_invertParameters (s : Fin m → Bool) (x : Fin m → ℂˣ)
    (j : Fin m) (d : ℕ) :
    TypeD.normalizedLaurentPower d (TypeC.invertParameters s x j) =
      TypeD.normalizedLaurentPower d (x j) := by
  cases h : s j <;> simp [TypeC.invertParameters,TypeD.normalizedLaurentPower,h,add_comm]

theorem gtOrthogonalSchur_invertParameters (lam : TypeC.RectanglePartition m N)
    (s : Fin m → Bool) (x : Fin m → ℂˣ) :
    gtOrthogonalSchur lam (TypeC.invertParameters s x) = gtOrthogonalSchur lam x := by
  have hd (y : Fin m → ℂˣ) : TypeD.normalizedDenominator (TypeC.invertParameters s y) =
      TypeD.normalizedDenominator y := by
    ext i j
    exact normalizedLaurentPower_invertParameters s y j _
  have ha (y : Fin m → ℂˣ) : TypeD.characterAlternant lam (TypeC.invertParameters s y) =
      TypeD.characterAlternant lam y := by
    ext i j
    exact normalizedLaurentPower_invertParameters s y j _
  have he : (fun x : Fin m → ℂˣ => gtOrthogonalSchur lam (TypeC.invertParameters s x)) =
      gtOrthogonalSchur lam := by
    apply TypeC.weyl_regular_ext
      ((continuous_gtOrthogonalSchur lam).comp (TypeC.continuous_invertParameters s))
      (continuous_gtOrthogonalSchur lam)
    intro y hy
    apply mul_left_cancel₀ (normalizedDenominator_ne_zero_of_typeC y hy)
    have h := gtOrthogonalSchur_alternant lam (TypeC.invertParameters s y)
    rw [hd,ha] at h
    exact h.trans (gtOrthogonalSchur_alternant lam y).symm
  exact congrFun he x
end BaileyKeating.Orthogonal
