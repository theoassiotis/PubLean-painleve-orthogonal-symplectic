module

public import PainleveOrthogonalSymplectic.RHUniqueness
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
Exact two-by-two conjugation algebra and the Liouville reduction for the time part
of the model Lax pair. Holomorphic extension, residue data, and differentiated
normalization are explicit premises; they are not inferred from RH labels.
-/

open Filter Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The third Pauli matrix. -/
def rhSigma3 : RHMatrix := rhDiagonal 1 (-1)

/-- Adjugate formulation of `Y σ₃ Y⁻¹`. It equals inverse conjugation when `det Y=1`. -/
def rhSigma3Conjugate (Y : RHMatrix) : RHMatrix := Y * rhSigma3 * Y.adjugate

theorem rhSigma3Conjugate_entries (Y : RHMatrix) :
    rhSigma3Conjugate Y =
      !![Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0, -2 * Y 0 0 * Y 0 1;
         2 * Y 1 0 * Y 1 1, -(Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhSigma3Conjugate, rhSigma3, rhDiagonal, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The determinant-one entry identity used in Proposition 1.8. It requires no
division by a scalar Painlevé derivative or by an entry of a local prefactor. -/
theorem rhSigma3Conjugate_apply_zero_zero (Y : RHMatrix) (hY : Y.det = 1) :
    rhSigma3Conjugate Y 0 0 = 1 + 2 * Y 0 1 * Y 1 0 := by
  have hd : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hY
  rw [rhSigma3Conjugate_entries]
  dsimp
  linear_combination hd

theorem rhSigma3Conjugate_eq_inverse (Y : RHMatrix) (hY : Y.det = 1) :
    rhSigma3Conjugate Y = Y * rhSigma3 * Y⁻¹ := by
  simp only [rhSigma3Conjugate, Matrix.inv_def, hY, Ring.inverse_one, one_smul]

/-- The diagonal entry has no linear term in a determinant-one error matrix. -/
theorem rhSigma3Conjugate_one_add (E : RHMatrix) (hE : (1 + E).det = 1) :
    rhSigma3Conjugate (1 + E) 0 0 - 1 = 2 * E 0 1 * E 1 0 := by
  rw [rhSigma3Conjugate_apply_zero_zero _ hE]
  simp

theorem norm_rhSigma3Conjugate_one_add (E : RHMatrix) (hE : (1 + E).det = 1) :
    ‖rhSigma3Conjugate (1 + E) 0 0 - 1‖ = 2 * ‖E 0 1‖ * ‖E 1 0‖ := by
  rw [rhSigma3Conjugate_one_add E hE, norm_mul, norm_mul]
  norm_num

theorem rhSigma3Conjugate_mul (A B : RHMatrix) :
    rhSigma3Conjugate (A * B) = A * rhSigma3Conjugate B * A.adjugate := by
  simp only [rhSigma3Conjugate, Matrix.adjugate_mul_distrib]
  noncomm_ring

theorem rhSigma3Conjugate_diagonal {c d : ℂ} (hcd : c * d = 1) :
    rhSigma3Conjugate (rhDiagonal c d) = rhSigma3 := by
  rw [rhSigma3Conjugate_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal, rhSigma3, hcd]

theorem diagonal_conjugate_apply_zero_zero (M : RHMatrix) {c d : ℂ} (hcd : c * d = 1) :
    (rhDiagonal c d * M * (rhDiagonal c d).adjugate) 0 0 = M 0 0 := by
  simp [rhDiagonal, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two]
  linear_combination M 0 0 * hcd

/-- All diagonal factors in (167) cancel from the relevant entry. Once the time
residue is identified with `C₁′`, this transports it directly through the error matrix. -/
theorem rhSigma3Conjugate_transport (R E Q D : RHMatrix) {l₁ l₂ d₁ d₂ : ℂ}
    (hl : l₁ * l₂ = 1) (hd : d₁ * d₂ = 1) (hQ : rhSigma3Conjugate Q = D) :
    rhSigma3Conjugate (rhDiagonal l₁ l₂ * R * E * Q * rhDiagonal d₁ d₂) 0 0 =
      (R * (E * D * E.adjugate) * R.adjugate) 0 0 := by
  rw [rhSigma3Conjugate_mul, rhSigma3Conjugate_diagonal hd]
  change rhSigma3Conjugate (rhDiagonal l₁ l₂ * R * E * Q) 0 0 = _
  have heq : rhDiagonal l₁ l₂ * R * E * Q = rhDiagonal l₁ l₂ * (R * (E * Q)) := by
    noncomm_ring
  rw [heq, rhSigma3Conjugate_mul, diagonal_conjugate_apply_zero_zero _ hl,
    rhSigma3Conjugate_mul, rhSigma3Conjugate_mul, hQ]

/-- Direct transport of the off-diagonal entry product used in the finite-rank
differential identity. No scalar-entry denominator appears. -/
theorem rh_entryProduct_transport (Y R E Q D : RHMatrix) {l₁ l₂ d₁ d₂ : ℂ}
    (hY : Y.det = 1) (hl : l₁ * l₂ = 1) (hd : d₁ * d₂ = 1)
    (hfactor : Y = rhDiagonal l₁ l₂ * R * E * Q * rhDiagonal d₁ d₂)
    (hQ : rhSigma3Conjugate Q = D) :
    Y 0 1 * Y 1 0 = ((R * (E * D * E.adjugate) * R.adjugate) 0 0 - 1) / 2 := by
  have h := rhSigma3Conjugate_apply_zero_zero Y hY
  rw [hfactor, rhSigma3Conjugate_transport R E Q D hl hd hQ] at h
  rw [hfactor]
  linear_combination -h / 2

/-- The normalized time derivative determines the coefficient of the logarithmic
derivative at infinity. This is a limit statement with fully explicit premises. -/
theorem tendsto_scaled_rhTimeQuotient {L : Filter ℂ} {P V : ℂ → RHMatrix} {D : RHMatrix}
    (hP : Tendsto P L (𝓝 1)) (hV : Tendsto (fun ξ => ξ • V ξ) L (𝓝 D)) :
    Tendsto (fun ξ => ξ • rhQuotient (V ξ) (P ξ)) L (𝓝 D) := by
  have hadj := continuous_id.matrix_adjugate.continuousAt.tendsto.comp hP
  simpa only [id_eq, Function.comp_def, rhQuotient, Matrix.adjugate_one, Matrix.mul_one, smul_mul_assoc] using
    hV.mul hadj

theorem tendsto_scaled_rhTimeQuotient_of_normalized {L : Filter ℂ}
    {Ψ Ψx N : ℂ → RHMatrix} {D : RHMatrix}
    (hN : ∀ᶠ ξ in L, (N ξ).det = 1)
    (hP : Tendsto (fun ξ => Ψ ξ * N ξ) L (𝓝 1))
    (hV : Tendsto (fun ξ => ξ • (Ψx ξ * N ξ)) L (𝓝 D)) :
    Tendsto (fun ξ => ξ • rhQuotient (Ψx ξ) (Ψ ξ)) L (𝓝 D) := by
  apply (tendsto_scaled_rhTimeQuotient hP hV).congr'
  filter_upwards [hN] with ξ hξ
  exact congrArg (fun M : RHMatrix => ξ • M) (rhQuotient_mul_right (Ψx ξ) (Ψ ξ) (N ξ) hξ)

/-- Exact cancellation of the singular exponential and sector factors in the time
logarithmic derivative. Their determinant-one property is the only needed input. -/
theorem scaled_rhTimeQuotient_factorization (A Ax E : RHMatrix) {ξ : ℂ}
    (hξ : ξ ≠ 0) (hE : E.det = 1) :
    ξ • rhQuotient ((Ax + ξ⁻¹ • (A * rhSigma3)) * E) (A * E) =
      (ξ • Ax) * A.adjugate + rhSigma3Conjugate A := by
  rw [rhQuotient_mul_right _ _ E hE]
  simp only [rhQuotient, add_mul, smul_mul_assoc, smul_add, smul_smul,
    mul_inv_cancel₀ hξ, one_smul, rhSigma3Conjugate]

/-- Origin residue from explicit local factorization and derivative limits. No
division by entries of the local prefactor is used. -/
theorem tendsto_scaled_rhTimeQuotient_of_origin_factorization {L : Filter ℂ}
    {Ψ Ψx A Ax E : ℂ → RHMatrix} {Q : RHMatrix}
    (hξ : ∀ᶠ ξ in L, ξ ≠ 0) (hE : ∀ᶠ ξ in L, (E ξ).det = 1)
    (hΨ : ∀ᶠ ξ in L, Ψ ξ = A ξ * E ξ)
    (hΨx : ∀ᶠ ξ in L, Ψx ξ = (Ax ξ + ξ⁻¹ • (A ξ * rhSigma3)) * E ξ)
    (hA : Tendsto A L (𝓝 Q)) (hAx : Tendsto (fun ξ => ξ • Ax ξ) L (𝓝 0)) :
    Tendsto (fun ξ => ξ • rhQuotient (Ψx ξ) (Ψ ξ)) L (𝓝 (rhSigma3Conjugate Q)) := by
  have hadj := continuous_id.matrix_adjugate.continuousAt.tendsto.comp hA
  have hconj : Tendsto (fun ξ => rhSigma3Conjugate (A ξ)) L (𝓝 (rhSigma3Conjugate Q)) :=
    (hA.mul_const rhSigma3).mul hadj
  have hlim := (hAx.mul hadj).add hconj
  simp only [Matrix.zero_mul, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [hξ, hE, hΨ, hΨx] with ξ hξ hE hΨ hΨx
  rw [hΨ, hΨx, scaled_rhTimeQuotient_factorization _ _ _ hξ hE]
  rfl

/-- The origin prefactor has determinant one when the original and the removed
singular factors do. This justifies replacing its adjugate by its inverse. -/
theorem det_origin_prefactor_eq_one {L : Filter ℂ} [L.NeBot]
    {Ψ A E : ℂ → RHMatrix} {Q : RHMatrix}
    (hΨ : ∀ᶠ ξ in L, (Ψ ξ).det = 1) (hE : ∀ᶠ ξ in L, (E ξ).det = 1)
    (hfactor : ∀ᶠ ξ in L, Ψ ξ = A ξ * E ξ) (hA : Tendsto A L (𝓝 Q)) : Q.det = 1 := by
  have hdetA : ∀ᶠ ξ in L, (A ξ).det = 1 := by
    filter_upwards [hΨ, hE, hfactor] with ξ hΨ hE hfactor
    simpa only [hfactor, Matrix.det_mul, hE, mul_one] using hΨ
  have hlim := continuous_id.matrix_det.continuousAt.tendsto.comp hA
  have hone : Tendsto (fun ξ => (A ξ).det) L (𝓝 1) :=
    tendsto_const_nhds.congr' (hdetA.mono fun ξ hξ => hξ.symm)
  exact tendsto_nhds_unique hlim hone

/-- Liouville reduction for the time Lax equation. The holomorphic extension of the
scaled logarithmic derivative and its origin residue are explicit hypotheses. -/
theorem rh_timeLax_of_holomorphic_scaled_extension
    {Ψ Ψx H : ℂ → RHMatrix} {Q D : RHMatrix}
    (hdet : ∀ ξ ∈ rhDomain, (Ψ ξ).det = 1)
    (hH : Differentiable ℂ H)
    (hHeq : ∀ ξ ∈ rhDomain, H ξ = ξ • rhQuotient (Ψx ξ) (Ψ ξ))
    (hzero : H 0 = rhSigma3Conjugate Q)
    (hinfty : Tendsto (fun ξ => ξ • rhQuotient (Ψx ξ) (Ψ ξ))
      (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 D)) :
    rhSigma3Conjugate Q = D ∧
      ∀ ξ ∈ rhDomain, Ψx ξ = ξ⁻¹ • (D * Ψ ξ) := by
  have hlim : Tendsto H (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 D) := by
    apply hinfty.congr'
    filter_upwards [show ∀ᶠ ξ in cocompact ℂ ⊓ 𝓟 rhDomain, ξ ∈ rhDomain from
      (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right] with ξ hξ
    exact (hHeq ξ hξ).symm
  have hconst := hH.eq_const_of_tendsto_cocompact
    (tendsto_cocompact_of_dense_restriction dense_rhDomain hH.continuous hlim)
  have hD (ξ : ℂ) : H ξ = D := congrFun hconst ξ
  refine ⟨hzero.symm.trans (hD 0), fun ξ hξ => ?_⟩
  have hprod : D * Ψ ξ = ξ • Ψx ξ := by
    rw [← hD ξ, hHeq ξ hξ, smul_mul_assoc, rhQuotient_reconstruct _ _ (hdet ξ hξ)]
  rw [hprod, smul_smul, inv_mul_cancel₀ hξ.1, one_smul]

/-- Residue-limit version of the Liouville reduction, suited to the preceding local
factorization theorem. Continuity of the holomorphic extension identifies its value at zero. -/
theorem rh_timeLax_of_holomorphic_scaled_extension_limits
    {Ψ Ψx H : ℂ → RHMatrix} {Q D : RHMatrix}
    (hdet : ∀ ξ ∈ rhDomain, (Ψ ξ).det = 1)
    (hH : Differentiable ℂ H)
    (hHeq : ∀ ξ ∈ rhDomain, H ξ = ξ • rhQuotient (Ψx ξ) (Ψ ξ))
    (hzero : Tendsto (fun ξ => ξ • rhQuotient (Ψx ξ) (Ψ ξ)) (𝓝[rhDomain] 0)
      (𝓝 (rhSigma3Conjugate Q)))
    (hinfty : Tendsto (fun ξ => ξ • rhQuotient (Ψx ξ) (Ψ ξ))
      (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 D)) :
    rhSigma3Conjugate Q = D ∧
      ∀ ξ ∈ rhDomain, Ψx ξ = ξ⁻¹ • (D * Ψ ξ) := by
  have hne : (𝓝[rhDomain] (0 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain 0)
  have hzero' : Tendsto H (𝓝[rhDomain] 0) (𝓝 (rhSigma3Conjugate Q)) := by
    apply hzero.congr'
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact (hHeq ξ hξ).symm
  have hval : H 0 = rhSigma3Conjugate Q := by
    refine @tendsto_nhds_unique RHMatrix ℂ _ _ H (𝓝[rhDomain] (0 : ℂ)) _ _ hne ?_ hzero'
    exact hH.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact rh_timeLax_of_holomorphic_scaled_extension hdet hH hHeq hval hinfty

/-- The time Lax equation for a parameter family, conditional on the explicit
holomorphic extension and differentiated normalization. Its residue is the actual
derivative of `C₁`, and simultaneously the conjugation by the origin prefactor `Q`. -/
theorem ModelRH.hasDerivAt_time_lax_of_scaled_extension
    {a x : ℝ} {Ψ : ℝ → ℂ → RHMatrix} {C₁ : ℝ → RHMatrix}
    {Ψx H : ℂ → RHMatrix} {Q D : RHMatrix}
    (hmodel : ModelRH a x (Ψ x) (C₁ x)) (hC₁ : HasDerivAt C₁ D x)
    (hparam : ∀ ξ ∈ rhDomain, HasDerivAt (fun y => Ψ y ξ) (Ψx ξ) x)
    (hH : Differentiable ℂ H)
    (hHeq : ∀ ξ ∈ rhDomain, H ξ = ξ • rhQuotient (Ψx ξ) (Ψ x ξ))
    (hzero : Tendsto (fun ξ => ξ • rhQuotient (Ψx ξ) (Ψ x ξ)) (𝓝[rhDomain] 0)
      (𝓝 (rhSigma3Conjugate Q)))
    (hnorm : Tendsto (fun ξ => ξ • (Ψx ξ * rhInfinityNormalizer ξ))
      (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 D)) :
    HasDerivAt C₁ (rhSigma3Conjugate Q) x ∧
      ∀ ξ ∈ rhDomain, HasDerivAt (fun y => Ψ y ξ)
        (ξ⁻¹ • (rhSigma3Conjugate Q * Ψ x ξ)) x := by
  have hN : ∀ᶠ ξ in cocompact ℂ ⊓ 𝓟 rhDomain, (rhInfinityNormalizer ξ).det = 1 := by
    filter_upwards [show ∀ᶠ ξ in cocompact ℂ ⊓ 𝓟 rhDomain, ξ ∈ rhDomain from
      (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right] with ξ hξ
    exact det_rhInfinityNormalizer hξ.1
  have hinfty := tendsto_scaled_rhTimeQuotient_of_normalized hN hmodel.normalized_tendsto hnorm
  obtain ⟨hQ, htime⟩ := rh_timeLax_of_holomorphic_scaled_extension_limits
    (fun ξ hξ => hmodel.det_eq_one hξ) hH hHeq hzero hinfty
  constructor
  · rwa [hQ]
  · intro ξ hξ
    rw [hQ, ← htime ξ hξ]
    exact hparam ξ hξ

end
end PainleveOrthogonalSymplectic
