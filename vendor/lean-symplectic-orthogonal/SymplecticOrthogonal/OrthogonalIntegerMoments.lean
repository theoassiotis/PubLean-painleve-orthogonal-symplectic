module

public import SymplecticOrthogonal.HaarAngularMoments

/-! Corollary 1.10 at every nonnegative zeroth exponent. -/

open Filter MeasureTheory InverseWishart
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The exact torus asymptotic with integer derivative exponents and
nonnegative zeroth exponent, including the purely angular zeroth moment. -/
theorem tendsto_so_torusAngularIntegerMoment_of_pure {m : ℕ} (h₀ : ℝ) (h : Fin m → ℕ)
    (hh₀ : 0 ≤ h₀) {ν : ProbabilityMeasure Omega}
    (hν : IsBesselLaw (h₀ + (∑ i, (h i : ℝ)) - 1 / 2) ν)
    (hpure : let s := h₀ + ∑ i, (h i : ℝ)
      Tendsto (fun N : ℕ => (∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ)
        ∂eigenangleLaw N (fun _ => 1)) / (N : ℝ) ^ (s * (s - 1) / 2))
        atTop (𝓝 (soBarnesConstant s))) :
    let s := h₀ + ∑ i, (h i : ℝ)
    let hR := fun i => (h i : ℝ)
    Integrable (derivativeLimitMoment hR) ν.toMeasure ∧
      Tendsto (fun N : ℕ => (∫ φ, torusAngularJointIntegrand h₀ hR φ
        ∂eigenangleLaw N (fun _ => 1)) / (N : ℝ) ^ (s * (s - 1) / 2 + momentWeight hR))
        atTop (𝓝 (soBarnesConstant s * ∫ ω, derivativeLimitMoment hR ω ∂ν.toMeasure)) := by
  let H : ℕ := ∑ i, h i
  let s := h₀ + ∑ i, (h i : ℝ)
  let hR := fun i => (h i : ℝ)
  have hRh : (∑ i, hR i) = (H : ℝ) := by unfold hR H; push_cast; rfl
  have hs : 0 ≤ s := add_nonneg hh₀ (Finset.sum_nonneg fun i _ => Nat.cast_nonneg (h i))
  have ha' : -1 < s - 1 / 2 := by linarith
  change Integrable (derivativeLimitMoment hR) ν.toMeasure ∧
    Tendsto (fun N : ℕ => (∫ φ, torusAngularJointIntegrand h₀ hR φ
      ∂eigenangleLaw N (fun _ => 1)) / (N : ℝ) ^ (s * (s - 1) / 2 + momentWeight hR))
      atTop (𝓝 (soBarnesConstant s * ∫ ω, derivativeLimitMoment hR ω ∂ν.toMeasure))
  have hD :
      Integrable (derivativeLimitMoment hR) ν.toMeasure ∧
      Tendsto (fun N : ℕ => (∫ x, jacobiAngularDerivativeMoment hR x ∂jacobiLaw N (s - 1 / 2) (-1 / 2)) /
        (N : ℝ) ^ momentWeight hR) atTop (𝓝 (∫ ω, derivativeLimitMoment hR ω ∂ν.toMeasure)) := by
    by_cases hH : H = 0
    · have hz (i : Fin m) : hR i = 0 := by
        have hi : h i ≤ H :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (h j)) (Finset.mem_univ i)
        dsimp [hR]
        rw [hH] at hi
        rw [Nat.le_zero.mp hi, Nat.cast_zero]
      have hD₀ (ω : Omega) : derivativeLimitMoment hR ω = 1 := by
        simp [derivativeLimitMoment, hz]
      have hJD (N : ℕ) (x : Fin N → ℝ) : jacobiAngularDerivativeMoment hR x = 1 := by
        simp [jacobiAngularDerivativeMoment, hz]
      have hW : momentWeight hR = 0 := by simp [momentWeight, hz]
      have (N : ℕ) : IsProbabilityMeasure (jacobiLaw N (s - 1 / 2) (-1 / 2)) :=
        jacobi_isProbability N _ _ ha' (by norm_num)
      simp only [hD₀, hJD, hW, Real.rpow_zero, div_one, integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      exact ⟨(integrable_const 1).congr (ae_of_all _ fun ω => (hD₀ ω).symm), tendsto_const_nhds⟩
    · have hH₁ : 1 ≤ (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH
      have ha : 0 < s - 1 / 2 := by
        change 0 < h₀ + ∑ i, hR i - 1 / 2
        rw [hRh]
        linarith
      obtain ⟨p, hpL, hpU⟩ := exists_between (show (H : ℝ) < (s - 1 / 2) + 1 by
        change (H : ℝ) < (h₀ + ∑ i, hR i - 1 / 2) + 1
        rw [hRh]
        linarith)
      apply tendsto_jacobiAngularDerivativeMoment_of_real_order (s - 1 / 2) (-1 / 2)
        ha (by norm_num) hν hR (fun i => Nat.cast_nonneg (h i))
      exact ⟨p, hH₁.trans hpL.le, hRh.symm ▸ hpL, hpU⟩
  exact ⟨hD.1, tendsto_rankNormalized_product _ _ _ _ _ _ _
    (fun N => integral_so_torusAngularJointIntegrand (N := N) h₀ hR ha') hpure hD.2⟩

theorem corollary1_10_of_characteristicProducts
    (hTests : SOCharacteristicProductTests) (hBarnes : UnitaryPureBarnesLimit) : Corollary1_10 := by
  intro m h₀ h ν hh₀ hν
  have hs : 0 ≤ h₀ + ∑ i, (h i : ℝ) :=
    add_nonneg hh₀ (Finset.sum_nonneg fun i _ => Nat.cast_nonneg (h i))
  obtain ⟨hI, hL⟩ := tendsto_so_torusAngularIntegerMoment_of_pure h₀ h hh₀ hν
    (tendsto_soTorusPureMoment_of_unitaryBarnes hBarnes hs)
  refine ⟨hI, ?_⟩
  simp_rw [soJointMoment_eq_torus_of_characteristicProducts hTests]
  exact hL

end SymplecticOrthogonal
