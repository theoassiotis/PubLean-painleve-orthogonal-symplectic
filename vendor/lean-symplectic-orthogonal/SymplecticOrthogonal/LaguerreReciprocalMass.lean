module

public import SymplecticOrthogonal.LaguerreReciprocalMaximum
import InverseWishart.CorrelationLimit
import InverseWishart.LaguerreCorrelation
import InverseWishart.LaguerreFixedWindow
import InverseWishart.LaguerreHardEdge
import InverseWishart.UniformSmallParticles

/-! Tightness of the total finite native reciprocal mass. The weight on the
small native points is controlled by the Laguerre wave estimates. The
remaining bounded window is controlled by the hard-edge kernel limit. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open InverseWishart InverseWishart.Draft

private theorem scaledFiniteEigenvalueLaw_isFinite (a : ℝ) (ha : -1 < a)
    {N : ℕ} (hN : 0 < N) : IsFiniteMeasure (scaledFiniteEigenvalueLaw a N) := by
  let φ : (Fin 0 → Positive) → ℝ := fun _ => 1
  have h := (finiteInverseLaguerreCorrelation_bounded a ha hN φ measurable_const (B := 1)
    (fun _ => by simp [φ])).1
  have he : (finiteFactorialTest (N := N) φ) = (fun _ => (1 : ℝ)) := by
    ext x
    simp [finiteFactorialTest, φ]
  rw [he] at h
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h

private def cutMass (R : ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ j, if 0 < x j ∧ x j ≤ R then x j else 0

private def cutDensity (a R : ℝ) (N : ℕ) (x : Positive) : ℝ :=
  ({y : Positive | y.val ≤ R} : Set Positive).indicator
    (fun y => y.val * scaledInverseLaguerreKernel a N y y) x

private theorem cutMass_integral (a R : ℝ) (ha : -1 < a) (hR : 0 ≤ R)
    {N : ℕ} (hN : 0 < N) :
    Integrable (cutMass R) (scaledFiniteEigenvalueLaw a N) ∧
    Integrable (cutDensity a R N) positiveLebesgue ∧
    (∫ x, cutMass R x ∂scaledFiniteEigenvalueLaw a N) =
      ∫ x, cutDensity a R N x ∂positiveLebesgue := by
  classical
  let S : Set Positive := {x | x.val ≤ R}
  have hS : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  let φ : (Fin 1 → Positive) → ℝ :=
    ((fun x : Fin 1 → Positive => x 0) ⁻¹' S).indicator (fun x => (x 0).val)
  have hφ : Measurable φ :=
    (measurable_subtype_coe.comp (measurable_pi_apply 0)).indicator (hS.preimage (measurable_pi_apply 0))
  have hφB (x : Fin 1 → Positive) : ‖φ x‖ ≤ R := by
    by_cases hx : (x 0).val ≤ R
    · simp [φ, S, hx, abs_of_pos (x 0).property]
    · simpa [φ, S, hx] using hR
  obtain ⟨hi, hj, heq⟩ := finiteInverseLaguerreCorrelation_bounded a ha hN φ hφ hφB
  have hF : finiteFactorialTest (N := N) φ = cutMass R := by
    funext x
    have htest (labels : Fin 1 ↪ Fin N) :
        (if h : ∀ j, 0 < x (labels j) then φ (fun j => ⟨x (labels j), h j⟩) else 0) =
          if 0 < x (labels 0) ∧ x (labels 0) ≤ R then x (labels 0) else 0 := by
      by_cases hp : 0 < x (labels 0)
      · have hp' : ∀ j, 0 < x (labels j) := fun j =>
          Subsingleton.elim (0 : Fin 1) j ▸ hp
        rw [dite_eq_left hp']
        by_cases h : x (labels 0) ≤ R <;> simp [φ, S, hp, h]
      · have hp' : ¬∀ j, 0 < x (labels j) := fun h => hp (h 0)
        rw [dite_eq_right hp']
        simp [hp]
    simp only [finiteFactorialTest, cutMass, htest]
    exact Equiv.sum_comp (Equiv.uniqueEmbeddingEquivResult (α := Fin 1) (β := Fin N))
      (fun j => if 0 < x j ∧ x j ≤ R then x j else 0)
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Positive)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin 1 => positiveLebesgue) positiveLebesgue :=
    measurePreserving_piUnique _
  have hG : correlationTest (scaledInverseLaguerreKernel a N) φ = cutDensity a R N ∘ e := by
    funext x
    unfold correlationTest
    rw [Matrix.det_fin_one]
    by_cases hx : (x 0).val ≤ R <;> simp [φ, cutDensity, S, hx, e]
  rw [hF] at hi heq
  rw [hG] at hj heq
  exact ⟨hi, (he.integrable_comp_emb e.measurableEmbedding).mp hj, heq.trans (he.integral_comp' _)⟩

private theorem cutMass_expectation_uniform (a R : ℝ) (ha : -1 < a) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {N : ℕ}, 0 < N →
      (∫ x, cutMass R x ∂scaledFiniteEigenvalueLaw a N) ≤ D := by
  obtain ⟨d, hd, hdB⟩ := uniformSmallParticles_of_wavefunctionBounds
    (laguerreWavefunctionBounds_of_intermediate laguerreIntermediateWavefunctionBounds)
    a ha 1 zero_lt_one
  let S : Set Positive := Subtype.val ⁻¹' Icc d R
  have hS : IsCompact S :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc (by
      intro x hx
      exact ⟨⟨x, hd.trans_le hx.1⟩, rfl⟩)
  have hSfin : positiveLebesgue S < ∞ := by
    rw [positiveLebesgue, (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
    exact (hS.image continuous_subtype_val).measure_lt_top
  obtain ⟨B, hB, hBound⟩ := scaledKernel_boundedOnCompact_of_limit
    (inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit) a ha (hS.prod hS)
  let D₀ := 1 + positiveLebesgue.real S * (R * B)
  have hEv : ∀ᶠ N in atTop, 0 < N →
      (∫ x, cutDensity a R N x ∂positiveLebesgue) ≤ D₀ := by
    filter_upwards [hBound] with N hN hNp
    obtain ⟨hsmallI, hsmallB⟩ := hdB N hNp
    let p : Positive → ℝ := fun x => x.val * scaledInverseLaguerreKernel a N x x
    let T : Set Positive := {x | x.val < d}
    have hT : MeasurableSet T := measurableSet_lt measurable_subtype_coe measurable_const
    have hp (x : Positive) : 0 ≤ p x := by
      have h := scaledInverseLaguerreKernelDet_nonneg a ha hNp (fun _ : Fin 1 => x)
      exact mul_nonneg x.property.le (by simpa [kernelDet, Matrix.det_fin_one] using h)
    have hSI : Integrable (S.indicator (fun _ => R * B)) positiveLebesgue :=
      (integrableOn_const hSfin.ne).integrable_indicator hS.isClosed.measurableSet
    have hTI : Integrable (T.indicator p) positiveLebesgue := hsmallI.integrable_indicator hT
    have hF (x : Positive) :
        cutDensity a R N x ≤ T.indicator p x + S.indicator (fun _ => R * B) x := by
      by_cases hx : x.val ≤ R
      · rw [cutDensity, indicator_of_mem (show x ∈ {y : Positive | y.val ≤ R} from hx)]
        by_cases hxd : x.val < d
        · rw [indicator_of_mem (show x ∈ T from hxd)]
          exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => mul_nonneg hR hB.le) _)
        · have hmem : x ∈ S := ⟨le_of_not_gt hxd, hx⟩
          rw [indicator_of_notMem (show x ∉ T from hxd), indicator_of_mem hmem, zero_add]
          exact mul_le_mul hx ((le_abs_self _).trans (hN (x, x) ⟨hmem, hmem⟩))
            (by
              have h := scaledInverseLaguerreKernelDet_nonneg a ha hNp (fun _ : Fin 1 => x)
              simpa [kernelDet, Matrix.det_fin_one] using h) hR
      · rw [cutDensity, indicator_of_notMem (show x ∉ {y : Positive | y.val ≤ R} from hx)]
        exact add_nonneg (indicator_nonneg (fun x _ => hp x) _)
          (indicator_nonneg (fun _ _ => mul_nonneg hR hB.le) _)
    refine (integral_mono (cutMass_integral a R ha hR hNp).2.1 (hTI.add hSI) hF).trans ?_
    change (∫ x, T.indicator p x + S.indicator (fun _ => R * B) x ∂positiveLebesgue) ≤ D₀
    rw [integral_add hTI hSI, integral_indicator hT,
      integral_indicator_const (R * B) hS.isClosed.measurableSet, smul_eq_mul]
    exact add_le_add hsmallB.le le_rfl
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv
  let D := max 0 D₀ + ∑ j ∈ Finset.range N₀, |∫ x, cutDensity a R j x ∂positiveLebesgue|
  refine ⟨D, add_nonneg (le_max_left ..) (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro N hN
  rw [(cutMass_integral a R ha hR hN).2.2]
  by_cases hn : N₀ ≤ N
  · exact (hN₀ N hn hN).trans ((le_max_right _ _).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  · dsimp only [D]
    exact (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun j => |∫ x, cutDensity a R j x ∂positiveLebesgue|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (lt_of_not_ge hn))).trans
        (le_add_of_nonneg_left (le_max_left (0 : ℝ) D₀)))

/-- The positive-part total mass of the finite reciprocal row at scale `2 / N`
is uniformly tight throughout the admissible parameter range. -/
theorem scaledFiniteEigenvalueLaw_totalMass_tight (a : ℝ) (ha : -1 < a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {N : ℕ}, 0 < N →
      (scaledFiniteEigenvalueLaw a N).real {x | M ≤ ∑ j, max 0 (x j)} ≤ ε := by
  classical
  obtain ⟨C, hC, hmax⟩ := scaledFiniteEigenvalueLaw_maximum_tail_bound a ha
  have ha1 : 0 < a + 1 := by linarith
  have hlim : Tendsto (fun R : ℝ => C * R ^ (-(a + 1))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_atTop ha1).inv_tendsto_atTop.const_mul C)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Real.rpow_neg hR]
    rfl
  obtain ⟨R, hR, hεR⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (hlim.eventually_lt_const (show 0 < ε / 2 by positivity))).exists
  have hR' : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 2).trans hR
  obtain ⟨D, hD, hmean⟩ := cutMass_expectation_uniform a R ha hR'
  let M := 2 * (D + 1) / ε
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, fun {N} hN => ?_⟩
  let μ := scaledFiniteEigenvalueLaw a N
  let E : Set (Fin N → ℝ) := {x | ∃ i, R < x i}
  let F : Set (Fin N → ℝ) := {x | M ≤ cutMass R x}
  have : IsFiniteMeasure μ := scaledFiniteEigenvalueLaw_isFinite a ha hN
  have hsplit : {x : Fin N → ℝ | M ≤ ∑ j, max 0 (x j)} ⊆ E ∪ F := by
    intro x hx
    by_cases hEx : x ∈ E
    · exact Or.inl hEx
    · apply Or.inr
      have hle (i : Fin N) : x i ≤ R := le_of_not_gt fun hi => hEx ⟨i, hi⟩
      have he : cutMass R x = ∑ j, max 0 (x j) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : 0 < x j
        · simp [h, hle j, max_eq_right h.le]
        · simp [h, max_eq_left (le_of_not_gt h)]
      change M ≤ cutMass R x
      rwa [he]
  have hj : Integrable (cutMass R) μ := (cutMass_integral a R ha hR' hN).1
  have hn : ∀ x : Fin N → ℝ, 0 ≤ cutMass R x := by
    intro x
    apply Finset.sum_nonneg
    intro i _
    split
    · rename_i hi
      exact hi.1.le
    · rfl
  have hF : μ.real F ≤ ε / 2 := by
    have hMbound := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hj M).trans (hmean hN)
    apply le_of_mul_le_mul_left _ hM
    calc
      _ ≤ D := hMbound
      _ ≤ M * (ε / 2) := by
        dsimp [M]
        rw [show 2 * (D + 1) / ε * (ε / 2) = D + 1 by field_simp [hε.ne']]
        linarith
  calc
    _ ≤ μ.real (E ∪ F) := measureReal_mono hsplit
    _ ≤ μ.real E + μ.real F := measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ((hmax hN R hR).trans hεR.le) hF
    _ = ε := add_halves _

end SymplecticOrthogonal
