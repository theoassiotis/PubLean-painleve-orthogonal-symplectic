module

public import InverseWishart.FiniteKernelDraft
import all InverseWishart.UniformSmallParticles
import InverseWishart.CorrelationLimit
import InverseWishart.LaguerreCorrelation
import InverseWishart.LaguerreSmallArgument
import Batteries.Tactic.OpenPrivate

/-! The native finite reciprocal row uses the scale `2 / N`. After reversing an
increasing Laguerre row, its coordinates are `2 / (N * y)`. The small-argument
Laguerre wave estimate bounds the maximum at every admissible shape. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open InverseWishart InverseWishart.Draft

open private laguerreWavefunction_sq summands_laguerreKernel_diagonal
  from InverseWishart.UniformSmallParticles

private theorem laguerre_rankPowerSum_le {a : ℝ} (ha : -1 < a) (N : ℕ) :
    (∑ n ∈ (Finset.range N).erase 0, (n : ℝ) ^ a) ≤
      (N : ℝ) ^ (a + 1) / (min a 0 + 1) := by
  have hn (n : ℕ) (hn : n ∈ (Finset.range N).erase 0) : 0 < n ∧ n ≤ N :=
    ⟨Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1,
      (Finset.mem_range.mp (Finset.mem_erase.mp hn).2).le⟩
  by_cases ha' : a ≤ 0
  · rw [min_eq_left ha']
    exact sum_rpow_le_of_mem_interval ha ha' _ N hn
  · rw [min_eq_right (le_of_not_ge ha'), zero_add, div_one]
    calc
      _ ≤ ∑ _ ∈ (Finset.range N).erase 0, (N : ℝ) ^ a :=
        Finset.sum_le_sum fun n h =>
          Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast (hn n h).2) (le_of_not_ge ha')
      _ ≤ ∑ _ ∈ Finset.range N, (N : ℝ) ^ a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ = (N : ℝ) ^ (a + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Real.rpow_add_of_nonneg (Nat.cast_nonneg N) (le_of_not_ge ha') zero_le_one,
          Real.rpow_one, mul_comm]

/-- The one-point density in the native reciprocal coordinates `2 / (N * y)`
has an integrable upper tail uniformly in the finite rank. -/
theorem scaledInverseLaguerreKernel_tail_bound (a : ℝ) (ha : -1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ (x : Positive), 2 ≤ x.val →
      scaledInverseLaguerreKernel a N x x ≤ C * x.val ^ (-a - 2) := by
  obtain ⟨B, hB, hsmall⟩ := laguerreWavefunction_smallArgument_bound a ha
  let D := (Real.Gamma (a + 1))⁻¹
  let M := (min a 0 + 1)⁻¹
  have hΓ : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hD : 0 < D := inv_pos.mpr hΓ
  have hM : 0 < M := inv_pos.mpr (by linarith [lt_min ha (show (-1 : ℝ) < 0 by norm_num)])
  let C := D + B * M
  have hC : 0 < C := add_pos hD (mul_pos hB hM)
  refine ⟨2 * C * (2 : ℝ) ^ a, mul_pos (mul_pos (by norm_num) hC) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro N hN x hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let c := 2 / (N : ℝ)
  have hc : 0 < c := div_pos (by norm_num) hN'
  let y := reciprocalPositive hc x
  have hyN : y.val * (N : ℝ) = 2 / x.val := by
    change (2 / (N : ℝ) / x.val) * (N : ℝ) = _
    field_simp [hN'.ne', x.property.ne']
  have hzero : laguerreWavefunction a 0 y ^ 2 ≤ D * y.val ^ a := by
    rw [laguerreWavefunction_sq a ha]
    have he : laguerreWavefunctionSq a 0 y.val =
        (y.val ^ a * Real.exp (-y.val)) / Real.Gamma (a + 1) := by
      simp [laguerreWavefunctionSq, laguerreNormSq, laguerreWeight, monicLaguerre, hΓ.ne']
    rw [he]
    calc
      _ ≤ y.val ^ a / Real.Gamma (a + 1) :=
        div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (Real.rpow_nonneg y.property.le _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr y.property.le))) hΓ.le
      _ = _ := by rw [div_eq_mul_inv, mul_comm]
  have hbound (i : ℕ) (hi : i ∈ (Finset.range N).erase 0) :
      laguerreWavefunction a i y ^ 2 ≤ B * y.val ^ a * (i : ℝ) ^ a := by
    have hi' := Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1
    have hiR : (0 : ℝ) < i := by exact_mod_cast hi'
    have hiN : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
    have hyi : y.val * (i : ℝ) ≤ 2 / x.val := by
      rw [← hyN]
      exact mul_le_mul_of_nonneg_left hiN y.property.le
    have hcut : y.val ≤ (i : ℝ)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hiR).mpr (hyi.trans ((div_le_one x.property).mpr hx))
    rw [laguerreWavefunction_sq a ha]
    exact hsmall i hi' y.val y.property hcut
  have hsum : (∑ i ∈ (Finset.range N).erase 0, laguerreWavefunction a i y ^ 2) ≤
      B * y.val ^ a * ((N : ℝ) ^ (a + 1) * M) := by
    rw [show (N : ℝ) ^ (a + 1) * M = (N : ℝ) ^ (a + 1) / (min a 0 + 1) from rfl]
    calc
      _ ≤ ∑ i ∈ (Finset.range N).erase 0, B * y.val ^ a * (i : ℝ) ^ a :=
        Finset.sum_le_sum hbound
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (laguerre_rankPowerSum_le ha N)
          (mul_nonneg hB.le (Real.rpow_nonneg y.property.le _))
  have hNpow : 1 ≤ (N : ℝ) ^ (a + 1) := Real.one_le_rpow hN₁ (by linarith)
  have hK : laguerreKernel a N y y ≤ C * y.val ^ a * (N : ℝ) ^ (a + 1) := by
    rw [summands_laguerreKernel_diagonal a ha hN]
    calc
      _ ≤ (D * y.val ^ a) * (N : ℝ) ^ (a + 1) +
          B * y.val ^ a * ((N : ℝ) ^ (a + 1) * M) :=
        add_le_add (hzero.trans (le_mul_of_one_le_right
          (mul_nonneg hD.le (Real.rpow_nonneg y.property.le _)) hNpow)) hsum
      _ = _ := by dsimp [C]; ring
  rw [scaledKernel_eq_reciprocal a hN hc rfl]
  change c / (x.val * x.val) * laguerreKernel a N y y ≤ _
  calc
    _ ≤ c / (x.val * x.val) * (C * y.val ^ a * (N : ℝ) ^ (a + 1)) :=
      mul_le_mul_of_nonneg_left hK (div_nonneg hc.le (mul_nonneg x.property.le x.property.le))
    _ = 2 * C * (y.val * (N : ℝ)) ^ a / (x.val * x.val) := by
      rw [Real.rpow_add hN', Real.rpow_one, Real.mul_rpow y.property.le hN'.le]
      dsimp [c]
      field_simp [hN'.ne', x.property.ne']
    _ = _ := by
      rw [hyN, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) x.property.le,
        show -a - 2 = -(a + 2) by ring, Real.rpow_neg x.property.le,
        Real.rpow_add x.property, show x.val ^ (2 : ℝ) = x.val * x.val by
          simpa only [Nat.cast_ofNat, pow_two] using (Real.rpow_natCast x.val 2)]
      field_simp [x.property.ne', (Real.rpow_pos_of_pos x.property a).ne']

/-- The probability of a point above `R` in the reciprocal coordinates
`2 / (N * y)` is bounded by a rank-independent multiple of `R ^ (-(a + 1))`. -/
theorem scaledFiniteEigenvalueLaw_maximum_tail_bound (a : ℝ) (ha : -1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ R : ℝ, 2 ≤ R →
      (scaledFiniteEigenvalueLaw a N).real {x | ∃ i, R < x i} ≤ C * R ^ (-(a + 1)) := by
  classical
  obtain ⟨B, hB, hkernel⟩ := scaledInverseLaguerreKernel_tail_bound a ha
  have ha1 : 0 < a + 1 := by linarith
  refine ⟨B / (a + 1), div_pos hB ha1, ?_⟩
  intro N hN R hR
  have hR' : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let μ := scaledFiniteEigenvalueLaw a N
  let E : Set (Fin N → ℝ) := {x | ∃ i, R < x i}
  let S : Set Positive := Subtype.val ⁻¹' Ioi R
  have hE : MeasurableSet E := by
    have hEq : E = ⋃ i : Fin N, {x | R < x i} := by
      ext x
      simp [E]
    rw [hEq]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hS : MeasurableSet S := measurableSet_Ioi.preimage measurable_subtype_coe
  let φ : (Fin 1 → Positive) → ℝ :=
    ((fun x : Fin 1 → Positive => x 0) ⁻¹' S).indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator (hS.preimage (measurable_pi_apply 0))
  have hφB (x : Fin 1 → Positive) : ‖φ x‖ ≤ 1 := by
    by_cases hx : x 0 ∈ S <;> simp [φ, hx]
  let F : (Fin N → ℝ) → ℝ := finiteFactorialTest φ
  have hF := finiteInverseLaguerreCorrelation_bounded a ha hN φ hφ hφB
  have htest (x : Fin N → ℝ) (labels : Fin 1 ↪ Fin N) :
      (if h : ∀ j, 0 < x (labels j) then φ (fun j => ⟨x (labels j), h j⟩) else 0) =
        if R < x (labels 0) then 1 else 0 := by
    by_cases hr : R < x (labels 0)
    · have hp : ∀ j, 0 < x (labels j) := fun j => by
        rw [Subsingleton.elim j (0 : Fin 1)]
        exact hR'.trans hr
      rw [dite_eq_left hp, ite_eq_left hr]
      simp [φ, S, hr]
    · by_cases hp : ∀ j, 0 < x (labels j)
      · rw [dite_eq_left hp, ite_eq_right hr]
        simp [φ, S, hr]
      · rw [dite_eq_right hp, ite_eq_right hr]
  have hFeq (x : Fin N → ℝ) :
      F x = ∑ labels : Fin 1 ↪ Fin N, if R < x (labels 0) then 1 else 0 := by
    simp only [F, finiteFactorialTest, htest]
  have hFnonneg (x : Fin N → ℝ) : 0 ≤ F x := by
    rw [hFeq]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  let I := E.indicator (fun _ => (1 : ℝ))
  have hI : ∀ x, I x ≤ F x := by
    intro x
    by_cases hx : x ∈ E
    · rw [show I x = 1 from indicator_of_mem hx _, hFeq]
      obtain ⟨i, hi⟩ := hx
      let e := Equiv.uniqueEmbeddingEquivResult (α := Fin 1) (β := Fin N)
      let labels := e.symm i
      have hl : labels 0 = i := e.apply_symm_apply i
      have h₀ : (if R < x (labels 0) then (1 : ℝ) else 0) = 1 :=
        ite_eq_left (hl ▸ hi)
      exact h₀.ge.trans (Finset.single_le_sum
        (f := fun e => if R < x (e 0) then (1 : ℝ) else 0)
        (fun _ _ => by positivity) (Finset.mem_univ labels))
    · rw [show I x = 0 from indicator_of_notMem hx _]
      exact hFnonneg x
  have hIi : Integrable I μ := hF.1.mono' (measurable_const.indicator hE).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
      exact hI x)
  let G : Positive → ℝ := S.indicator (fun y => scaledInverseLaguerreKernel a N y y)
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Positive)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin 1 => positiveLebesgue) positiveLebesgue :=
    measurePreserving_piUnique _
  have hG : correlationTest (scaledInverseLaguerreKernel a N) φ = G ∘ e := by
    funext x
    unfold correlationTest
    rw [Matrix.det_fin_one]
    by_cases hx : x 0 ∈ S <;> simp [φ, G, hx, e]
  have hGi : IntegrableOn (fun x => scaledInverseLaguerreKernel a N x x) S positiveLebesgue := by
    apply (integrable_indicator_iff hS).mp
    exact (he.integrable_comp_emb e.measurableEmbedding).mp (hG ▸ hF.2.1)
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  have hmap : (positiveLebesgue.restrict S).map Subtype.val = volume.restrict (Ioi R) := by
    change (positiveLebesgue.restrict (Subtype.val ⁻¹' Ioi R)).map Subtype.val = _
    rw [← hm.restrict_map, positiveLebesgue_map_coe, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hR'.le)]
  let g (x : ℝ) : ℝ := B * x ^ (-a - 2)
  have hrpow : -a - 2 < -1 := by linarith
  have hg : Integrable (g ∘ (Subtype.val : Positive → ℝ)) (positiveLebesgue.restrict S) := by
    rw [← hm.integrable_map_iff, hmap]
    exact (integrableOn_Ioi_rpow_of_lt hrpow hR').const_mul B
  calc
    μ.real E = ∫ x, I x ∂μ := by
      rw [show I = E.indicator (fun _ => 1) from rfl, integral_indicator hE, setIntegral_const,
        smul_eq_mul, mul_one]
    _ ≤ ∫ x, F x ∂μ := integral_mono hIi hF.1 hI
    _ = ∫ y, G y ∂positiveLebesgue := by
      rw [hF.2.2, hG]
      exact he.integral_comp' G
    _ = ∫ y in S, scaledInverseLaguerreKernel a N y y ∂positiveLebesgue := integral_indicator hS
    _ ≤ ∫ y in S, g y.val ∂positiveLebesgue := by
      apply integral_mono_ae hGi hg
      filter_upwards [ae_restrict_mem hS] with y hy
      exact hkernel hN y (hR.trans hy.le)
    _ = _ := by
      rw [← hm.integral_map, hmap, show g = (fun x => B * x ^ (-a - 2)) from rfl,
        integral_const_mul, integral_Ioi_rpow_of_lt hrpow hR',
        show -a - 2 + 1 = -(a + 1) by ring]
      field_simp [ha1.ne']

end SymplecticOrthogonal
