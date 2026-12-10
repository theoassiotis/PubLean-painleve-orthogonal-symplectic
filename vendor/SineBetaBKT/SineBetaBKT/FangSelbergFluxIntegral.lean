module

public import SineBetaBKT.FangSelbergFluxSection
public import SineBetaBKT.FangSelbergFluxBounds
public import SineBetaBKT.FangSelbergFubini

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Fang
open Selberg

lemma integral_norm_coordinateDivergenceKernel_update_eq {m : ℕ} (r : ℕ)
    (i : Fin (2*m)) (u : EvenCoordinates m) (x : ℝ)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    (∫ t : ℝ, ‖coordinateDivergenceKernel m r x i (Function.update u i t)‖) =
      ‖(omittedElementary (r-1) (fun j => u j-1/2) i : ℂ) *
        (sectionCoefficient m i u : ℂ)‖ *
        ∫ t in (0 : ℝ)..1, ‖coordinateFluxDeriv (Finset.univ.erase i) m u (x : ℂ) t‖ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo (0 : ℝ) 1) (fun t ht => by
      rw [coordinateDivergenceKernel_update_eq_zero_of_notMem r i u x t ht, norm_zero])]
  have he : (fun t => ‖coordinateDivergenceKernel m r x i (Function.update u i t)‖) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] (fun t =>
      ‖(omittedElementary (r-1) (fun j => u j-1/2) i : ℂ) *
        (sectionCoefficient m i u : ℂ)‖ *
      ‖coordinateFluxDeriv (Finset.univ.erase i) m u (x : ℂ) t‖) := by
    filter_upwards [coordinateDivergenceKernel_update_ae_eq r i u x hu] with t ht
    rw [ht, sourceCoordinateFluxDeriv, ← mul_assoc, norm_mul]
  rw [integral_congr_ae he, integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma fluxDerivativeL1Bound_nonneg (m : ℕ) (x : ℝ) (n : ℕ) :
    0 ≤ |x| + (1/(m : ℝ))*(∫ t in (0 : ℝ)..1, betaFactor m t) + 2*(n : ℝ) := by
  have hb : 0 ≤ ∫ t in (0 : ℝ)..1, betaFactor m t := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    exact Real.rpow_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) _
  positivity

lemma integral_norm_coordinateDivergenceKernel_update_le {m : ℕ} (hm : 0 < m)
    (r : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) (x : ℝ)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    (∫ t : ℝ, ‖coordinateDivergenceKernel m r x i (Function.update u i t)‖) ≤
      ((((Finset.univ.erase i).powersetCard (r-1)).card : ℝ) *
        (|x|+(1/(m : ℝ))*(∫ t in (0 : ℝ)..1, betaFactor m t)+
          2*((Finset.univ.erase i).card : ℝ))) * sectionBetaCoefficient m i u := by
  rw [integral_norm_coordinateDivergenceKernel_update_eq r i u x hu]
  have hv : ∀ j ∈ Finset.univ.erase i, u j ∈ Icc (0 : ℝ) 1 :=
    fun j hj => ⟨(hu j (Finset.mem_erase.mp hj).1).1.le,
      (hu j (Finset.mem_erase.mp hj).1).2.le⟩
  calc
    _ ≤ ‖(omittedElementary (r-1) (fun j => u j-1/2) i : ℂ) *
        (sectionCoefficient m i u : ℂ)‖ *
      (|x|+(1/(m : ℝ))*(∫ t in (0 : ℝ)..1, betaFactor m t)+
        2*((Finset.univ.erase i).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (integral_norm_coordinateFluxDeriv_le _ hm u x hv) (norm_nonneg _)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right
        (norm_omitted_mul_sectionCoefficient_le (r-1) i u hu)
        (fluxDerivativeL1Bound_nonneg m x (Finset.univ.erase i).card)
      convert hh using 1
      ring

lemma prod_erase_insertNth {n : ℕ} (i : Fin (n+1)) (v : Fin n → ℝ)
    (a : ℝ) (f : ℝ → ℝ) :
    (∏ j ∈ Finset.univ.erase i, f ((Fin.insertNth i a v : Fin (n+1) → ℝ) j)) = ∏ j, f (v j) := by
  have hs : Finset.univ.erase i = Finset.univ.image i.succAbove := by ext j; simp
  rw [hs, Finset.prod_image]
  · simp only [Fin.insertNth_apply_succAbove]
  · intro j hj k hk he
    exact Fin.succAbove_right_injective he

lemma insertNth_other_mem_of_mem_unitCube {n : ℕ} (i : Fin (n+1))
    (v : Fin n → ℝ) (a : ℝ) (hv : v ∈ unitCube n) :
    ∀ j, j ≠ i → (Fin.insertNth i a v : Fin (n+1) → ℝ) j ∈ Ioo (0 : ℝ) 1 := by
  intro j hji
  have hj : j ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; simpa using hji
  obtain ⟨k, rfl⟩ := hj
  simpa only [Fin.insertNth_apply_succAbove] using (mem_unitCube v).mp hv k

lemma not_insertNth_other_mem_of_notMem_unitCube {n : ℕ} (i : Fin (n+1))
    (v : Fin n → ℝ) (a : ℝ) (hv : v ∉ unitCube n) :
    ¬ ∀ j, j ≠ i → (Fin.insertNth i a v : Fin (n+1) → ℝ) j ∈ Ioo (0 : ℝ) 1 := by
  intro hu
  apply hv
  apply (mem_unitCube v).mpr
  intro k
  simpa only [Fin.insertNth_apply_succAbove] using hu (i.succAbove k) (Fin.succAbove_ne i k)

/-- A rank-independent update-section criterion avoids dimension casts in
applications where the rank is an arithmetic expression such as `2*m`. -/
theorem integrable_of_update_sections_beta_bound {n m : ℕ} (hm : 0 < m)
    (i : Fin n) (F : (Fin n → ℝ) → ℂ) (hF : Measurable F) (B : ℝ) (_hB : 0 ≤ B)
    (hsec : ∀ u, Integrable (fun t : ℝ => F (Function.update u i t)))
    (hbound : ∀ u, (∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) →
      (∫ t : ℝ, ‖F (Function.update u i t)‖) ≤ B * ∏ j ∈ Finset.univ.erase i, betaFactor m (u j))
    (hbad : ∀ u, (¬ ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) →
      ∀ t : ℝ, F (Function.update u i t) = 0) : Integrable F := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply integrable_of_insertNth_sections i F hF
    · intro v
      simpa only [Fin.update_insertNth] using hsec (Fin.insertNth i 0 v)
    · have hmajor : Integrable ((unitCube n).indicator
          (fun v : Fin n → ℝ => B * ∏ j, betaFactor m (v j))) := by
        apply (integrable_indicator_iff (measurableSet_unitCube n)).mpr
        exact (integrableOn_betaProduct_rank hm n).const_mul B
      have hjoint : StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
          ‖F (Fin.insertNth i p.1 p.2)‖) :=
        (hF.comp (measurePreserving_insertNth i).measurable).norm.stronglyMeasurable
      apply hmajor.mono' hjoint.integral_prod_left'.aestronglyMeasurable
      apply Eventually.of_forall
      intro v
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      by_cases hv : v ∈ unitCube n
      · rw [indicator_of_mem hv]
        have hh := hbound (Fin.insertNth i 0 v) (insertNth_other_mem_of_mem_unitCube i v 0 hv)
        simpa only [Fin.update_insertNth, prod_erase_insertNth] using hh
      · rw [indicator_of_notMem hv]
        have hh := hbad (Fin.insertNth i 0 v)
          (not_insertNth_other_mem_of_notMem_unitCube i v 0 hv)
        simp only [Fin.update_insertNth] at hh
        simp_rw [hh, norm_zero]
        simp

theorem integral_eq_zero_of_update_sections {n : ℕ} (i : Fin n)
    (F : (Fin n → ℝ) → ℂ) (hF : Integrable F)
    (hzero : ∀ u, (∫ t : ℝ, F (Function.update u i t)) = 0) :
    (∫ u, F u) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply integral_eq_zero_of_insertNth_sections i F hF
    intro v
    simpa only [Fin.update_insertNth] using hzero (Fin.insertNth i 0 v)

lemma measurable_coordinateDivergenceKernel (m r : ℕ) (x : ℝ) (i : Fin (2*m)) :
    Measurable (coordinateDivergenceKernel m r x i) := by
  have hW := measurable_evenWeight m
  have hE : Measurable (fun u : EvenCoordinates m =>
      omittedElementary (r-1) (fun j => u j-1/2) i) := by
    unfold omittedElementary elementaryOn
    fun_prop
  unfold coordinateDivergenceKernel
  fun_prop

/-- Each actual coordinate divergence of the singular Selberg density is
absolutely integrable on the full product space. -/
theorem integrable_coordinateDivergenceKernel {m : ℕ} (hm : 0 < m)
    (r : ℕ) (x : ℝ) (i : Fin (2*m)) :
    Integrable (coordinateDivergenceKernel m r x i) (productVolume m) := by
  let B : ℝ := (((Finset.univ.erase i).powersetCard (r-1)).card : ℝ) *
    (|x|+(1/(m : ℝ))*(∫ t in (0 : ℝ)..1, betaFactor m t)+
      2*((Finset.univ.erase i).card : ℝ))
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (fluxDerivativeL1Bound_nonneg m x _)
  have hh := integrable_of_update_sections_beta_bound hm i
    (coordinateDivergenceKernel m r x i) (measurable_coordinateDivergenceKernel m r x i) B hB
    (fun u => integrable_coordinateDivergenceKernel_update_all hm r i u x)
    (fun u hu => by simpa only [B, sectionBetaCoefficient] using
      integral_norm_coordinateDivergenceKernel_update_le hm r i u x hu)
    (fun u hu t => coordinateDivergenceKernel_update_eq_zero_of_bad_other r i u x hu t)
  simpa only [productVolume, ← volume_pi] using hh

/-- Coordinate integration by parts for the actual full Selberg integral,
with all endpoint and collision singularities justified by L1 bounds. -/
theorem integral_coordinateDivergenceKernel_eq_zero {m : ℕ} (hm : 0 < m)
    (r : ℕ) (x : ℝ) (i : Fin (2*m)) :
    (∫ u, coordinateDivergenceKernel m r x i u ∂productVolume m) = 0 := by
  have hi : Integrable (coordinateDivergenceKernel m r x i) := by
    simpa only [productVolume, ← volume_pi] using integrable_coordinateDivergenceKernel hm r x i
  have hh := integral_eq_zero_of_update_sections i (coordinateDivergenceKernel m r x i) hi
    (fun u => integral_coordinateDivergenceKernel_update_eq_zero_all hm r i u x)
  simpa only [productVolume, ← volume_pi] using hh

end SineBetaBKT.Fang
