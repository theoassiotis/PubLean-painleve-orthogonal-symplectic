module

public import PainleveOrthogonalSymplectic.BesselKernelBounds
public import PainleveOrthogonalSymplectic.JacobiDiagonalBounds
public import SymplecticOrthogonal.BesselSupport
import all SymplecticOrthogonal.BesselQuarterMeasure
import all SymplecticOrthogonal.JacobiProductMomentBounds
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! First intensities and the truncation bounds of Section 5. -/

open MeasureTheory Set InverseWishart SymplecticOrthogonal
open scoped BigOperators Classical ENNReal

open private measurable_quarterBesselKernel from SymplecticOrthogonal.BesselQuarterMeasure
open private finiteFactorialTest_one_of_positive from SymplecticOrthogonal.JacobiProductMomentBounds

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem lintegral_positive_coe (f : ℝ → ℝ≥0∞) :
    (∫⁻ u : Positive, f u.val ∂positiveLebesgue) = ∫⁻ u in Ioi 0, f u := by
  rw [← positiveLebesgue_map_coe]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).lintegral_map f).symm

private theorem lintegral_positive_restrict_coe {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u : Positive in Subtype.val ⁻¹' s, f u.val ∂positiveLebesgue) =
      ∫⁻ u in s ∩ Ioi 0, f u := by
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  have hm : (positiveLebesgue.restrict (Subtype.val ⁻¹' s)).map Subtype.val =
      volume.restrict (s ∩ Ioi 0) := by
    rw [← he.restrict_map, positiveLebesgue_map_coe, Measure.restrict_restrict hs]
  rw [← hm, he.lintegral_map]

/-- The first-intensity identity for extended Borel weights on the quarter-scale Bessel row. -/
theorem lintegral_besselQuarter_ennreal_weight (a : ℝ) (ha : -1 < a)
    (ν : ProbabilityMeasure Omega) (hν : IsBesselLaw a ν)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, ∑' j : ℕ, g (besselPoint ω j) ∂ν.toMeasure) =
      ∫⁻ u : Positive, g u.val * ENNReal.ofReal (quarterBesselKernel a u u) ∂positiveLebesgue := by
  let φ : (Fin 1 → Positive) → ℝ≥0∞ := fun p => g (p 0).val
  have hEval : Measurable (fun p : Fin 1 → Positive => p 0) := measurable_pi_apply 0
  have hφ : Measurable φ := (hg.comp measurable_subtype_coe).comp hEval
  have hL := lintegral_quarterBessel_correlation_eq_labelTest ha ν hν 0 hφ
  have hleft :
      (∫⁻ ω, ∑' j : ℕ, g (besselPoint ω j) ∂ν.toMeasure) =
        ∫⁻ p, φ p ∂quarterBesselCorrelationMeasure a 1 := by
    rw [hL]
    apply lintegral_congr_ae
    filter_upwards [ae_alphaPlus_pos_of_isBesselLaw ha hν] with ω hω
    let e := Equiv.uniqueEmbeddingEquivResult (α := Fin 1) (β := ℕ)
    rw [← e.tsum_eq]
    apply tsum_congr
    intro labels
    rw [dite_eq_left (fun j => hω (labels j))]
    rfl
  rw [hleft, quarterBesselCorrelationMeasure]
  have hD : Measurable (fun p : Fin 1 → Positive =>
      ENNReal.ofReal (kernelDet (quarterBesselKernel a) p)) := by
    have hm := (measurable_quarterBesselKernel a ha).comp (hEval.prodMk hEval)
    simpa only [Function.comp_apply, kernelDet, Matrix.det_fin_one, Matrix.of_apply]
      using hm.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hφ]
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Positive)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin 1 => positiveLebesgue) positiveLebesgue :=
    measurePreserving_piUnique _
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  apply lintegral_congr
  intro p
  change ENNReal.ofReal (kernelDet (quarterBesselKernel a) p) * g (p 0).val =
    g (p 0).val * ENNReal.ofReal (quarterBesselKernel a (p 0) (p 0))
  rw [kernelDet, Matrix.det_fin_one, Matrix.of_apply, mul_comm]

/-- The first-intensity identity for nonnegative real Borel weights. -/
theorem lintegral_besselQuarter_weight (a : ℝ) (ha : -1 < a)
    (ν : ProbabilityMeasure Omega) (hν : IsBesselLaw a ν)
    (g : ℝ → ℝ) (hg : Measurable g) (hg₀ : ∀ u > (0 : ℝ), 0 ≤ g u) :
    (∫⁻ ω, ∑' j : ℕ, ENNReal.ofReal (g (besselPoint ω j)) ∂ν.toMeasure) =
      ∫⁻ u : Positive, ENNReal.ofReal (g u.val * quarterBesselKernel a u u) ∂positiveLebesgue := by
  rw [lintegral_besselQuarter_ennreal_weight a ha ν hν (fun u => ENNReal.ofReal (g u)) hg.ennreal_ofReal]
  exact lintegral_congr fun u => (ENNReal.ofReal_mul (hg₀ u.val u.property)).symm

/-- The scaled Jacobi diagonal at positions `N² x`, including its Jacobian. -/
def scaledJacobiDiag (N : ℕ) (a b u : ℝ) : ℝ :=
  jacobiKernel N a b (u / (N : ℝ) ^ 2) (u / (N : ℝ) ^ 2) / (N : ℝ) ^ 2

/-- The first-intensity identity for nonnegative Borel weights at the scale `N²`. -/
theorem lintegral_jacobiQuarter_weight (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) (hg : Measurable g) (hg₀ : ∀ u > (0 : ℝ), 0 ≤ g u) :
    (∫⁻ x, ∑ j, ENNReal.ofReal (g ((N : ℝ) ^ 2 * x j)) ∂jacobiLaw N a b) =
      ∫⁻ u in Ioo (0 : ℝ) ((N : ℝ) ^ 2), ENNReal.ofReal (g u * scaledJacobiDiag N a b u) := by
  let G (u : Positive) := g u.val
  have hG : Measurable G := hg.comp measurable_subtype_coe
  have hG₀ (u : Positive) : 0 ≤ G u := hg₀ _ u.property
  have h := (lintegral_scaledJacobi_onePoint a b ha hb hN G hG hG₀).symm
  have hfac :
      (∫⁻ x, ENNReal.ofReal (Draft.finiteFactorialTest (fun z : Fin 1 → Positive => G (z 0))
        (((N : ℝ) ^ 2) • x)) ∂jacobiLaw N a b) =
        ∫⁻ x, ∑ j, ENNReal.ofReal (g ((N : ℝ) ^ 2 * x j)) ∂jacobiLaw N a b := by
    apply lintegral_congr_ae
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    have hx₀ (j : Fin N) : 0 < (N : ℝ) ^ 2 * x j :=
      mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hN)) (hx.2 j)
    change ENNReal.ofReal (Draft.finiteFactorialTest (fun z : Fin 1 → Positive => G (z 0))
        (fun j => (N : ℝ) ^ 2 * x j)) = _
    rw [finiteFactorialTest_one_of_positive G _ hx₀]
    exact ENNReal.ofReal_sum_of_nonneg (fun j _ => hg₀ _ (hx₀ j))
  rw [hfac] at h
  rw [h]
  change (∫⁻ u : Positive in Subtype.val ⁻¹' Iio ((N : ℝ) ^ 2),
      ENNReal.ofReal (g u.val * scaledJacobiDiag N a b u.val) ∂positiveLebesgue) = _
  rw [lintegral_positive_restrict_coe measurableSet_Iio
    (fun u : ℝ => ENNReal.ofReal (g u * scaledJacobiDiag N a b u)), inter_comm]
  rfl

private def smallWeight (ε : ℝ) : ℝ → ℝ := (Iic ε).indicator (fun _ => 1)

private theorem measurable_smallWeight (ε : ℝ) : Measurable (smallWeight ε) :=
  measurable_const.indicator measurableSet_Iic

private theorem smallWeight_nonneg (ε u : ℝ) : 0 ≤ smallWeight ε u := by
  unfold smallWeight
  by_cases h : u ∈ Iic ε <;> simp [h]

private theorem lintegral_near_edge_le {a C ε : ℝ} (ha : -1 < a) (hC : 0 ≤ C)
    (hε : 0 < ε) {s : Set ℝ} (hs : s ⊆ Ioi 0) (K : ℝ → ℝ)
    (hK : ∀ u ∈ Ioc 0 ε, K u ≤ C * u ^ a) :
    (∫⁻ u in s, ENNReal.ofReal (smallWeight ε u * K u)) ≤
      ENNReal.ofReal ((C / (a + 1)) * ε ^ (a + 1)) := by
  have hsub : Iic ε ∩ s ⊆ Ioc 0 ε := fun _ h => ⟨hs h.2, h.1⟩
  have hindicator (u : ℝ) :
      ENNReal.ofReal (smallWeight ε u * K u) = (Iic ε).indicator (fun v => ENNReal.ofReal (K v)) u := by
    by_cases hu : u ∈ Iic ε <;> simp [smallWeight, hu]
  have hI : IntervalIntegrable (fun u : ℝ => C * u ^ a) volume 0 ε :=
    (intervalIntegral.intervalIntegrable_rpow' ha).const_mul C
  have hInt : IntegrableOn (fun u : ℝ => C * u ^ a) (Ioc 0 ε) := hI.1
  have hnn : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) ε), 0 ≤ C * u ^ a := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    exact mul_nonneg hC (Real.rpow_nonneg hu.1.le _)
  simp_rw [hindicator]
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  calc
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) ε, ENNReal.ofReal (K u) := lintegral_mono_set hsub
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) ε, ENNReal.ofReal (C * u ^ a) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      exact ENNReal.ofReal_le_ofReal (hK u hu)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn, ← intervalIntegral.integral_of_le hε.le,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl ha),
        Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]
      congr 1
      ring

/-- Diagonal kernel bounds in the coordinate convention of the inverse-sum convergence. -/
theorem quarterBesselDiagonalBounds (a : ℝ) (ha : -1 < a) :
    ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
      (∀ u : Positive, (u : ℝ) ≤ 1 / 4 → quarterBesselKernel a u u ≤ C₀ * (u : ℝ) ^ a) ∧
      (∀ u : Positive, 1 ≤ (u : ℝ) → quarterBesselKernel a u u ≤ C₁ * (u : ℝ) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := besselDiagonalBounds a ha
  have hmul (s : ℝ) : 0 < 4 * C * (4 : ℝ) ^ s :=
    mul_pos (mul_pos (by norm_num) hC) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨4 * C * (4 : ℝ) ^ a, hmul a, 4 * C * (4 : ℝ) ^ (-1 / 2 : ℝ),
    hmul _, ?_, ?_⟩
  · intro u hu
    let v : Positive := ⟨4 * u.val, mul_pos (by norm_num) u.property⟩
    have hv : v.val ≤ 1 := by dsimp [v]; linarith
    have h := hbound v
    rw [ite_eq_left hv] at h
    change 4 * besselKernel a v v ≤ _
    calc
      _ ≤ 4 * (C * (4 * (u : ℝ)) ^ a) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by norm_num) u.property.le]; ring
  · intro u hu
    let v : Positive := ⟨4 * u.val, mul_pos (by norm_num) u.property⟩
    have hv : ¬v.val ≤ 1 := by dsimp [v]; linarith
    have h := hbound v
    rw [ite_eq_right hv] at h
    change 4 * besselKernel a v v ≤ _
    calc
      _ ≤ 4 * (C * (4 * (u : ℝ)) ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by norm_num) u.property.le]; ring

private theorem ofReal_smallWeight (ε u : ℝ) :
    ENNReal.ofReal (smallWeight ε u) = if u ≤ ε then 1 else 0 := by
  by_cases h : u ≤ ε <;> simp [smallWeight, h]

/-- The first moment of the number of quarter-scale Bessel points at most `ε`. -/
theorem lintegral_bessel_count_near_zero_le (a : ℝ) (ha : -1 < a) :
    ∃ C > (0 : ℝ), ∀ (ν : ProbabilityMeasure Omega), IsBesselLaw a ν →
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
        (∫⁻ ω, ∑' j : ℕ, (if besselPoint ω j ≤ ε then 1 else 0 : ℝ≥0∞) ∂ν.toMeasure) ≤
          ENNReal.ofReal (C * ε ^ (a + 1)) := by
  obtain ⟨D, hD, _, _, hsmall, _⟩ := quarterBesselDiagonalBounds a ha
  refine ⟨D / (a + 1), div_pos hD (by linarith), fun ν hν ε hε => ?_⟩
  simp_rw [← ofReal_smallWeight ε]
  rw [lintegral_besselQuarter_weight a ha ν hν (smallWeight ε) (measurable_smallWeight ε)
    (fun u _ => smallWeight_nonneg ε u)]
  calc
    _ ≤ ∫⁻ u : Positive, ENNReal.ofReal (smallWeight ε u.val * (D * u.val ^ a)) ∂positiveLebesgue := by
      apply lintegral_mono
      intro u
      by_cases hu : u.val ≤ ε
      · exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left (hsmall u (hu.trans hε.2))
          (smallWeight_nonneg ε u.val)
      · simp [smallWeight, hu]
    _ ≤ _ := by
      rw [lintegral_positive_coe (fun u : ℝ => ENNReal.ofReal (smallWeight ε u * (D * u ^ a)))]
      exact lintegral_near_edge_le ha hD.le hε.1 (Subset.rfl) (fun u => D * u ^ a) (fun _ _ => le_rfl)

/-- The first moment of the number of `N²`-scaled Jacobi points at most `ε`. -/
theorem lintegral_jacobi_count_near_zero_le (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 0 < N → ∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
      (∫⁻ x, ∑ j, (if (N : ℝ) ^ 2 * x j ≤ ε then 1 else 0 : ℝ≥0∞) ∂jacobiLaw N a b) ≤
        ENNReal.ofReal (C * ε ^ (a + 1)) := by
  obtain ⟨D, hD, hsmall⟩ := exists_jacobiKernel_diag_small_bound a b ha hb
  refine ⟨D / (a + 1), div_pos hD (by linarith), fun N hN ε hε => ?_⟩
  simp_rw [← ofReal_smallWeight ε]
  rw [lintegral_jacobiQuarter_weight a b ha hb hN (smallWeight ε) (measurable_smallWeight ε)
    (fun u _ => smallWeight_nonneg ε u)]
  refine lintegral_near_edge_le ha hD.le hε.1 Ioo_subset_Ioi_self (scaledJacobiDiag N a b) ?_
  intro u hu
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  have h := hsmall N hN (u / (N : ℝ) ^ 2)
    ⟨div_pos hu.1 hNsq, div_le_div_of_nonneg_right (hu.2.trans hε.2) hNsq.le⟩
  unfold scaledJacobiDiag
  apply (div_le_iff₀ hNsq).mpr
  rw [mul_div_cancel₀ _ hNsq.ne'] at h
  exact h.trans_eq (mul_right_comm D _ _)

private theorem measure_exists_le_lintegral_count {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} (X : Ω → ι → ℝ) (hX : ∀ j, Measurable fun x => X x j) (ε : ℝ) :
    μ {x | ∃ j, X x j ≤ ε} ≤ ∫⁻ x, ∑' j, (if X x j ≤ ε then 1 else 0 : ℝ≥0∞) ∂μ := by
  let A : Set Ω := {x | ∃ j, X x j ≤ ε}
  have hA : MeasurableSet A := by
    have hset : A = ⋃ j, {x | X x j ≤ ε} := by ext x; simp [A]
    rw [hset]
    exact MeasurableSet.iUnion fun j => measurableSet_le (hX j) measurable_const
  rw [← lintegral_indicator_one hA]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    obtain ⟨j, hj⟩ := hx
    simpa only [ite_eq_left hj, Pi.one_apply] using
      (ENNReal.le_tsum (f := fun i => if X x i ≤ ε then 1 else 0) j)
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- The quarter-scale Bessel row has small-edge probability of order `ε^(a+1)`. -/
theorem besselParticle_near_zero_le_full (a : ℝ) (ha : -1 < a) :
    ∃ C > (0 : ℝ), ∀ (ν : ProbabilityMeasure Omega), IsBesselLaw a ν →
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
        ν.toMeasure {ω | ∃ j, besselPoint ω j ≤ ε} ≤ ENNReal.ofReal (C * ε ^ (a + 1)) := by
  obtain ⟨C, hC, hbound⟩ := lintegral_bessel_count_near_zero_le a ha
  exact ⟨C, hC, fun ν hν ε hε =>
    (measure_exists_le_lintegral_count besselPoint
      (fun j => (measurable_pi_apply j).comp measurable_besselPoint) ε).trans (hbound ν hν ε hε)⟩

/-- The finite Jacobi row has the same small-edge bound uniformly in the positive rank. -/
theorem jacobi_scaledParticle_near_zero_le_full (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 0 < N → ∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
      jacobiLaw N a b {x | ∃ j, (N : ℝ) ^ 2 * x j ≤ ε} ≤ ENNReal.ofReal (C * ε ^ (a + 1)) := by
  obtain ⟨C, hC, hbound⟩ := lintegral_jacobi_count_near_zero_le a b ha hb
  refine ⟨C, hC, fun N hN ε hε => ?_⟩
  have hX (j : Fin N) : Measurable (fun x : Fin N → ℝ => x j) := measurable_pi_apply j
  have h := measure_exists_le_lintegral_count (μ := jacobiLaw N a b)
    (fun (x : Fin N → ℝ) j => (N : ℝ) ^ 2 * x j)
    (fun j => (hX j).const_mul ((N : ℝ) ^ 2)) ε
  simp only [tsum_fintype] at h
  exact h.trans (hbound N hN ε hε)

private def inverseTailWeight (c : ℝ) : ℝ → ℝ := (Ici c).indicator fun u => u⁻¹

private theorem measurable_inverseTailWeight (c : ℝ) : Measurable (inverseTailWeight c) :=
  measurable_id.inv.indicator measurableSet_Ici

private theorem inverseTailWeight_nonneg (c : ℝ) {u : ℝ} (hu : 0 < u) : 0 ≤ inverseTailWeight c u := by
  unfold inverseTailWeight
  by_cases h : u ∈ Ici c
  · simpa only [indicator_of_mem h] using inv_nonneg.mpr hu.le
  · simp only [indicator_of_notMem h, le_refl]

private theorem ofReal_inverseTailWeight (c u : ℝ) :
    ENNReal.ofReal (inverseTailWeight c u) = if c ≤ u then ENNReal.ofReal (u⁻¹) else 0 := by
  by_cases h : c ≤ u <;> simp [inverseTailWeight, h]

private def inverseTailEnvelope (D c : ℝ) : ℝ → ℝ≥0∞ :=
  (Ici c).indicator fun u => ENNReal.ofReal (D * u ^ (-3 / 2 : ℝ))

private theorem measurable_inverseTailEnvelope (D c : ℝ) : Measurable (inverseTailEnvelope D c) :=
  ((measurable_id.pow_const (-3 / 2 : ℝ)).const_mul D).ennreal_ofReal.indicator measurableSet_Ici

private theorem lintegral_inverseTailEnvelope (D : ℝ) (hD : 0 ≤ D) {c : ℝ} (hc : 0 < c) :
    (∫⁻ u : ℝ, inverseTailEnvelope D c u) = ENNReal.ofReal (2 * D * c ^ (-1 / 2 : ℝ)) := by
  rw [inverseTailEnvelope, lintegral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici]
  have hI : IntegrableOn (fun u : ℝ => D * u ^ (-3 / 2 : ℝ)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hc).const_mul D
  have hnn : ∀ᵐ u ∂volume.restrict (Ioi c), 0 ≤ D * u ^ (-3 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact mul_nonneg hD (Real.rpow_nonneg (hc.trans hu).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hc]
  congr 1
  rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
  ring

private theorem inv_mul_rpow_half_neg {u : ℝ} (hu : 0 < u) :
    u⁻¹ * u ^ (-1 / 2 : ℝ) = u ^ (-3 / 2 : ℝ) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hu]
  congr 1
  ring

private theorem ofReal_inverseTailWeight_mul_le_envelope {u c D K : ℝ} (hu : 0 < u)
    (hK : c ≤ u → K ≤ D * u ^ (-1 / 2 : ℝ)) :
    ENNReal.ofReal (inverseTailWeight c u * K) ≤ inverseTailEnvelope D c u := by
  by_cases hcu : c ≤ u
  · change u ∈ Ici c at hcu
    simp only [inverseTailWeight, inverseTailEnvelope, indicator_of_mem hcu]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ u⁻¹ * (D * u ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (hK hcu) (inv_nonneg.mpr hu.le)
      _ = _ := by rw [mul_left_comm, inv_mul_rpow_half_neg hu]
  · change u ∉ Ici c at hcu
    simp only [inverseTailWeight, inverseTailEnvelope, indicator_of_notMem hcu, zero_mul,
      ENNReal.ofReal_zero, le_refl]

/-- The expected inverse contribution from quarter-scale Bessel points at or above `c`. -/
theorem lintegral_bessel_inverseTail_le (a : ℝ) (ha : -1 < a) :
    ∃ C > (0 : ℝ), ∀ (ν : ProbabilityMeasure Omega), IsBesselLaw a ν → ∀ c ≥ (1 : ℝ),
      (∫⁻ ω, ∑' j : ℕ, (if c ≤ besselPoint ω j then ENNReal.ofReal ((besselPoint ω j)⁻¹)
        else 0) ∂ν.toMeasure) ≤ ENNReal.ofReal (C * c ^ (-1 / 2 : ℝ)) := by
  obtain ⟨_, _, D, hD, _, hlarge⟩ := quarterBesselDiagonalBounds a ha
  refine ⟨2 * D, by positivity, fun ν hν c hc => ?_⟩
  simp_rw [← ofReal_inverseTailWeight c]
  rw [lintegral_besselQuarter_weight a ha ν hν (inverseTailWeight c) (measurable_inverseTailWeight c)
    (fun _ hu => inverseTailWeight_nonneg c hu)]
  calc
    _ ≤ ∫⁻ u : Positive, inverseTailEnvelope D c u.val ∂positiveLebesgue := by
      apply lintegral_mono
      intro u
      exact ofReal_inverseTailWeight_mul_le_envelope u.property fun hu => hlarge u (hc.trans hu)
    _ = ∫⁻ u in Ioi (0 : ℝ), inverseTailEnvelope D c u := lintegral_positive_coe _
    _ ≤ ∫⁻ u : ℝ, inverseTailEnvelope D c u := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_inverseTailEnvelope D hD.le (zero_lt_one.trans_le hc)

theorem scaledJacobiDiag_nonneg (N : ℕ) (a b u : ℝ) : 0 ≤ scaledJacobiDiag N a b u := by
  unfold scaledJacobiDiag jacobiKernel jacobiProjectionKernel
  exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (sq_nonneg _)

/-- The mass of the finite scaled diagonal is the rank, as in (140). -/
theorem lintegral_scaledJacobiDiag (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {N : ℕ} (hN : 0 < N) :
    (∫⁻ u in Ioo (0 : ℝ) ((N : ℝ) ^ 2), ENNReal.ofReal (scaledJacobiDiag N a b u)) = N := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  have h := lintegral_jacobiQuarter_weight a b ha hb hN (fun _ => 1) measurable_const
    (fun _ _ => zero_le_one)
  simpa only [ENNReal.ofReal_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_one, lintegral_const, measure_univ, mul_one] using h.symm

private theorem scaledJacobiDiag_le_invSqrt (a b c₀ D : ℝ) {N : ℕ} (hN : 0 < N)
    (h : ∀ x ∈ Icc (c₀ / (N : ℝ) ^ 2) (1 / 4),
      jacobiKernel N a b x x ≤ D * N / Real.sqrt x)
    {u : ℝ} (hu : 0 < u) (hleft : c₀ ≤ u) (hright : u ≤ (N : ℝ) ^ 2 / 4) :
    scaledJacobiDiag N a b u ≤ D * u ^ (-1 / 2 : ℝ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN'
  have hx : u / (N : ℝ) ^ 2 ∈ Icc (c₀ / (N : ℝ) ^ 2) (1 / 4) := by
    refine ⟨div_le_div_of_nonneg_right hleft hNsq.le, (div_le_iff₀ hNsq).mpr ?_⟩
    linarith only [hright]
  calc
    _ ≤ (D * N / Real.sqrt (u / (N : ℝ) ^ 2)) / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (h _ hx) hNsq.le
    _ = _ := by
      rw [Real.sqrt_div hu.le, Real.sqrt_sq hN'.le, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
      field_simp [hN'.ne', (Real.sqrt_pos.2 hu).ne']

/-- The finite Jacobi far tail in (158). The bulk kernel input is the second bound of Lemma 5.1. -/
theorem lintegral_jacobi_inverseTail_le (hdiag : JacobiDiagonalBounds)
    (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C > (0 : ℝ), ∀ N ≥ N₀, ∀ c ≥ (1 : ℝ),
      (∫⁻ x, ∑ j, (if c ≤ (N : ℝ) ^ 2 * x j then ENNReal.ofReal (((N : ℝ) ^ 2 * x j)⁻¹)
        else 0) ∂jacobiLaw N a b) ≤ ENNReal.ofReal (C * c ^ (-1 / 2 : ℝ) + 4 / (N : ℝ)) := by
  obtain ⟨c₀, hc₀, N₀, hN₀, D, hD, hbound⟩ := hdiag a b ha hb
  refine ⟨N₀, hN₀, 2 * D, by positivity, fun N hN c hc => ?_⟩
  have hNpos := hN₀.trans_le hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN'
  let S := Ioo (0 : ℝ) ((N : ℝ) ^ 2)
  let K := scaledJacobiDiag N a b
  let G (u : ℝ) := ENNReal.ofReal (4 / (N : ℝ) ^ 2) * ENNReal.ofReal (K u)
  have hpoint {u : ℝ} (hu : 0 < u) :
      ENNReal.ofReal (inverseTailWeight c u * K u) ≤ inverseTailEnvelope D c u + G u := by
    by_cases hcut : u ≤ (N : ℝ) ^ 2 / 4
    · have h := ofReal_inverseTailWeight_mul_le_envelope (D := D) (K := K u) hu (fun hcu =>
        scaledJacobiDiag_le_invSqrt a b c₀ D hNpos (hbound N hN).2
          hu ((hc₀.2.trans hc).trans hcu) hcut)
      exact h.trans le_self_add
    · have huinv : u⁻¹ ≤ 4 / (N : ℝ) ^ 2 := by
        calc
          _ ≤ ((N : ℝ) ^ 2 / 4)⁻¹ := inv_anti₀ (div_pos hNsq (by norm_num)) (le_of_not_ge hcut)
          _ = _ := inv_div _ _
      have hW : inverseTailWeight c u ≤ 4 / (N : ℝ) ^ 2 := by
        by_cases hcu : u ∈ Ici c
        · simpa only [inverseTailWeight, indicator_of_mem hcu] using huinv
        · simp only [inverseTailWeight, indicator_of_notMem hcu]
          positivity
      have hG : ENNReal.ofReal (inverseTailWeight c u * K u) ≤ G u := by
        change _ ≤ ENNReal.ofReal (4 / (N : ℝ) ^ 2) * ENNReal.ofReal (K u)
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / (N : ℝ) ^ 2)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hW (scaledJacobiDiag_nonneg N a b u))
      exact hG.trans le_add_self
  have hG : (∫⁻ u in S, G u) = ENNReal.ofReal (4 / (N : ℝ)) := by
    rw [show G = (fun u => ENNReal.ofReal (4 / (N : ℝ) ^ 2) * ENNReal.ofReal (K u)) from rfl,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_scaledJacobiDiag a b ha hb hNpos,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / (N : ℝ) ^ 2)]
    congr 1
    field_simp [hN'.ne']
  simp_rw [← ofReal_inverseTailWeight c]
  rw [lintegral_jacobiQuarter_weight a b ha hb hNpos (inverseTailWeight c) (measurable_inverseTailWeight c)
    (fun _ hu => inverseTailWeight_nonneg c hu)]
  calc
    _ ≤ ∫⁻ u in S, inverseTailEnvelope D c u + G u := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet S)] with u hu
      exact hpoint hu.1
    _ = (∫⁻ u in S, inverseTailEnvelope D c u) + ENNReal.ofReal (4 / (N : ℝ)) := by
      rw [lintegral_add_left (measurable_inverseTailEnvelope D c), hG]
    _ ≤ (∫⁻ u : ℝ, inverseTailEnvelope D c u) + ENNReal.ofReal (4 / (N : ℝ)) := by
      exact add_le_add_left (lintegral_mono' Measure.restrict_le_self le_rfl) _
    _ = _ := by
      rw [lintegral_inverseTailEnvelope D hD.le (zero_lt_one.trans_le hc),
        ENNReal.ofReal_add (by positivity) (by positivity)]

end

end PainleveOrthogonalSymplectic
