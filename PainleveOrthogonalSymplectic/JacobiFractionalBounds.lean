module

public import PainleveOrthogonalSymplectic.KernelTailBounds
public import SymplecticOrthogonal.JacobiFirstMean
import all PainleveOrthogonalSymplectic.KernelTailBounds
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.MeanInequalitiesPow

/-! Uniform fractional Jacobi moments for the nonpositive shape range.
The near-edge part uses fractional subadditivity, while the rest uses the
uniform first inverse-tail moment. -/

@[expose] public noncomputable section

open MeasureTheory Set Finset SymplecticOrthogonal Filter
open scoped ENNReal BigOperators Topology

open private smallWeight lintegral_near_edge_le scaledJacobiDiag_le_invSqrt
  from PainleveOrthogonalSymplectic.KernelTailBounds

namespace PainleveOrthogonalSymplectic

/-- The fractional inverse weight on the bounded near-edge interval. -/
def nearFractionalWeight (r u : ℝ) : ℝ := if u ≤ 1 then u ^ (-r) else 0

/-- The ordinary inverse weight on the complementary tail. -/
def farInverseWeight (u : ℝ) : ℝ := if 1 ≤ u then u⁻¹ else 0

theorem measurable_nearFractionalWeight (r : ℝ) : Measurable (nearFractionalWeight r) := by
  exact ((measurable_id.pow_const (-r)).ite measurableSet_Iic measurable_const)

theorem measurable_farInverseWeight : Measurable farInverseWeight := by
  exact (measurable_id.inv.ite measurableSet_Ici measurable_const)

theorem nearFractionalWeight_nonneg (r : ℝ) {u : ℝ} (hu : 0 < u) :
    0 ≤ nearFractionalWeight r u := by
  unfold nearFractionalWeight
  split_ifs
  · exact Real.rpow_nonneg hu.le _
  · rfl

theorem farInverseWeight_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ farInverseWeight u := by
  unfold farInverseWeight
  split_ifs
  · exact inv_nonneg.mpr hu.le
  · rfl

/-- For nonpositive shapes, the scaled diagonal has one power envelope on `(0,1]`. -/
theorem exists_scaledJacobiDiag_le_power_one (a b : ℝ) (ha : -1 < a) (ha₀ : a ≤ 0)
    (hb : -1 < b) :
    ∃ C > (0 : ℝ), ∀ N ≥ (2 : ℕ), ∀ u ∈ Ioc (0 : ℝ) 1,
      scaledJacobiDiag N a b u ≤ C * u ^ a := by
  obtain ⟨C, hC, hsmall⟩ := exists_jacobiKernel_diag_small_bound a b ha hb
  obtain ⟨D, hD, hmid⟩ := exists_jacobiKernel_diag_intermediate_bound a b ha hb
  let B : ℝ := (1 / 4 : ℝ) ^ (-1 / 2 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨max C (D * B), hC.trans_le (le_max_left _ _), fun N hN u hu => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN'
  by_cases hcut : u ≤ 1 / 4
  · have h := hsmall N hNpos (u / (N : ℝ) ^ 2)
      ⟨div_pos hu.1 hNsq, div_le_div_of_nonneg_right hcut hNsq.le⟩
    rw [mul_div_cancel₀ _ hNsq.ne'] at h
    have hs : scaledJacobiDiag N a b u ≤ C * u ^ a := by
      unfold scaledJacobiDiag
      apply (div_le_iff₀ hNsq).mpr
      exact h.trans_eq (mul_right_comm _ _ _)
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.1.le _))
  · have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hright : u ≤ (N : ℝ) ^ 2 / 4 := by nlinarith [hu.2]
    have h := scaledJacobiDiag_le_invSqrt a b (1 / 4) D hNpos (hmid N hNpos)
      hu.1 (le_of_not_ge hcut) hright
    have hpow : u ^ (-1 / 2 : ℝ) ≤ B :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_not_ge hcut) (by norm_num)
    have huPow : 1 ≤ u ^ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu.1 hu.2 ha₀
    calc
      _ ≤ D * B := h.trans (mul_le_mul_of_nonneg_left hpow hD.le)
      _ ≤ (D * B) * u ^ a := le_mul_of_one_le_right (mul_nonneg hD.le hB.le) huPow
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.1.le _)

/-- Near-edge fractional inverse moments are uniformly bounded in the rank. -/
theorem lintegral_jacobi_nearFractional_le (a b r : ℝ) (ha : -1 < a) (ha₀ : a ≤ 0)
    (hb : -1 < b) (hra : r < a + 1) :
    ∃ C > (0 : ℝ), ∀ N ≥ (2 : ℕ),
      (∫⁻ x, ∑ j, ENNReal.ofReal (nearFractionalWeight r ((N : ℝ) ^ 2 * x j))
        ∂jacobiLaw N a b) ≤ ENNReal.ofReal C := by
  obtain ⟨D, hD, hdiag⟩ := exists_scaledJacobiDiag_le_power_one a b ha ha₀ hb
  refine ⟨D / (a - r + 1), div_pos hD (by linarith), fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  rw [lintegral_jacobiQuarter_weight a b ha hb hNpos (nearFractionalWeight r)
    (measurable_nearFractionalWeight r) (fun _ hu => nearFractionalWeight_nonneg r hu)]
  have he (u : ℝ) : nearFractionalWeight r u * scaledJacobiDiag N a b u =
      smallWeight 1 u * (u ^ (-r) * scaledJacobiDiag N a b u) := by
    by_cases hu : u ≤ 1 <;> simp [nearFractionalWeight, smallWeight, hu]
  simp_rw [he]
  have h := lintegral_near_edge_le (a := a - r) (C := D) (ε := 1) (s := Ioo (0 : ℝ) ((N : ℝ) ^ 2)) (by linarith) hD.le
    zero_lt_one Ioo_subset_Ioi_self (fun u => u ^ (-r) * scaledJacobiDiag N a b u) ?_
  · simpa only [Real.one_rpow, mul_one] using h
  · intro u hu
    calc
      _ ≤ u ^ (-r) * (D * u ^ a) := mul_le_mul_of_nonneg_left (hdiag N hN u hu) (Real.rpow_nonneg hu.1.le _)
      _ = D * u ^ (a - r) := by rw [mul_left_comm, ← Real.rpow_add hu.1]; congr 2 <;> ring

private theorem rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hfi := hf i (mem_insert_self _ _)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (mem_insert_of_mem hj)
    exact (Real.rpow_add_le_add_rpow hfi (sum_nonneg hfs) hr.le hr₁).trans
      (add_le_add le_rfl (ih hfs))

/-- A deterministic fractional-power bound with separate near-edge and tail weights. -/
theorem fractional_inverse_sum_le_split {N : ℕ} (u : Fin N → ℝ) (hu : ∀ j, 0 < u j)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    (1 + (∑ j, (u j)⁻¹) / 2) ^ r ≤
      1 + (∑ j, nearFractionalWeight r (u j)) + ∑ j, farInverseWeight (u j) := by
  let P : ℝ := ∑ j, if u j ≤ 1 then (u j)⁻¹ else 0
  let F : ℝ := ∑ j, farInverseWeight (u j)
  have hP : 0 ≤ P := sum_nonneg fun j _ => by
    split_ifs
    · exact inv_nonneg.mpr (hu j).le
    · rfl
  have hF : 0 ≤ F := sum_nonneg fun j _ => farInverseWeight_nonneg (hu j)
  have hsum : (∑ j, (u j)⁻¹) ≤ P + F := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hj : u j ≤ 1
    · simp only [ite_eq_left hj, farInverseWeight]
      split_ifs <;> linarith [inv_nonneg.mpr (hu j).le]
    · simp only [ite_eq_right hj, farInverseWeight, if_pos (le_of_not_ge hj), zero_add, le_refl]
  have hp : P ^ r ≤ ∑ j, nearFractionalWeight r (u j) := by
    have h := rpow_sum_le_sum_rpow univ (fun j => if u j ≤ 1 then (u j)⁻¹ else 0)
      (fun j _ => by split_ifs; exact inv_nonneg.mpr (hu j).le; rfl) hr hr₁
    apply h.trans_eq
    apply sum_congr rfl
    intro j _
    by_cases hj : u j ≤ 1
    · simp only [nearFractionalWeight, if_pos hj, ← Real.rpow_neg_eq_inv_rpow]
    · simp [nearFractionalWeight, hj, Real.zero_rpow hr.ne']
  have hn : 0 ≤ ∑ j, (u j)⁻¹ := sum_nonneg fun j _ => inv_nonneg.mpr (hu j).le
  have hle : 1 + (∑ j, (u j)⁻¹) / 2 ≤ (1 + F) + P := by linarith
  calc
    _ ≤ ((1 + F) + P) ^ r := Real.rpow_le_rpow (by positivity) hle hr.le
    _ ≤ (1 + F) ^ r + P ^ r := Real.rpow_add_le_add_rpow (by positivity) hP hr.le hr₁
    _ ≤ (1 + F) + ∑ j, nearFractionalWeight r (u j) :=
      add_le_add (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + F) hr₁) hp
    _ = _ := by dsimp [F]; ring

/-- Eventual uniform fractional moments in the whole nonpositive Jacobi shape range.
This supplies the higher-moment input for uniform integrability without an RH estimate. -/
theorem jacobiStatistic_fractional_moment_eventually_bounded (a b r : ℝ)
    (ha : -1 < a) (ha₀ : a ≤ 0) (hb : -1 < b) (hr : 0 < r) (hra : r < a + 1) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∫⁻ x, ENNReal.ofReal ((jacobiStatistic x) ^ r) ∂jacobiLaw N a b) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hnear⟩ := lintegral_jacobi_nearFractional_le a b r ha ha₀ hb hra
  obtain ⟨N₀, hN₀, D, hD, htail⟩ := lintegral_jacobi_inverseTail_le jacobiDiagonalBounds a b ha hb
  have hr₁ : r ≤ 1 := by linarith
  refine ⟨1 + C + (D + 4), by linarith, eventually_atTop.mpr ⟨max 2 N₀, fun N hN => ?_⟩⟩
  have hN₂ : 2 ≤ N := (le_max_left _ _).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right _ _).trans hN
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN₂
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  letI : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  let A (x : Fin N → ℝ) : ℝ≥0∞ := ∑ j, ENNReal.ofReal (nearFractionalWeight r ((N : ℝ) ^ 2 * x j))
  let B (x : Fin N → ℝ) : ℝ≥0∞ := ∑ j, ENNReal.ofReal (farInverseWeight ((N : ℝ) ^ 2 * x j))
  have hscale (j : Fin N) : Measurable (fun x : Fin N → ℝ => (N : ℝ) ^ 2 * x j) :=
    (measurable_pi_apply j).const_mul _
  have hA : Measurable A := Finset.measurable_sum _ fun j _ =>
    ((measurable_nearFractionalWeight r).comp (hscale j)).ennreal_ofReal
  have hB : Measurable B := Finset.measurable_sum _ fun j _ =>
    (measurable_farInverseWeight.comp (hscale j)).ennreal_ofReal
  have hstat (x : Fin N → ℝ) : jacobiStatistic x =
      1 + (∑ j, ((N : ℝ) ^ 2 * x j)⁻¹) / 2 := by
    simp only [jacobiStatistic, jacobiInverseSum, scaledJacobiPowerSum, finitePowerSum, pow_one]
  have hpoint : ∀ᵐ x ∂jacobiLaw N a b,
      ENNReal.ofReal ((jacobiStatistic x) ^ r) ≤ 1 + A x + B x := by
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    have hp (j : Fin N) : 0 < (N : ℝ) ^ 2 * x j :=
      mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hNpos)) (hx.2 j)
    have h := fractional_inverse_sum_le_split (fun j => (N : ℝ) ^ 2 * x j) hp hr hr₁
    rw [← hstat] at h
    have hnear₀ : 0 ≤ ∑ j, nearFractionalWeight r ((N : ℝ) ^ 2 * x j) :=
      sum_nonneg fun j _ => nearFractionalWeight_nonneg r (hp j)
    have hfar₀ : 0 ≤ ∑ j, farInverseWeight ((N : ℝ) ^ 2 * x j) :=
      sum_nonneg fun j _ => farInverseWeight_nonneg (hp j)
    calc
      _ ≤ ENNReal.ofReal (1 + (∑ j, nearFractionalWeight r ((N : ℝ) ^ 2 * x j)) +
          ∑ j, farInverseWeight ((N : ℝ) ^ 2 * x j)) := ENNReal.ofReal_le_ofReal h
      _ = _ := by
        rw [ENNReal.ofReal_add (add_nonneg zero_le_one hnear₀) hfar₀,
          ENNReal.ofReal_add zero_le_one hnear₀, ENNReal.ofReal_one,
          ENNReal.ofReal_sum_of_nonneg (fun j _ => nearFractionalWeight_nonneg r (hp j)),
          ENNReal.ofReal_sum_of_nonneg (fun j _ => farInverseWeight_nonneg (hp j))]
  have hAn : (∫⁻ x, A x ∂jacobiLaw N a b) ≤ ENNReal.ofReal C := hnear N hN₂
  have hBn : (∫⁻ x, B x ∂jacobiLaw N a b) ≤ ENNReal.ofReal (D + 4) := by
    have ht : (∫⁻ x, B x ∂jacobiLaw N a b) ≤ ENNReal.ofReal (D + 4 / (N : ℝ)) := by
      simpa only [B, farInverseWeight, apply_ite, ENNReal.ofReal_zero, Real.one_rpow, mul_one]
        using htail N hNN₀ 1 le_rfl
    exact ht.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (div_le_self (by norm_num : (0 : ℝ) ≤ 4) hNreal)))
  calc
    _ ≤ ∫⁻ x, 1 + A x + B x ∂jacobiLaw N a b := lintegral_mono_ae hpoint
    _ = 1 + (∫⁻ x, A x ∂jacobiLaw N a b) + ∫⁻ x, B x ∂jacobiLaw N a b := by
      rw [lintegral_add_left (show Measurable (fun x => (1 : ℝ≥0∞) + A x) from measurable_const.add hA) B,
        lintegral_add_left (measurable_const : Measurable (fun _ : Fin N → ℝ => (1 : ℝ≥0∞))) A]
      simp only [lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + ENNReal.ofReal C + ENNReal.ofReal (D + 4) := add_le_add (add_le_add le_rfl hAn) hBn
    _ = _ := by
      rw [ENNReal.ofReal_add (add_nonneg zero_le_one hC.le) (by linarith : 0 ≤ D + 4),
        ENNReal.ofReal_add zero_le_one hC.le, ENNReal.ofReal_one]

/-- The affine Jacobi statistic is controlled by a constant plus the same moment
of its nonnegative inverse sum. -/
theorem affine_inverse_statistic_rpow_le {y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (1 + y / 2) ^ r ≤ (2 : ℝ) ^ r * (1 + y ^ r) := by
  have hmax : max 1 y ^ r ≤ 1 + y ^ r := by
    by_cases hy₁ : y ≤ 1
    · rw [max_eq_left hy₁, Real.one_rpow]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)
    · rw [max_eq_right (le_of_not_ge hy₁)]
      exact le_add_of_nonneg_left zero_le_one
  have hbase : 1 + y / 2 ≤ 2 * max 1 y := by
    have h₁ := le_max_left (1 : ℝ) y
    have h₂ := le_max_right (1 : ℝ) y
    linarith
  calc
    _ ≤ (2 * max 1 y) ^ r := Real.rpow_le_rpow (by positivity) hbase hr
    _ = (2 : ℝ) ^ r * max 1 y ^ r := Real.mul_rpow (by norm_num) (zero_le_one.trans (le_max_left _ _))
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _)

/-- Positive Jacobi shapes have uniform moments throughout `1≤r<a+1`,
by the checked integration-by-parts donor theorem. -/
theorem jacobiStatistic_moment_uniformly_bounded_of_pos (a b r : ℝ)
    (ha : 0 < a) (hb : -1 < b) (hr : 1 ≤ r) (hra : r < a + 1) :
    ∃ C > (0 : ℝ), ∀ N : ℕ,
      (∫⁻ x, ENNReal.ofReal ((jacobiStatistic x) ^ r) ∂jacobiLaw N a b) ≤ ENNReal.ofReal C := by
  obtain ⟨D, hD⟩ := jacobi_uniformInverseMean a b r ha hb hr hra
  have hpow : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(2 : ℝ) ^ r * (1 + (D : ℝ)), mul_pos hpow (by positivity), fun N => ?_⟩
  letI : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b (by linarith) hb
  have hpoint : ∀ᵐ x ∂jacobiLaw N a b,
      ENNReal.ofReal ((jacobiStatistic x) ^ r) ≤
        ENNReal.ofReal ((2 : ℝ) ^ r) * (1 + ENNReal.ofReal ((jacobiInverseSum x) ^ r)) := by
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    have hY : 0 ≤ jacobiInverseSum x := by
      unfold jacobiInverseSum scaledJacobiPowerSum
      exact nonneg_finitePowerSum _ _ fun j => mul_nonneg (sq_nonneg _) (hx.2 j).le
    have h := affine_inverse_statistic_rpow_le hY (zero_le_one.trans hr)
    change (1 + jacobiInverseSum x / 2) ^ r ≤ _ at h
    calc
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r * (1 + (jacobiInverseSum x) ^ r)) := ENNReal.ofReal_le_ofReal h
      _ = _ := by
        rw [ENNReal.ofReal_mul hpow.le, ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hY _), ENNReal.ofReal_one]
  have hYint : (∫⁻ x, ENNReal.ofReal ((jacobiInverseSum x) ^ r) ∂jacobiLaw N a b) ≤ (D : ℝ≥0∞) := by
    simpa only [jacobiInverseSum, Real.rpow_eq_pow] using hD N
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ r) *
        (1 + ENNReal.ofReal ((jacobiInverseSum x) ^ r)) ∂jacobiLaw N a b := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal ((2 : ℝ) ^ r) *
        (1 + ∫⁻ x, ENNReal.ofReal ((jacobiInverseSum x) ^ r) ∂jacobiLaw N a b) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (measurable_const : Measurable (fun _ : Fin N → ℝ => (1 : ℝ≥0∞)))
          (fun x => ENNReal.ofReal ((jacobiInverseSum x) ^ r))]
      simp only [lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (1 + (D : ℝ≥0∞)) :=
      by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul hpow.le, ENNReal.ofReal_add zero_le_one D.coe_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]

/-- A single uniform-moment API for every positive admissible exponent and every shape above `-1`. -/
theorem jacobiStatistic_positive_moment_eventually_bounded (a b r : ℝ)
    (ha : -1 < a) (hb : -1 < b) (hr : 0 < r) (hra : r < a + 1) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∫⁻ x, ENNReal.ofReal ((jacobiStatistic x) ^ r) ∂jacobiLaw N a b) ≤ ENNReal.ofReal C := by
  by_cases ha₀ : a ≤ 0
  · exact jacobiStatistic_fractional_moment_eventually_bounded a b r ha ha₀ hb hr hra
  have haPos : 0 < a := lt_of_not_ge ha₀
  by_cases hr₁ : 1 ≤ r
  · obtain ⟨C, hC, hbound⟩ := jacobiStatistic_moment_uniformly_bounded_of_pos a b r haPos hb hr₁ hra
    exact ⟨C, hC, Eventually.of_forall hbound⟩
  · obtain ⟨C, hC, hbound⟩ := jacobiStatistic_moment_uniformly_bounded_of_pos a b 1 haPos hb le_rfl (by linarith)
    refine ⟨C, hC, Eventually.of_forall fun N => ?_⟩
    apply (lintegral_mono_ae ?_).trans (hbound N)
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    have hY : 0 ≤ jacobiInverseSum x := by
      unfold jacobiInverseSum scaledJacobiPowerSum
      exact nonneg_finitePowerSum _ _ fun j => mul_nonneg (sq_nonneg _) (hx.2 j).le
    have hstat : 1 ≤ jacobiStatistic x := by dsimp [jacobiStatistic]; linarith
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hstat (le_of_lt (lt_of_not_ge hr₁)))

end PainleveOrthogonalSymplectic
