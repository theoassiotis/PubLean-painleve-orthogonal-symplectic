module

public import SymplecticOrthogonal.JacobiPureGammaProducts
public import SymplecticOrthogonal.JacobiGammaRatios
public import SymplecticOrthogonal.GroupMoments

/-! Reduce both pure torus asymptotics to the unitary Gamma-product limit.

The exact external premise matches `JointMoments.tendsto_finiteGammaProduct_normalized`
 via the finite product comparison.
-/

open Filter
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

def unitaryPureBarnesConstant (s : ℝ) : ℝ := barnesG (s + 1) ^ 2 / barnesG (2 * s + 1)

def UnitaryPureBarnesLimit : Prop :=
  ∀ {s : ℝ}, 0 ≤ s →
    Tendsto (fun N : ℕ => unitaryPureGammaProduct N s / (N : ℝ) ^ (s ^ 2))
      atTop (𝓝 (unitaryPureBarnesConstant s))

private def normalizedPureGammaRatio (N : ℕ) (c s : ℝ) : ℝ :=
  pureGammaRatio ((N : ℝ) + c) s / (N : ℝ) ^ s

private theorem tendsto_normalizedPureGammaRatio {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ => normalizedPureGammaRatio N c s) atTop (𝓝 1) :=
  tendsto_gammaRatio_normalized c s hc hs

private theorem tendsto_double_rank : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun N => by dsimp; omega) tendsto_id

private theorem pureGammaRatio_eq_normalized_mul {N : ℕ} (hN : 0 < N) (c s : ℝ) :
    pureGammaRatio ((N : ℝ) + c) s = normalizedPureGammaRatio N c s * (N : ℝ) ^ s :=
  (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) s).ne').symm

private theorem pureGammaRatio_double_eq_normalized_mul {N : ℕ} (hN : 0 < N) (c s : ℝ) :
    pureGammaRatio (2 * (N : ℝ) + c) s =
      normalizedPureGammaRatio (2 * N) c s * ((2 : ℝ) ^ s * (N : ℝ) ^ s) := by
  have h := pureGammaRatio_eq_normalized_mul (N := 2 * N) (by positivity) c s
  rwa [Nat.cast_mul, Nat.cast_two, Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)] at h

private def soPureFactor (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (s ^ 2) * (pureGammaRatio (1 / 2) s * ((2 : ℝ) ^ s) ^ 2)

private theorem barnesG_pos (x : ℝ) : 0 < barnesG x := Real.exp_pos _

private theorem soBarnesConstant_pos {s : ℝ} (hs : 0 ≤ s) : 0 < soBarnesConstant s := by
  unfold soBarnesConstant
  have hG₁ := Real.Gamma_pos_of_pos (show 0 < 1 + s by positivity)
  have hG₂ := Real.Gamma_pos_of_pos (show 0 < 1 + 2 * s by positivity)
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (barnesG_pos _))
      (Real.sqrt_pos.2 hG₂))
    (Real.sqrt_pos.2 (mul_pos (barnesG_pos _) hG₁))

private theorem soBarnesConstant_sq {s : ℝ} (hs : 0 ≤ s) :
    soBarnesConstant s ^ 2 = unitaryPureBarnesConstant s * soPureFactor s := by
  have hG₁ := Real.Gamma_pos_of_pos (show 0 < 1 + s by positivity)
  have hG₂ := Real.Gamma_pos_of_pos (show 0 < 1 + 2 * s by positivity)
  have hB₂ := barnesG_pos (1 + 2 * s)
  have hpow : ((2 : ℝ) ^ (s ^ 2 / 2)) ^ 2 = (2 : ℝ) ^ (s ^ 2) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  unfold soBarnesConstant unitaryPureBarnesConstant soPureFactor
  rw [pureGammaRatio_half_mul_two_sq hs, add_comm s 1, add_comm (2 * s) 1]
  simp only [div_pow, mul_pow, Real.sq_sqrt hG₂.le, Real.sq_sqrt (mul_pos hB₂ hG₁).le]
  rw [show Real.rpow 2 (s ^ 2 / 2) ^ 2 = (2 : ℝ) ^ (s ^ 2) from hpow]
  field_simp [hB₂.ne', hG₁.ne']

private theorem soBarnesConstant_div_gamma {s : ℝ} (hs : 0 ≤ s) :
    soBarnesConstant s / (pureGammaRatio (1 / 2) s * ((2 : ℝ) ^ s) ^ 2) =
      uspBarnesConstant s := by
  have hG₁ := Real.Gamma_pos_of_pos (show 0 < 1 + s by positivity)
  have hG₂ := Real.Gamma_pos_of_pos (show 0 < 1 + 2 * s by positivity)
  have hB₂ := barnesG_pos (1 + 2 * s)
  unfold soBarnesConstant uspBarnesConstant
  rw [pureGammaRatio_half_mul_two_sq hs, Real.sqrt_mul hB₂.le, Real.sqrt_mul hB₂.le]
  have hRatio : Real.Gamma (1 + 2 * s) / Real.Gamma (1 + s) =
      (Real.sqrt (Real.Gamma (1 + 2 * s))) ^ 2 / (Real.sqrt (Real.Gamma (1 + s))) ^ 2 := by
    rw [Real.sq_sqrt hG₁.le, Real.sq_sqrt hG₂.le]
  rw [hRatio]
  field_simp [(Real.sqrt_pos.2 hG₁).ne', (Real.sqrt_pos.2 hG₂).ne',
    (Real.sqrt_pos.2 hB₂).ne']

private theorem soTorusPureMoment_normalized_sq {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    (soTorusPureMoment N s / (N : ℝ) ^ (s * (s - 1) / 2)) ^ 2 =
      (unitaryPureGammaProduct (2 * N) s / ((2 * N : ℕ) : ℝ) ^ (s ^ 2)) * soPureFactor s *
        (normalizedPureGammaRatio (2 * N) 0 s / normalizedPureGammaRatio N 0 s) ^ 2 /
        normalizedPureGammaRatio N (1 / 2) s := by
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnPow (x : ℝ) : 0 < (N : ℝ) ^ x := Real.rpow_pos_of_pos hN₀ x
  have htwo : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hR₀ : 0 < normalizedPureGammaRatio N 0 s :=
    div_pos (pureGammaRatio_pos (by positivity) hs) (hnPow s)
  have hRH : 0 < normalizedPureGammaRatio N (1 / 2) s :=
    div_pos (pureGammaRatio_pos (by positivity) hs) (hnPow s)
  have hNorm₀ : pureGammaRatio (N : ℝ) s = normalizedPureGammaRatio N 0 s * (N : ℝ) ^ s := by
    simpa only [add_zero] using pureGammaRatio_eq_normalized_mul hN 0 s
  have hNorm₂ : pureGammaRatio (2 * (N : ℝ)) s =
      normalizedPureGammaRatio (2 * N) 0 s * ((2 : ℝ) ^ s * (N : ℝ) ^ s) := by
    simpa only [add_zero] using pureGammaRatio_double_eq_normalized_mul hN 0 s
  have hRankPower : (N : ℝ) ^ (s ^ 2) =
      ((N : ℝ) ^ (s * (s - 1) / 2)) ^ 2 * (N : ℝ) ^ s := by
    rw [← Real.rpow_mul_natCast hN₀.le, ← Real.rpow_add hN₀]
    congr 1
    push_cast
    ring
  rw [div_pow, soTorusPureMoment_sq_eq_unitary hN hs, hNorm₀, hNorm₂,
    pureGammaRatio_eq_normalized_mul hN (1 / 2) s, Nat.cast_mul, Nat.cast_two,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN₀.le, hRankPower, soPureFactor]
  field_simp [(hnPow s).ne', (hnPow (s * (s - 1) / 2)).ne', htwo.ne', hR₀.ne', hRH.ne',
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (s ^ 2)).ne']

/-- The even orthogonal pure torus limit follows from the explicit unitary limit. -/
theorem tendsto_soTorusPureMoment_of_unitaryBarnes
    (hUnitary : UnitaryPureBarnesLimit) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ => soTorusPureMoment N s / (N : ℝ) ^ (s * (s - 1) / 2))
      atTop (𝓝 (soBarnesConstant s)) := by
  have hHalf := tendsto_normalizedPureGammaRatio (c := 1 / 2) (by norm_num) hs
  have hZero := tendsto_normalizedPureGammaRatio (c := 0) le_rfl hs
  have hDouble := hZero.comp tendsto_double_rank
  have hRatio := (hDouble.div hZero one_ne_zero).pow 2
  simp only [div_one, one_pow] at hRatio
  have h := ((((hUnitary hs).comp tendsto_double_rank).mul
    (tendsto_const_nhds (x := soPureFactor s))).mul hRatio).div hHalf one_ne_zero
  simp only [mul_one, div_one] at h
  rw [← soBarnesConstant_sq hs] at h
  have hSq : Tendsto (fun N : ℕ => (soTorusPureMoment N s / (N : ℝ) ^ (s * (s - 1) / 2)) ^ 2)
      atTop (𝓝 (soBarnesConstant s ^ 2)) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (soTorusPureMoment_normalized_sq hN hs).symm
  have hRoot := (Real.continuous_sqrt.tendsto _).comp hSq
  rw [Real.sqrt_sq (soBarnesConstant_pos hs).le] at hRoot
  refine hRoot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact Real.sqrt_sq (div_nonneg (soTorusPureMoment_pos hN hs).le (Real.rpow_nonneg (by positivity) _))

private theorem uspTorusPureMoment_normalized {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    uspTorusPureMoment N s / (N : ℝ) ^ (s * (s + 1) / 2) =
      (soTorusPureMoment N s / (N : ℝ) ^ (s * (s - 1) / 2)) *
        (normalizedPureGammaRatio N (1 / 2) s * normalizedPureGammaRatio N 0 s *
          normalizedPureGammaRatio N 1 s /
          (normalizedPureGammaRatio (2 * N) 0 s * normalizedPureGammaRatio (2 * N) 1 s)) /
        (pureGammaRatio (1 / 2) s * ((2 : ℝ) ^ s) ^ 2) := by
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnPow (x : ℝ) : 0 < (N : ℝ) ^ x := Real.rpow_pos_of_pos hN₀ x
  have htwo : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hD₀ : 0 < normalizedPureGammaRatio (2 * N) 0 s :=
    div_pos (pureGammaRatio_pos (by positivity) hs) (Real.rpow_pos_of_pos (by positivity) s)
  have hD₁ : 0 < normalizedPureGammaRatio (2 * N) 1 s :=
    div_pos (pureGammaRatio_pos (by positivity) hs) (Real.rpow_pos_of_pos (by positivity) s)
  have hNorm₀ : pureGammaRatio (N : ℝ) s = normalizedPureGammaRatio N 0 s * (N : ℝ) ^ s := by
    simpa only [add_zero] using pureGammaRatio_eq_normalized_mul hN 0 s
  have hNorm₂ : pureGammaRatio (2 * (N : ℝ)) s =
      normalizedPureGammaRatio (2 * N) 0 s * ((2 : ℝ) ^ s * (N : ℝ) ^ s) := by
    simpa only [add_zero] using pureGammaRatio_double_eq_normalized_mul hN 0 s
  have hRankPower : (N : ℝ) ^ (s * (s + 1) / 2) =
      (N : ℝ) ^ (s * (s - 1) / 2) * (N : ℝ) ^ s := by
    rw [← Real.rpow_add hN₀]
    congr 1
    ring
  rw [uspTorusPureMoment_eq_so_mul hN hs, hRankPower, hNorm₀, hNorm₂,
    pureGammaRatio_eq_normalized_mul hN (1 / 2) s, pureGammaRatio_eq_normalized_mul hN 1 s,
    pureGammaRatio_double_eq_normalized_mul hN 1 s]
  field_simp [(hnPow s).ne', (hnPow (s * (s - 1) / 2)).ne', htwo.ne', hD₀.ne', hD₁.ne',
    (pureGammaRatio_pos (show 0 < (1 / 2 : ℝ) by norm_num) hs).ne']

/-- The symplectic pure torus limit follows from the same unitary input. -/
theorem tendsto_uspTorusPureMoment_of_unitaryBarnes
    (hUnitary : UnitaryPureBarnesLimit) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ => uspTorusPureMoment N s / (N : ℝ) ^ (s * (s + 1) / 2))
      atTop (𝓝 (uspBarnesConstant s)) := by
  have hHalf := tendsto_normalizedPureGammaRatio (c := 1 / 2) (by norm_num) hs
  have hZero := tendsto_normalizedPureGammaRatio (c := 0) le_rfl hs
  have hOne := tendsto_normalizedPureGammaRatio (c := 1) zero_le_one hs
  have hD := (hZero.comp tendsto_double_rank).mul (hOne.comp tendsto_double_rank)
  rw [one_mul] at hD
  have hRatio := ((hHalf.mul hZero).mul hOne).div hD one_ne_zero
  simp only [mul_one, div_one] at hRatio
  have h := ((tendsto_soTorusPureMoment_of_unitaryBarnes hUnitary hs).mul hRatio).div_const
    (pureGammaRatio (1 / 2) s * ((2 : ℝ) ^ s) ^ 2)
  rw [mul_one, soBarnesConstant_div_gamma hs] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (uspTorusPureMoment_normalized hN hs).symm

end SymplecticOrthogonal
