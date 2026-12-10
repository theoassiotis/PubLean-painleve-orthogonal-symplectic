module

public import SymplecticOrthogonal.JacobiMonicGamma
public import SymplecticOrthogonal.JacobiPureMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Finite Gamma products for the even orthogonal and symplectic pure moments. -/

open MeasureTheory Finset

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The Gamma ratio for a shift of size `s` at a positive base `z`. -/
def pureGammaRatio (z s : ℝ) : ℝ := Real.Gamma (z + s) / Real.Gamma z

theorem pureGammaRatio_pos {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s) :
    0 < pureGammaRatio z s :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hz)

private theorem prod_range_twice {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∏ j ∈ range n, f (2 * j) * f (2 * j + 1)) = ∏ j ∈ range (2 * n), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      prod_range_succ, prod_range_succ]
    exact (mul_assoc _ _ _).symm

private def jacobiBalanceRatio (c s : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else pureGammaRatio ((j : ℝ) + c) s

private theorem jacobiBalanceRatio_pos {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (j : ℕ) :
    0 < jacobiBalanceRatio c s j := by
  unfold jacobiBalanceRatio
  split
  · norm_num
  · exact pureGammaRatio_pos (by positivity) hs

private theorem jacobiMonicGammaNorm_ratio {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : 0 ≤ s) (j : ℕ) :
    jacobiMonicGammaNorm (a + s) b j / jacobiMonicGammaNorm a b j =
      pureGammaRatio ((j : ℝ) + a + 1) s * jacobiBalanceRatio (a + b + 1) s j /
        (jacobiBalanceRatio (a + b + 1) s (2 * j) *
          jacobiBalanceRatio (a + b + 1) s (2 * j + 1)) := by
  cases j with
  | zero =>
    simp only [jacobiMonicGammaNorm, jacobiBalanceRatio, ite_true, mul_zero,
      zero_add, one_ne_zero, ite_false, mul_one, one_mul, Nat.cast_one, Nat.cast_zero,
      pureGammaRatio]
    simp only [show (1 : ℝ) + (a + b + 1) = a + b + 2 by ring,
      show a + b + 2 + s = a + s + b + 2 by ring]
    field_simp [ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < a + 1)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < b + 1)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < a + b + 2)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < a + s + b + 2))]
    congr 1
    ring
  | succ n =>
    have hJ : 0 < (n.succ : ℝ) := by positivity
    have hJ₁ : n.succ ≠ 0 := Nat.succ_ne_zero _
    simp only [jacobiMonicGammaNorm, jacobiBalanceRatio, hJ₁, mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hJ₁,
      Nat.succ_ne_zero, ite_false, pureGammaRatio, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    -- Align the arguments so that field simplification cancels the unchanged factors.
    push_cast at *
    ring_nf
    field_simp [
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 2 + (n : ℝ))),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 2 + (n : ℝ) + a)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 2 + (n : ℝ) + b)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 2 + (n : ℝ) + a + b)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 3 + 2 * (n : ℝ) + a + b)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 4 + 2 * (n : ℝ) + a + b)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 3 + 2 * (n : ℝ) + a + s + b)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 4 + 2 * (n : ℝ) + a + s + b))]

private theorem jacobiNormalization_ratio_eq_prod (N : ℕ) (hN : 0 < N)
    {a b s : ℝ} (ha : -1 < a) (hb : -1 < b) (hc : 0 ≤ a + b + 1) (hs : 0 ≤ s) :
    jacobiNormalization N (a + s) b / jacobiNormalization N a b =
      ∏ j ∈ range N, pureGammaRatio ((j : ℝ) + a + 1) s /
        pureGammaRatio ((N : ℝ) + j + (a + b + 1)) s := by
  let R := jacobiBalanceRatio (a + b + 1) s
  rw [jacobiNormalization_eq_gammaProduct N (show -1 < a + s by linarith) hb,
    jacobiNormalization_eq_gammaProduct N ha hb, ← prod_div_distrib,
    Fin.prod_univ_eq_prod_range (fun j => jacobiMonicGammaNorm (a + s) b j / jacobiMonicGammaNorm a b j) N]
  simp_rw [jacobiMonicGammaNorm_ratio ha hb hs]
  change (∏ j ∈ range N, pureGammaRatio ((j : ℝ) + a + 1) s * R j /
    (R (2 * j) * R (2 * j + 1))) = _
  rw [prod_div_distrib, prod_mul_distrib, prod_range_twice,
    show 2 * N = N + N by omega, prod_range_add, prod_div_distrib]
  rw [mul_comm (∏ j ∈ range N, R j) (∏ j ∈ range N, R (N + j)),
    mul_div_mul_right _ _ (prod_ne_zero_iff.mpr fun j _ => (jacobiBalanceRatio_pos hc hs j).ne')]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [R, jacobiBalanceRatio, ite_eq_right (show N + j ≠ 0 by omega), Nat.cast_add]

theorem integral_so_torusCharacteristicPower_eq_gammaProduct (N : ℕ) (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ)
      ∂eigenangleLaw N (fun _ => 1)) =
      (4 : ℝ) ^ ((N : ℝ) * s) *
        ∏ j ∈ range N, pureGammaRatio ((j : ℝ) + 1 / 2) s /
          pureGammaRatio ((N : ℝ) + j) s := by
  rw [integral_so_torusCharacteristicPower_eq_normalization N s (by linarith), mul_div_assoc]
  rw [show s - 1 / 2 = -1 / 2 + s by ring,
    jacobiNormalization_ratio_eq_prod N hN (by norm_num) (by norm_num) (by norm_num) hs]
  congr 1
  apply prod_congr rfl
  intro j _
  congr 2 <;> ring

theorem integral_usp_torusCharacteristicPower_eq_gammaProduct (N : ℕ) (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ)
      ∂eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))) =
      (4 : ℝ) ^ ((N : ℝ) * s) *
        ∏ j ∈ range N, pureGammaRatio ((j : ℝ) + 3 / 2) s /
          pureGammaRatio ((N : ℝ) + j + 2) s := by
  rw [integral_usp_torusCharacteristicPower_eq_normalization N s (by linarith), mul_div_assoc]
  rw [add_comm s (1 / 2 : ℝ),
    jacobiNormalization_ratio_eq_prod N hN (by norm_num) (by norm_num) (by norm_num) hs]
  congr 1
  apply prod_congr rfl
  intro j _
  congr 2 <;> ring

private theorem prod_range_shift {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∏ j ∈ range n, f (j + 1)) * f 0 = (∏ j ∈ range n, f j) * f n :=
  (prod_range_succ' f n).symm.trans (prod_range_succ f n)

private theorem prod_range_shift_two {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∏ j ∈ range n, f (j + 2)) * (f 0 * f 1) =
      (∏ j ∈ range n, f j) * (f n * f (n + 1)) := by
  have h₁ := prod_range_shift (fun j => f (j + 1)) n
  calc
    _ = ((∏ j ∈ range n, f ((j + 1) + 1)) * f 1) * f 0 := by ac_rfl
    _ = ((∏ j ∈ range n, f (j + 1)) * f (n + 1)) * f 0 := by rw [h₁]
    _ = ((∏ j ∈ range n, f (j + 1)) * f 0) * f (n + 1) := by ac_rfl
    _ = _ := by rw [prod_range_shift, mul_assoc]

private theorem prod_range_div_succ (f : ℕ → ℝ) (hf : ∀ j, f j ≠ 0) (n : ℕ) :
    (∏ j ∈ range n, f j / f (j + 1)) = f 0 / f n := by
  rw [prod_div_distrib, div_eq_div_iff (prod_ne_zero_iff.mpr fun j _ => hf (j + 1)) (hf n)]
  rw [mul_comm (f 0), prod_range_shift]

private theorem pureGammaRatio_succ {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s) :
    pureGammaRatio (z + 1) s = pureGammaRatio z s * ((z + s) / z) := by
  unfold pureGammaRatio
  rw [show z + 1 + s = (z + s) + 1 by ring, Real.Gamma_add_one (by linarith : z + s ≠ 0),
    Real.Gamma_add_one hz.ne']
  field_simp [hz.ne', (Real.Gamma_pos_of_pos hz).ne']

private theorem pureGammaRatio_duplication {z s : ℝ} (hz : 0 < z) :
    pureGammaRatio z s * pureGammaRatio (z + 1 / 2) s =
      (2 : ℝ) ^ (-2 * s) * pureGammaRatio (2 * z) (2 * s) := by
  unfold pureGammaRatio
  rw [show z + 1 / 2 + s = (z + s) + 1 / 2 by ring, div_mul_div_comm,
    Real.Gamma_mul_Gamma_add_half (z + s), Real.Gamma_mul_Gamma_add_half z,
    show 2 * (z + s) = 2 * z + 2 * s by ring,
    show 1 - (2 * z + 2 * s) = (1 - 2 * z) + (-2 * s) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 - 2 * z)
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp [hp.ne', hπ.ne', (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * z)).ne']

/-- The finite unitary Gamma product used for the Barnes limit. -/
def unitaryPureGammaProduct (N : ℕ) (s : ℝ) : ℝ :=
  ∏ j ∈ range N, pureGammaRatio ((j : ℝ) + 1) (2 * s) /
    pureGammaRatio ((j : ℝ) + 1) s ^ 2

theorem unitaryPureGammaProduct_eq_gammaProduct (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    unitaryPureGammaProduct N s = ∏ j ∈ range N,
      Real.Gamma (2 * s + ((j + 1 : ℕ) : ℝ)) * Real.Gamma ((j + 1 : ℕ) : ℝ) /
        Real.Gamma (s + ((j + 1 : ℕ) : ℝ)) ^ 2 := by
  unfold unitaryPureGammaProduct
  apply prod_congr rfl
  intro j _
  unfold pureGammaRatio
  push_cast
  rw [add_comm (2 * s), add_comm s]
  have hg₀ := (Real.Gamma_pos_of_pos (show 0 < (j : ℝ) + 1 by positivity)).ne'
  have hg₁ := (Real.Gamma_pos_of_pos (show 0 < (j : ℝ) + 1 + s by positivity)).ne'
  field_simp [hg₀, hg₁]

/-- The pure integral on the even orthogonal eigenangle chamber. -/
def soTorusPureMoment (N : ℕ) (s : ℝ) : ℝ :=
  ∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ) ∂eigenangleLaw N (fun _ => 1)

/-- The pure integral on the symplectic eigenangle chamber. -/
def uspTorusPureMoment (N : ℕ) (s : ℝ) : ℝ :=
  ∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ)
    ∂eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))

theorem soTorusPureMoment_pos {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    0 < soTorusPureMoment N s := by
  rw [soTorusPureMoment, integral_so_torusCharacteristicPower_eq_gammaProduct N hN hs]
  refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (prod_pos fun j _ => ?_)
  exact div_pos (pureGammaRatio_pos (by positivity) hs)
    (pureGammaRatio_pos (by positivity) hs)

theorem uspTorusPureMoment_eq_so_mul {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    uspTorusPureMoment N s = soTorusPureMoment N s *
      (pureGammaRatio ((N : ℝ) + 1 / 2) s / pureGammaRatio (1 / 2) s *
        (pureGammaRatio (N : ℝ) s * pureGammaRatio ((N : ℝ) + 1) s /
          (pureGammaRatio (2 * (N : ℝ)) s * pureGammaRatio (2 * (N : ℝ) + 1) s))) := by
  rw [uspTorusPureMoment, soTorusPureMoment,
    integral_usp_torusCharacteristicPower_eq_gammaProduct N hN hs,
    integral_so_torusCharacteristicPower_eq_gammaProduct N hN hs, prod_div_distrib, prod_div_distrib]
  let f (j : ℕ) := pureGammaRatio ((j : ℝ) + 1 / 2) s
  let g (j : ℕ) := pureGammaRatio ((N : ℝ) + j) s
  have hf (j : ℕ) : 0 < f j := pureGammaRatio_pos (by positivity) hs
  have hg (j : ℕ) : 0 < g j := pureGammaRatio_pos (by positivity) hs
  have h3 : pureGammaRatio (2 * (N : ℝ)) s = g N := by unfold g; congr 1; ring
  have h4 : pureGammaRatio (2 * (N : ℝ) + 1) s = g (N + 1) := by
    unfold g
    push_cast
    congr 1
    ring
  have hf₀ : pureGammaRatio (1 / 2) s = f 0 := by simp [f]
  have hg₀ : pureGammaRatio (N : ℝ) s = g 0 := by simp [g]
  have hg₁ : pureGammaRatio ((N : ℝ) + 1) s = g 1 := by simp [g]
  rw [h3, h4, hf₀, hg₀, hg₁]
  change (4 : ℝ) ^ ((N : ℝ) * s) *
      ((∏ j ∈ range N, pureGammaRatio ((j : ℝ) + 3 / 2) s) /
        ∏ j ∈ range N, pureGammaRatio ((N : ℝ) + j + 2) s) =
    (4 : ℝ) ^ ((N : ℝ) * s) * ((∏ j ∈ range N, f j) / ∏ j ∈ range N, g j) *
      (f N / f 0 * (g 0 * g 1 / (g N * g (N + 1))))
  have hAf : (∏ j ∈ range N, pureGammaRatio ((j : ℝ) + 3 / 2) s) =
      (∏ j ∈ range N, f j) * f N / f 0 := by
    rw [← prod_range_shift f, mul_div_cancel_right₀ _ (hf 0).ne']
    apply prod_congr rfl
    intro j _
    unfold f
    push_cast
    congr 1
    ring
  have hBg : (∏ j ∈ range N, pureGammaRatio ((N : ℝ) + j + 2) s) =
      (∏ j ∈ range N, g j) * (g N * g (N + 1)) / (g 0 * g 1) := by
    rw [← prod_range_shift_two g, mul_div_cancel_right₀ _ (mul_pos (hg 0) (hg 1)).ne']
    apply prod_congr rfl
    intro j _
    unfold g
    push_cast
    congr 1
    ring
  rw [hAf, hBg]
  have hG : (∏ j ∈ range N, g j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => (hg j).ne'
  field_simp [(hf 0).ne', (hg 0).ne', (hg 1).ne', (hg N).ne', (hg (N + 1)).ne', hG]

private theorem pureGammaRatio_double_div_succ {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s) :
    pureGammaRatio (2 * z) (2 * s) / pureGammaRatio (2 * z + 1) (2 * s) =
      pureGammaRatio z s / pureGammaRatio (z + 1) s := by
  rw [pureGammaRatio_succ (z := 2 * z) (by positivity) (by positivity),
    pureGammaRatio_succ hz hs]
  field_simp [hz.ne', (pureGammaRatio_pos hz hs).ne',
    (pureGammaRatio_pos (show 0 < 2 * z by positivity) (show 0 ≤ 2 * s by positivity)).ne',
    (show z + s ≠ 0 by positivity), (show 2 * z + 2 * s ≠ 0 by positivity)]

theorem soTorusPureMoment_sq_eq_unitary {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    soTorusPureMoment N s ^ 2 = unitaryPureGammaProduct (2 * N) s *
      (pureGammaRatio (1 / 2) s / pureGammaRatio ((N : ℝ) + 1 / 2) s) *
      (pureGammaRatio (2 * (N : ℝ)) s / pureGammaRatio (N : ℝ) s) ^ 2 := by
  let H (j : ℕ) := pureGammaRatio ((j : ℝ) + 1 / 2) s
  let J (j : ℕ) := pureGammaRatio ((j : ℝ) + 1) s
  let D (j : ℕ) := pureGammaRatio ((N : ℝ) + j) s
  let K (j : ℕ) := pureGammaRatio ((j : ℝ) + 1) (2 * s)
  let A := ∏ j ∈ range N, J j
  let B := ∏ j ∈ range N, D j
  let C := ∏ j ∈ range N, D (j + 1)
  let E := ∏ j ∈ range N, K (2 * j)
  let F := ∏ j ∈ range (2 * N), K j
  have hA : 0 < A := prod_pos fun j _ => pureGammaRatio_pos (by positivity) hs
  have hB : 0 < B := prod_pos fun j _ => pureGammaRatio_pos (by positivity) hs
  have hC : 0 < C := prod_pos fun j _ => pureGammaRatio_pos (by positivity) hs
  have hF : 0 < F := prod_pos fun j _ => pureGammaRatio_pos (by positivity) (by positivity)
  have hH (j : ℕ) : 0 < H j := pureGammaRatio_pos (by positivity) hs
  have hD (j : ℕ) : 0 < D j := pureGammaRatio_pos (by positivity) hs
  have hK (j : ℕ) : 0 < K j := pureGammaRatio_pos (by positivity) (by positivity)
  have hdup (j : ℕ) : H j * J j = (2 : ℝ) ^ (-2 * s) * K (2 * j) := by
    have hx : (j : ℝ) + 1 / 2 + 1 / 2 = (j : ℝ) + 1 := by ring
    have hy : 2 * ((j : ℝ) + 1 / 2) = ((2 * j : ℕ) : ℝ) + 1 := by push_cast; ring
    simpa only [H, J, K, hx, hy] using
      pureGammaRatio_duplication (z := (j : ℝ) + 1 / 2) (s := s) (by positivity)
  have hdupProd : (∏ j ∈ range N, H j) * A = (2 : ℝ) ^ ((-2 * s) * (N : ℝ)) * E := by
    unfold A E
    rw [← prod_mul_distrib]
    simp_rw [hdup, prod_mul_distrib, prod_const, card_range,
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hscale : (4 : ℝ) ^ ((N : ℝ) * s) * (2 : ℝ) ^ ((-2 * s) * (N : ℝ)) = 1 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show 2 * ((N : ℝ) * s) + (-2 * s * (N : ℝ)) = 0 by ring, Real.rpow_zero]
  have hSo : soTorusPureMoment N s = E / (A * B) := by
    rw [soTorusPureMoment, integral_so_torusCharacteristicPower_eq_gammaProduct N hN hs, prod_div_distrib]
    change (4 : ℝ) ^ ((N : ℝ) * s) * ((∏ j ∈ range N, H j) / B) = E / (A * B)
    apply (eq_div_iff (mul_ne_zero hA.ne' hB.ne')).mpr
    calc
      _ = (4 : ℝ) ^ ((N : ℝ) * s) * ((∏ j ∈ range N, H j) * A) := by
        field_simp [hB.ne']
      _ = E := by rw [hdupProd, ← mul_assoc, hscale, one_mul]
  have hCeq : C / B = D N / D 0 := by
    apply (div_eq_div_iff hB.ne' (hD 0).ne').mpr
    rw [mul_comm (D N) B]
    exact prod_range_shift D N
  have hPair (j : ℕ) : K (2 * j) / K (2 * j + 1) = H j / H (j + 1) := by
    have hx : 2 * ((j : ℝ) + 1 / 2) = ((2 * j : ℕ) : ℝ) + 1 := by push_cast; ring
    have hy : ((2 * j : ℕ) : ℝ) + 1 + 1 = ((2 * j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hz : (j : ℝ) + 1 / 2 + 1 = ((j + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
    simpa only [H, K, hx, hy, hz] using
      pureGammaRatio_double_div_succ (z := (j : ℝ) + 1 / 2) (by positivity) hs
  have hE : E ^ 2 = F * (H 0 / H N) := by
    rw [mul_comm F]
    apply (div_eq_iff hF.ne').mp
    unfold E F
    rw [← prod_pow, ← prod_range_twice K, ← prod_div_distrib]
    calc
      _ = ∏ j ∈ range N, K (2 * j) / K (2 * j + 1) := by
        apply prod_congr rfl
        intro j _
        field_simp [(hK (2 * j)).ne', (hK (2 * j + 1)).ne']
      _ = _ := by simp_rw [hPair]; exact prod_range_div_succ H (fun j => (hH j).ne') N
  have hU : unitaryPureGammaProduct (2 * N) s = F / (A * C) ^ 2 := by
    unfold unitaryPureGammaProduct
    rw [prod_div_distrib, prod_pow]
    change F / (∏ j ∈ range (2 * N), J j) ^ 2 = _
    have htail : (∏ j ∈ range N, J (N + j)) = C := by
      apply prod_congr rfl
      intro j _
      unfold J D
      push_cast
      congr 1
      ring
    rw [show 2 * N = N + N by omega, prod_range_add, htail]
  rw [hSo, hU]
  have hDN : D N = pureGammaRatio (2 * (N : ℝ)) s := by unfold D; congr 1; ring
  have hD0 : D 0 = pureGammaRatio (N : ℝ) s := by simp [D]
  have hH0 : H 0 = pureGammaRatio (1 / 2) s := by simp [H]
  rw [← hDN, ← hD0, ← hH0, ← hCeq]
  change (E / (A * B)) ^ 2 = F / (A * C) ^ 2 * (H 0 / H N) * (C / B) ^ 2
  rw [div_pow E, hE]
  field_simp [hA.ne', hB.ne', hC.ne', (hH N).ne']

theorem pureGammaRatio_half_mul_two_sq {s : ℝ} (hs : 0 ≤ s) :
    pureGammaRatio (1 / 2) s * ((2 : ℝ) ^ s) ^ 2 =
      Real.Gamma (1 + 2 * s) / Real.Gamma (1 + s) := by
  have hdup := pureGammaRatio_duplication (z := 1 / 2) (s := s) (by norm_num)
  norm_num only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hdup
  have hscale : ((2 : ℝ) ^ s) ^ 2 * (2 : ℝ) ^ (-2 * s) = 1 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show s * (2 : ℕ) + -2 * s = 0 by push_cast; ring, Real.rpow_zero]
  have h : pureGammaRatio (1 / 2) s * ((2 : ℝ) ^ s) ^ 2 =
      pureGammaRatio 1 (2 * s) / pureGammaRatio 1 s := by
    apply (eq_div_iff (pureGammaRatio_pos zero_lt_one hs).ne').mpr
    calc
      _ = ((2 : ℝ) ^ s) ^ 2 * (pureGammaRatio (1 / 2) s * pureGammaRatio 1 s) := by ring
      _ = _ := by rw [hdup, ← mul_assoc, hscale, one_mul]
  simpa only [pureGammaRatio, Real.Gamma_one, div_one] using h

end SymplecticOrthogonal
