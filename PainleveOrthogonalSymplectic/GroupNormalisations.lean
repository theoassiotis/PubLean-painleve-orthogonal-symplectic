import PainleveOrthogonalSymplectic.GroupJacobi
import SymplecticOrthogonal.BarnesPortfolio
import JointMoments.BarnesShift

/-! Haar pure-moment asymptotics on the full ranges of Theorem 1.3. -/

set_option autoImplicit false

open Filter Finset SymplecticOrthogonal
open scoped Topology

open private jacobiMonicGammaNorm_ratio jacobiBalanceRatio prod_range_twice
  from SymplecticOrthogonal.JacobiPureGammaProducts

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem prod_range_add_eq_gamma_ratio (z : ℝ) (hz : 0 < z) (n : ℕ) :
    (∏ j ∈ range n, ((j : ℝ) + z)) = Real.Gamma ((n : ℝ) + z) / Real.Gamma z := by
  induction n with
  | zero => simp [(Real.Gamma_pos_of_pos hz).ne']
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.cast_succ,
      show (n : ℝ) + 1 + z = ((n : ℝ) + z) + 1 by ring,
      Real.Gamma_add_one (by positivity : 0 < (n : ℝ) + z).ne']
    ring

private theorem pureGammaRatio_one (z : ℝ) (hz : 0 < z) :
    pureGammaRatio z 1 = z := by
  rw [pureGammaRatio, Real.Gamma_add_one hz.ne', mul_div_cancel_right₀ _
    (Real.Gamma_pos_of_pos hz).ne']

/-- The first endpoint shift of the ordered Jacobi normalizer.
Only the actual beta integrability range is needed. -/
private theorem jacobiNormalization_shift_left {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    jacobiNormalization N (a + 1) b / jacobiNormalization N a b =
      Real.Gamma ((N : ℝ) + a + 1) * Real.Gamma ((N : ℝ) + a + b + 1) /
      (Real.Gamma (a + 1) * Real.Gamma (2 * (N : ℝ) + a + b + 1)) := by
  let c : ℝ := a + b + 1
  let R := jacobiBalanceRatio c 1
  have hRc (j : ℕ) (hj : 0 < j) : 0 < (j : ℝ) + c := by
    have hJ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [c]
    linarith
  have hR (j : ℕ) : 0 < R j := by
    by_cases hj : j = 0
    · simp [R, jacobiBalanceRatio, hj]
    · simpa only [R, jacobiBalanceRatio, ite_eq_right hj] using
        pureGammaRatio_pos (hRc j (Nat.pos_of_ne_zero hj)) (by norm_num : (0 : ℝ) ≤ 1)
  have hprod : jacobiNormalization N (a + 1) b / jacobiNormalization N a b =
      ∏ j ∈ range N, ((j : ℝ) + (a + 1)) / ((N : ℝ) + j + c) := by
    rw [jacobiNormalization_eq_gammaProduct N (show -1 < a + 1 by linarith) hb,
      jacobiNormalization_eq_gammaProduct N ha hb, ← prod_div_distrib,
      Fin.prod_univ_eq_prod_range (fun j => jacobiMonicGammaNorm (a + 1) b j /
        jacobiMonicGammaNorm a b j) N]
    simp_rw [jacobiMonicGammaNorm_ratio ha hb (by norm_num : (0 : ℝ) ≤ 1)]
    change (∏ j ∈ range N, pureGammaRatio ((j : ℝ) + a + 1) 1 * R j /
      (R (2 * j) * R (2 * j + 1))) = _
    rw [prod_div_distrib, prod_mul_distrib, prod_range_twice,
      show 2 * N = N + N by omega, prod_range_add, prod_div_distrib]
    rw [mul_comm (∏ j ∈ range N, R j) (∏ j ∈ range N, R (N + j)),
      mul_div_mul_right _ _ (prod_ne_zero_iff.mpr fun j _ => (hR j).ne')]
    congr 1
    · apply prod_congr rfl
      intro j _
      rw [pureGammaRatio_one _ (by linarith [Nat.cast_nonneg (α := ℝ) j])]
      ring
    · apply prod_congr rfl
      intro j _
      have hj : 0 < N + j := by omega
      rw [show R (N + j) = pureGammaRatio ((↑(N + j) : ℝ) + c) 1 by
        simp only [R, jacobiBalanceRatio, ite_eq_right hj.ne']]
      rw [pureGammaRatio_one _ (hRc _ hj), Nat.cast_add]
  rw [hprod, prod_div_distrib, prod_range_add_eq_gamma_ratio _ (by linarith : 0 < a + 1)]
  have hd (j : ℕ) : (N : ℝ) + j + c = (j : ℝ) + ((N : ℝ) + c) := by ring
  simp_rw [hd]
  rw [prod_range_add_eq_gamma_ratio _ (hRc N hN), div_div_div_comm]
  dsimp [c]
  ring_nf
  simp only [inv_inv]
  ring

private theorem jacobiNormalization_swap (N : ℕ) {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    jacobiNormalization N a b = jacobiNormalization N b a := by
  rw [jacobiNormalization_eq_gammaProduct N ha hb, jacobiNormalization_eq_gammaProduct N hb ha]
  refine prod_congr rfl fun j _ => ?_
  unfold jacobiMonicGammaNorm
  split <;> ring_nf

private theorem jacobiNormalization_shift_right {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    jacobiNormalization N a (b + 1) / jacobiNormalization N a b =
      Real.Gamma ((N : ℝ) + b + 1) * Real.Gamma ((N : ℝ) + a + b + 1) /
      (Real.Gamma (b + 1) * Real.Gamma (2 * (N : ℝ) + a + b + 1)) := by
  rw [jacobiNormalization_swap N ha (by linarith : -1 < b + 1),
    jacobiNormalization_swap N ha hb, jacobiNormalization_shift_left hN hb ha]
  ring_nf

private theorem tendsto_gamma_normalized_of_pos {c t : ℝ} (hc : 0 < c) (hct : 0 < c + t) :
    Tendsto (fun N : ℕ => Real.Gamma ((N : ℝ) + c + t) /
      Real.Gamma ((N : ℝ) + c) / (N : ℝ) ^ t) atTop (𝓝 1) := by
  have h1 := InverseWishart.tendsto_gammaFactorialRatio (c + t - 1) (by linarith)
  have h2 := InverseWishart.tendsto_gammaFactorialRatio (c - 1) (by linarith)
  have H := h1.div h2 one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hg : 0 < Real.Gamma ((N : ℝ) + c) := Real.Gamma_pos_of_pos (by linarith)
  change (Real.Gamma ((N : ℝ) + (c + t - 1) + 1) / (N.factorial * (N : ℝ) ^ (c + t - 1))) /
      (Real.Gamma ((N : ℝ) + (c - 1) + 1) / (N.factorial * (N : ℝ) ^ (c - 1))) = _
  rw [show (N : ℝ) + (c + t - 1) + 1 = (N : ℝ) + c + t by ring,
    show (N : ℝ) + (c - 1) + 1 = (N : ℝ) + c by ring,
    show c + t - 1 = (c - 1) + t by ring, Real.rpow_add hp]
  have hf : (N.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hg.ne', hf, (Real.rpow_pos_of_pos hp (c - 1)).ne',
    (Real.rpow_pos_of_pos hp t).ne']

private theorem tendsto_gamma_normalized {c t : ℝ} (hc : -1 < c) (hct : -1 < c + t) :
    Tendsto (fun N : ℕ => Real.Gamma ((N : ℝ) + c + t) /
      Real.Gamma ((N : ℝ) + c) / (N : ℝ) ^ t) atTop (𝓝 1) := by
  have hGamma := tendsto_gamma_normalized_of_pos (c := c + 1) (t := t) (by linarith) (by linarith)
  have hnum : Tendsto (fun N : ℕ => 1 + c / (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).const_add 1
  have hden : Tendsto (fun N : ℕ => 1 + (c + t) / (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c + t)).const_add 1
  have H := hGamma.mul (hnum.div hden one_ne_zero)
  simp only [div_one, mul_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hX : 0 < (N : ℝ) + c := by linarith
  have hY : 0 < (N : ℝ) + c + t := by linarith
  change (Real.Gamma ((N : ℝ) + (c + 1) + t) / Real.Gamma ((N : ℝ) + (c + 1)) / (N : ℝ) ^ t) *
       ((1 + c / (N : ℝ)) / (1 + (c + t) / (N : ℝ))) = _
  have hZ : 1 + (c + t) / (N : ℝ) ≠ 0 := by
    rw [← div_self hN₀.ne', ← add_div]
    exact (div_pos (by linarith) hN₀).ne'
  rw [show (N : ℝ) + (c + 1) + t = ((N : ℝ) + c + t) + 1 by ring,
    show (N : ℝ) + (c + 1) = ((N : ℝ) + c) + 1 by ring,
    Real.Gamma_add_one hY.ne', Real.Gamma_add_one hX.ne']
  field_simp [hN₀.ne', hX.ne', hY.ne', hZ, (Real.Gamma_pos_of_pos hX).ne',
    (Real.rpow_pos_of_pos hN₀ t).ne']
  calc
    _ = ((N : ℝ) + c + t) * ((N : ℝ) + c + t)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ hY.ne'

private theorem barnes_add_one {x : ℝ} (hx : 0 < x) :
    barnesG (x + 1) = Real.Gamma x * barnesG x := by
  simpa only [barnesG, JointMoments.barnesG, JointMoments.logBarnesGOneAdd] using
    JointMoments.barnesG_add_one hx

private theorem barnes_pos (x : ℝ) : 0 < barnesG x := Real.exp_pos _

private theorem gamma_duplication_ratio (x : ℝ) :
    Real.Gamma (2 * x) =
      (2 : ℝ) ^ (2 * x - 1) * (Real.Gamma x * Real.Gamma (x + 1 / 2)) / Real.sqrt Real.pi := by
  have hπ := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.Gamma_mul_Gamma_add_half, ← mul_assoc, ← mul_assoc,
    mul_comm ((2 : ℝ) ^ (2 * x - 1)) (Real.Gamma (2 * x)),
    mul_assoc (Real.Gamma (2 * x)), mul_assoc (Real.Gamma (2 * x)),
    ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
    show 2 * x - 1 + (1 - 2 * x) = 0 by ring, Real.rpow_zero, one_mul,
    mul_div_cancel_right₀ _ hπ]


private theorem gamma_half_step (x : ℝ) (hx : 0 < x) :
    Real.Gamma x * Real.Gamma (x + 1 / 2) /
      (Real.Gamma (1 / 2) * Real.Gamma (2 * x)) = (2 : ℝ) ^ (1 - 2 * x) := by
  rw [Real.Gamma_mul_Gamma_add_half, Real.Gamma_one_half_eq]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * x)).ne']

private theorem four_rpow (x : ℝ) : (4 : ℝ) ^ x = (2 : ℝ) ^ (2 * x) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) by norm_num [Real.rpow_natCast],
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private def rankGammaRatio (N : ℕ) (c d s : ℝ) : ℝ :=
  pureGammaRatio ((N : ℝ) + c) s / pureGammaRatio (2 * (N : ℝ) + d) s

private theorem tendsto_rankGammaRatio {c d s : ℝ} (hc : -1 < c) (hcs : -1 < c + s)
    (hd : -1 < d) (hds : -1 < d + s) :
    Tendsto (fun N : ℕ => rankGammaRatio N c d s) atTop (𝓝 ((2 : ℝ) ^ (-s))) := by
  have hx := tendsto_gamma_normalized hc hcs
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun N => by dsimp; omega) tendsto_id
  have hy := (tendsto_gamma_normalized hd hds).comp hdouble
  have H := (hx.div hy one_ne_zero).const_mul ((2 : ℝ) ^ (-s))
  simp only [div_one, mul_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := by positivity
  change (2 : ℝ) ^ (-s) *
      (pureGammaRatio ((N : ℝ) + c) s / (N : ℝ) ^ s /
        (pureGammaRatio (((2 * N : ℕ) : ℝ) + d) s / (((2 * N : ℕ) : ℝ) ^ s))) = _
  simp only [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)]
  have hD : 0 < pureGammaRatio (2 * (N : ℝ) + d) s := by
    unfold pureGammaRatio
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  rw [rankGammaRatio, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s).ne',
    (Real.rpow_pos_of_pos hN₀ s).ne', hD.ne']

private def soStepConstant (s : ℝ) : ℝ :=
  2 * Real.Gamma (1 / 2) / Real.Gamma (s + 1 / 2)

private def soStep (N : ℕ) (s : ℝ) : ℝ :=
  soStepConstant s *
    (pureGammaRatio (N : ℝ) s / (N : ℝ) ^ s) * rankGammaRatio N (1 / 2) 0 s

private theorem soStep_pos_limit {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    0 < soStepConstant s * (2 : ℝ) ^ (-s) := by
  unfold soStepConstant
  positivity [Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num),
    Real.Gamma_pos_of_pos (show 0 < s + 1 / 2 by linarith)]

private theorem tendsto_soStep {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    Tendsto (fun N : ℕ => soStep N s) atTop (𝓝 (soStepConstant s * (2 : ℝ) ^ (-s))) := by
  have hx := tendsto_gamma_normalized (c := 0) (t := s) (by norm_num) (by linarith)
  have hy := tendsto_rankGammaRatio (c := 1 / 2) (d := 0) (s := s)
    (by norm_num) (by linarith) (by norm_num) (by linarith)
  simpa [soStep, pureGammaRatio, mul_assoc] using (hx.const_mul (soStepConstant s)).mul hy

private theorem soPureMoment_step {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    soPureMoment N (s + 1) =
      soPureMoment N s * ((N : ℝ) ^ s * soStep N s) := by
  let n : ℝ := N
  have hn : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast (show 1 ≤ N from hN)
  have ha : -1 < s - 1 / 2 := by linarith
  have hb : -1 < (-1 / 2 : ℝ) := by norm_num
  have hz := (jacobiNormalization_pos N ha hb).ne'
  have hT : jacobiNormalization N (s + 1 - 1 / 2) (-1 / 2) =
      Real.Gamma (n + s + 1 / 2) * Real.Gamma (n + s) /
        (Real.Gamma (s + 1 / 2) * Real.Gamma (2 * n + s)) *
          jacobiNormalization N (s - 1 / 2) (-1 / 2) := by
    have H := (div_eq_iff hz).mp (jacobiNormalization_shift_left hN ha hb)
    convert H using 1 <;> (try dsimp only [n]) <;> ring_nf
  have hHalf₀ : Real.Gamma (n + 1 / 2) * Real.Gamma n =
      (2 : ℝ) ^ (1 - 2 * n) * (Real.Gamma (1 / 2) * Real.Gamma (2 * n)) := by
    have hp : 0 < Real.Gamma (1 / 2) * Real.Gamma (2 * n) := by
      exact mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by linarith))
    exact (div_eq_iff hp.ne').mp (by rw [mul_comm]; exact gamma_half_step n (by linarith))
  have hScale : (4 : ℝ) ^ n * (2 : ℝ) ^ (1 - 2 * n) = 2 := by
    rw [four_rpow, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
      show 2 * n + (1 - 2 * n) = 1 by ring, Real.rpow_one]
  have hHalfScale : (4 : ℝ) ^ n * (Real.Gamma (n + 1 / 2) * Real.Gamma n) =
      2 * (Real.Gamma (1 / 2) * Real.Gamma (2 * n)) := by
    rw [hHalf₀, ← mul_assoc, hScale]
  have hG (x : ℝ) (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  rw [soPureMoment_eq_jacobiNormalization hN (show -(1 / 2 : ℝ) < s + 1 by linarith),
    soPureMoment_eq_jacobiNormalization hN hs, hT,
    show (N : ℝ) * (s + 1) = (N : ℝ) * s + n by dsimp [n]; ring,
    Real.rpow_add (by norm_num : 0 < (4 : ℝ))]
  have hfactor : (4 : ℝ) ^ n *
      (Real.Gamma (n + s + 1 / 2) * Real.Gamma (n + s) /
        (Real.Gamma (s + 1 / 2) * Real.Gamma (2 * n + s))) =
        (N : ℝ) ^ s * soStep N s := by
    have hncast : (N : ℝ) = n := rfl
    rw [soStep, rankGammaRatio, soStepConstant, pureGammaRatio, pureGammaRatio, pureGammaRatio,
      hncast, add_zero, show n + 1 / 2 + s = n + s + 1 / 2 by ring]
    field_simp [hG (n + 1 / 2) (by linarith), hG n (by linarith), hG (2 * n) (by linarith),
      hG (2 * n + s) (by linarith), hG (s + 1 / 2) (by linarith),
      (Real.rpow_pos_of_pos (by linarith : 0 < n) s).ne']
    linear_combination (norm := ring_nf) (Real.Gamma (n + s + 1 / 2) * Real.Gamma (n + s) /
      (Real.Gamma (s + 1 / 2) * Real.Gamma (2 * n + s))) * hHalfScale
  rw [← hfactor]
  ring

private theorem uspPureMoment_eq_so_shift {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : -(3 / 2 : ℝ) < s) :
    uspPureMoment N s = soPureMoment N (s + 1) * (rankGammaRatio N 1 1 s / 2) := by
  let n : ℝ := N
  have hn : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast (show 1 ≤ N from hN)
  have ha : -1 < s + 1 / 2 := by linarith
  have hb : -1 < (-1 / 2 : ℝ) := by norm_num
  have hb' : -1 < (1 / 2 : ℝ) := by norm_num
  have hZ₁₀ := (jacobiNormalization_pos N hb hb).ne'
  have hZ₂₁ := (jacobiNormalization_pos N hb' hb).ne'
  have hZ₂₀ := (jacobiNormalization_pos N hb' hb').ne'
  have hHalf₀ : jacobiNormalization N (1 / 2) (-1 / 2) =
      (2 : ℝ) ^ (1 - 2 * n) * jacobiNormalization N (-1 / 2) (-1 / 2) := by
    have hshift := jacobiNormalization_shift_left hN hb hb
    have Hd : jacobiNormalization N (1 / 2) (-1 / 2) / jacobiNormalization N (-1 / 2) (-1 / 2) =
        Real.Gamma (n + 1 / 2) * Real.Gamma n / (Real.Gamma (1 / 2) * Real.Gamma (2 * n)) := by
      convert hshift using 1 <;> (try dsimp only [n]) <;> ring_nf
    apply (div_eq_iff hZ₁₀).mp
    rw [Hd, mul_comm (Real.Gamma (n + 1 / 2))]
    exact gamma_half_step n (by linarith)
  have hHalf₁ : jacobiNormalization N (1 / 2) (1 / 2) =
      (2 : ℝ) ^ (-2 * n) * jacobiNormalization N (1 / 2) (-1 / 2) := by
    have hshift := jacobiNormalization_shift_right hN hb' hb
    have Hd : jacobiNormalization N (1 / 2) (1 / 2) / jacobiNormalization N (1 / 2) (-1 / 2) =
        Real.Gamma (n + 1 / 2) * Real.Gamma (n + 1) /
          (Real.Gamma (1 / 2) * Real.Gamma (2 * n + 1)) := by
      convert hshift using 1 <;> (try dsimp only [n]) <;> ring_nf
    apply (div_eq_iff hZ₂₁).mp
    rw [Hd]
    convert gamma_half_step (n + 1 / 2) (by linarith) using 1 <;> ring_nf
  have hA : jacobiNormalization N (s + 1 / 2) (1 / 2) =
      (2 : ℝ) ^ (-2 * n) * rankGammaRatio N 1 1 s *
        jacobiNormalization N (s + 1 / 2) (-1 / 2) := by
    have hshift := jacobiNormalization_shift_right hN ha hb
    have hZ := (jacobiNormalization_pos N ha hb).ne'
    have hL : jacobiNormalization N (s + 1 / 2) (1 / 2) /
        jacobiNormalization N (s + 1 / 2) (-1 / 2) =
        Real.Gamma (n + 1 / 2) * Real.Gamma (n + 1 + s) /
          (Real.Gamma (1 / 2) * Real.Gamma (2 * n + 1 + s)) := by
      convert hshift using 1 <;> (try dsimp only [n]) <;> ring_nf
    apply (div_eq_iff hZ).mp
    rw [hL, rankGammaRatio, pureGammaRatio, pureGammaRatio]
    change _ =
      (2 : ℝ) ^ (-2 * n) * ((Real.Gamma (n + 1 + s) / Real.Gamma (n + 1)) /
        (Real.Gamma (2 * n + 1 + s) / Real.Gamma (2 * n + 1)))
    have H0 := gamma_half_step (n + 1 / 2) (by linarith)
    have hR (x : ℝ) (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    have H1 : Real.Gamma (n + 1 / 2) * Real.Gamma (n + 1) =
        (2 : ℝ) ^ (-2 * n) * (Real.Gamma (1 / 2) * Real.Gamma (2 * n + 1)) := by
      apply (div_eq_iff (mul_ne_zero (hR _ (by norm_num)) (hR _ (by linarith)))).mp
      convert H0 using 1 <;> ring_nf
    field_simp [hR (1 / 2) (by norm_num), hR (n + 1) (by linarith),
      hR (2 * n + 1) (by linarith), hR (2 * n + 1 + s) (by linarith)]
    linear_combination (norm := ring_nf) (Real.Gamma (n + 1 + s) / Real.Gamma (2 * n + 1 + s)) * H1
  rw [uspPureMoment_eq_jacobiNormalization hN hs,
    soPureMoment_eq_jacobiNormalization hN (show -(1 / 2 : ℝ) < s + 1 by linarith),
    show s + 1 - 1 / 2 = s + 1 / 2 by ring, hA, hHalf₁, hHalf₀,
    show (N : ℝ) * (s + 1) = (N : ℝ) * s + n by dsimp [n]; ring,
    Real.rpow_add (by norm_num : 0 < (4 : ℝ))]
  have hScale : (4 : ℝ) ^ n * (2 : ℝ) ^ (1 - 2 * n) = 2 := by
    rw [four_rpow, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
      show 2 * n + (1 - 2 * n) = 1 by ring, Real.rpow_one]
  field_simp [hZ₁₀, (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) (-2 * n)).ne',
    (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) (1 - 2 * n)).ne']
  linear_combination (norm := ring_nf) -(rankGammaRatio N 1 1 s *
    jacobiNormalization N (s + 1 / 2) (-1 / 2) /
      jacobiNormalization N (-1 / 2) (-1 / 2)) * hScale


private theorem two_rpow_sq (x : ℝ) : ((2 : ℝ) ^ x) ^ 2 = (2 : ℝ) ^ (2 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  norm_num [mul_comm]

private theorem soBarnesConstant_pos {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    0 < soBarnesConstant s := by
  simp only [soBarnesConstant, Real.rpow_eq_pow]
  positivity [barnes_pos (1 + s), barnes_pos (1 + 2 * s),
    Real.Gamma_pos_of_pos (show 0 < 1 + s by linarith),
    Real.Gamma_pos_of_pos (show 0 < 1 + 2 * s by linarith)]

private theorem soBarnesConstant_square {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    (soBarnesConstant s) ^ 2 = (2 : ℝ) ^ (s ^ 2) * barnesG (1 + s) ^ 2 *
      Real.Gamma (1 + 2 * s) / (barnesG (1 + 2 * s) * Real.Gamma (1 + s)) := by
  have h₁ := Real.Gamma_pos_of_pos (show 0 < 1 + s by linarith)
  have h₂ := Real.Gamma_pos_of_pos (show 0 < 1 + 2 * s by linarith)
  simp only [soBarnesConstant, Real.rpow_eq_pow]
  rw [div_pow, mul_pow, mul_pow, two_rpow_sq, Real.sq_sqrt h₂.le,
    Real.sq_sqrt ((mul_pos (barnes_pos _) h₁).le), show 2 * (s ^ 2 / 2) = s ^ 2 by ring]

private theorem uspConstant_pos {s : ℝ} (hs : -(3 / 2 : ℝ) < s) :
    0 < uspConstant s := by
  simp only [uspConstant, Real.rpow_eq_pow]
  positivity [barnes_pos (2 + s), barnes_pos (3 + 2 * s), Real.pi_pos,
    Real.Gamma_pos_of_pos (show 0 < s + 3 / 2 by linarith)]

private theorem uspConstant_square {s : ℝ} (hs : -(3 / 2 : ℝ) < s) :
    (uspConstant s) ^ 2 = (2 : ℝ) ^ (s ^ 2) *
      (barnesG (2 + s) ^ 2 / barnesG (3 + 2 * s) *
        ((2 : ℝ) ^ (2 * s + 1) * Real.Gamma (s + 3 / 2) / Real.sqrt Real.pi)) := by
  have hArg : 0 ≤ barnesG (2 + s) ^ 2 / barnesG (3 + 2 * s) *
      ((2 : ℝ) ^ (2 * s + 1) * Real.Gamma (s + 3 / 2) / Real.sqrt Real.pi) := by
    positivity [barnes_pos (3 + 2 * s), Real.pi_pos,
      Real.Gamma_pos_of_pos (show 0 < s + 3 / 2 by linarith)]
  simp only [uspConstant, Real.rpow_eq_pow]
  rw [mul_pow, two_rpow_sq, Real.sq_sqrt hArg, show 2 * (s ^ 2 / 2) = s ^ 2 by ring]

private theorem soStep_limit_eq_gamma {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    soStepConstant s * (2 : ℝ) ^ (-s) =
      (2 : ℝ) ^ (s + 1) * Real.Gamma (1 + s) / Real.Gamma (1 + 2 * s) := by
  have hDup : Real.Gamma (1 + 2 * s) =
      (2 : ℝ) ^ (2 * s) * (Real.Gamma (s + 1 / 2) * Real.Gamma (1 + s)) / Real.sqrt Real.pi := by
    convert gamma_duplication_ratio (s + 1 / 2) using 1 <;> ring_nf
  have hPow : (2 : ℝ) * (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (2 * s) =
      (2 : ℝ) ^ (s + 1) := by
    calc
      _ = ((2 : ℝ) ^ (1 : ℝ)) * (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (2 * s) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        congr 1
        ring
  unfold soStepConstant
  rw [Real.Gamma_one_half_eq, hDup]
  have hG (x : ℝ) (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  field_simp [hG (s + 1 / 2) (by linarith), hG (1 + s) (by linarith),
    (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) (2 * s)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']
  linear_combination (norm := ring_nf) (Real.Gamma (s + 1 / 2))⁻¹ * hPow

private theorem soBarnesConstant_step {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    soBarnesConstant (s + 1) = soBarnesConstant s * (soStepConstant s * (2 : ℝ) ^ (-s)) := by
  have hs' : -(1 / 2 : ℝ) < s + 1 := by linarith
  apply (sq_eq_sq₀ (soBarnesConstant_pos hs').le
    (mul_nonneg (soBarnesConstant_pos hs).le (soStep_pos_limit hs).le)).mp
  have hB1 : barnesG (1 + (s + 1)) = Real.Gamma (1 + s) * barnesG (1 + s) := by
    convert barnes_add_one (show 0 < 1 + s by linarith) using 1 <;> ring
  have hB2 : barnesG (1 + 2 * (s + 1)) =
      Real.Gamma (2 + 2 * s) * Real.Gamma (1 + 2 * s) * barnesG (1 + 2 * s) := by
    calc
      _ = barnesG (((1 + 2 * s) + 1) + 1) := by congr 1; ring
      _ = _ := by
        rw [barnes_add_one (show 0 < (1 + 2 * s) + 1 by linarith),
          barnes_add_one (show 0 < 1 + 2 * s by linarith)]
        rw [show (1 + 2 * s) + 1 = 2 + 2 * s by ring]
        ring
  have hΓ1 : Real.Gamma (1 + (s + 1)) = (1 + s) * Real.Gamma (1 + s) := by
    convert Real.Gamma_add_one (by linarith : (1 + s) ≠ 0) using 1 <;> ring
  have hΓ2 : Real.Gamma (1 + 2 * (s + 1)) = (2 + 2 * s) * Real.Gamma (2 + 2 * s) := by
    convert Real.Gamma_add_one (by linarith : (2 + 2 * s) ≠ 0) using 1 <;> ring
  have hP1 : (2 : ℝ) ^ ((s + 1) ^ 2) = (2 : ℝ) ^ (s ^ 2) * (2 : ℝ) ^ (2 * s + 1) := by
    rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    congr 1
    ring
  have hP2 : (2 : ℝ) ^ (2 * (s + 1)) = (2 : ℝ) ^ (2 * s + 1) * 2 := by
    calc
      _ = (2 : ℝ) ^ (2 * s + 1) * (2 : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        congr 1
        ring
      _ = _ := by rw [Real.rpow_one]
  rw [mul_pow, soBarnesConstant_square hs', soBarnesConstant_square hs, soStep_limit_eq_gamma hs,
    div_pow, mul_pow, two_rpow_sq, hP1, hP2, hB1, hB2, hΓ1, hΓ2]
  have hG (x : ℝ) (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  field_simp [hG (1 + s) (by linarith), hG (1 + 2 * s) (by linarith),
    hG (2 + 2 * s) (by linarith), (barnes_pos (1 + 2 * s)).ne',
    show 1 + s ≠ 0 by linarith]
  ring_nf
  field_simp [hG (2 + s * 2) (by linarith)]
  rw [mul_comm (barnesG (1 + s) ^ 2) (Real.Gamma ((1 + s) * 2)),
    mul_assoc (Real.Gamma ((1 + s) * 2)),
    mul_div_mul_left _ _ (hG ((1 + s) * 2) (by linarith))]

private theorem uspConstant_eq_soBarnesConstant_shift {s : ℝ} (hs : -(3 / 2 : ℝ) < s) :
    uspConstant s = (2 : ℝ) ^ (-s - 1) * soBarnesConstant (s + 1) := by
  have hs' : -(1 / 2 : ℝ) < s + 1 := by linarith
  have hPos : 0 ≤ (2 : ℝ) ^ (s + 1) * uspConstant s :=
    mul_nonneg (by positivity) (uspConstant_pos hs).le
  have hEq : soBarnesConstant (s + 1) = (2 : ℝ) ^ (s + 1) * uspConstant s := by
    apply (sq_eq_sq₀ (soBarnesConstant_pos hs').le hPos).mp
    have hDup : Real.Gamma (3 + 2 * s) =
        (2 : ℝ) ^ (2 * (s + 1)) * (Real.Gamma (s + 3 / 2) * Real.Gamma (2 + s)) /
          Real.sqrt Real.pi := by
      convert gamma_duplication_ratio (s + 3 / 2) using 1 <;> ring_nf
    have hPow : (2 : ℝ) ^ ((s + 1) ^ 2) = (2 : ℝ) ^ (s ^ 2) * (2 : ℝ) ^ (2 * s + 1) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      congr 1
      ring
    rw [soBarnesConstant_square hs', mul_pow, two_rpow_sq, uspConstant_square hs, hPow,
      show 1 + (s + 1) = 2 + s by ring, show 1 + 2 * (s + 1) = 3 + 2 * s by ring, hDup]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (barnes_pos (3 + 2 * s)).ne',
      (Real.Gamma_pos_of_pos (show 0 < 2 + s by linarith)).ne']
  rw [hEq, ← mul_assoc, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
    show -s - 1 + (s + 1) = 0 by ring, Real.rpow_zero, one_mul]


private theorem tendsto_soPureMoment_nonneg {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ => soPureMoment N s / (N : ℝ) ^ (s * (s - 1) / 2))
      atTop (𝓝 (soBarnesConstant s)) := by
  have hs' : -(1 / 2 : ℝ) < s := by linarith
  refine (tendsto_soTorusPureMoment hs).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [soTorusPureMoment, soPureMoment_eq_jacobiNormalization hN hs',
    integral_so_torusCharacteristicPower_eq_normalization N s (by linarith)]

/-- The pure even-orthogonal Haar moment at the full admissible range of Theorem 1.3. -/
theorem tendsto_soPureMoment_normalized {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    Tendsto (fun N : ℕ => soPureMoment N s / (N : ℝ) ^ (s * (s - 1) / 2))
      atTop (𝓝 (soBarnesConstant s)) := by
  have hStep := tendsto_soStep hs
  have hPositive := soStep_pos_limit hs
  have hShift := tendsto_soPureMoment_nonneg (s := s + 1) (by linarith)
  have H := hShift.div hStep hPositive.ne'
  rw [soBarnesConstant_step hs, mul_div_cancel_right₀ _ hPositive.ne'] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hStep.eventually (Ioi_mem_nhds hPositive)] with N hN hS
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS₀ : soStep N s ≠ 0 := (show 0 < soStep N s from hS).ne'
  change (soPureMoment N (s + 1) / (N : ℝ) ^ ((s + 1) * (s + 1 - 1) / 2)) / soStep N s = _
  rw [soPureMoment_step hN hs,
    show (s + 1) * (s + 1 - 1) / 2 = s * (s - 1) / 2 + s by ring,
    Real.rpow_add hNr]
  field_simp [hS₀, (Real.rpow_pos_of_pos hNr s).ne',
    (Real.rpow_pos_of_pos hNr (s * (s - 1) / 2)).ne']

/-- The pure symplectic Haar moment with the positive full-range Barnes prefactor. -/
theorem tendsto_uspPureMoment_normalized {s : ℝ} (hs : -(3 / 2 : ℝ) < s) :
    Tendsto (fun N : ℕ => uspPureMoment N s / (N : ℝ) ^ (s * (s + 1) / 2))
      atTop (𝓝 (uspConstant s)) := by
  have hSO := tendsto_soPureMoment_normalized (s := s + 1) (by linarith)
  have hratio := (tendsto_rankGammaRatio (c := 1) (d := 1) (s := s)
    (by norm_num) (by linarith) (by norm_num) (by linarith)).div_const 2
  have hScale : (2 : ℝ) ^ (-s) / 2 = (2 : ℝ) ^ (-s - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_neg_one, div_eq_mul_inv]
  rw [hScale] at hratio
  have H := hSO.mul hratio
  rw [mul_comm (soBarnesConstant (s + 1)), ← uspConstant_eq_soBarnesConstant_shift hs] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [uspPureMoment_eq_so_shift hN hs,
    show (s + 1) * (s + 1 - 1) / 2 = s * (s + 1) / 2 by ring]
  ring

end
end PainleveOrthogonalSymplectic
