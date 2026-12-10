import JointMoments.BarnesFinite
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Barnes asymptotics from the summable Weierstrass series.
The analytic input series was ported with provenance in `BarnesSeries` and `BarnesShift`;
the triangular-sum arguments in this file are independent receiving-project proofs. -/
open Filter
open scoped BigOperators Topology
namespace JointMoments

/-- Summing the tails of `a(n)/(n+1)` recovers the sum of a summable sequence. -/
theorem hasSum_tsum_nat_add_div {a : ℕ → ℝ} (ha : Summable a) :
    HasSum (fun n : ℕ => ∑' j : ℕ, a (n + j) / ((n + j : ℕ) + 1 : ℝ)) (∑' n, a n) := by
  let E := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hn (n : ℕ) : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnorm (n : ℕ) :
      (∑' p : (Finset.antidiagonal n), ‖a n / ((n : ℝ) + 1)‖) = ‖a n‖ := by
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      norm_div, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    field_simp
  have hsig : Summable (fun p : Σ n : ℕ, (Finset.antidiagonal n) =>
      ‖a p.1 / ((p.1 : ℝ) + 1)‖) := by
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    simpa only [hnorm] using ha.norm
  have hp : Summable (fun p : ℕ × ℕ => a (p.1 + p.2) / ((p.1 + p.2 : ℕ) + 1 : ℝ)) := by
    apply Summable.of_norm
    apply E.summable_iff.mp
    convert hsig using 1
    funext p
    dsimp [E, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd]
    rw [Finset.mem_antidiagonal.mp p.2.property]
  have hrow (n : ℕ) : (∑' p : (Finset.antidiagonal n), a n / ((n : ℝ) + 1)) = a n := by
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  have he : (∑' p : ℕ × ℕ, a (p.1 + p.2) / ((p.1 + p.2 : ℕ) + 1 : ℝ)) = ∑' n, a n := by
    rw [← E.tsum_eq]
    have hh : Summable (fun p : Σ n : ℕ, (Finset.antidiagonal n) =>
        a p.1 / ((p.1 : ℝ) + 1)) := hsig.of_norm
    have hf : (fun p : Σ n : ℕ, (Finset.antidiagonal n) =>
        a ((E p).1 + (E p).2) / (((E p).1 + (E p).2 : ℕ) + 1 : ℝ)) =
        (fun p => a p.1 / ((p.1 : ℝ) + 1)) := by
      funext p
      dsimp [E, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd]
      rw [Finset.mem_antidiagonal.mp p.2.property]
    rw [hf, hh.tsum_sigma]
    simp only [hrow]
  exact he ▸ hp.hasSum.prod_fiberwise (fun n => (hp.prod_factor n).hasSum)

private noncomputable def reciprocalGap (j : ℕ) : ℝ :=
  1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)

private theorem reciprocalGap_eq (j : ℕ) :
    reciprocalGap j = 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  unfold reciprocalGap
  field_simp
  ring

private theorem summable_reciprocalGap : Summable reciprocalGap := by
  have hs : Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2)) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  apply hs.of_norm_bounded
  intro j
  rw [reciprocalGap_eq, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem sum_reciprocalGap (n : ℕ) :
    (∑ j ∈ Finset.range n, reciprocalGap j) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [reciprocalGap, Nat.cast_add, Nat.cast_one]
    ring

private theorem hasSum_reciprocalGap : HasSum reciprocalGap 1 := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm summable_reciprocalGap.norm).mpr
  simp only [sum_reciprocalGap]
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  simpa only [one_div, sub_zero, Function.comp_def] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp h)


private noncomputable def barnesTerm (u : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * Real.log (1 + u / ((j : ℝ) + 1)) - u +
    u ^ 2 / (2 * ((j : ℝ) + 1))

private noncomputable def logIncrement (s : ℝ) (j : ℕ) : ℝ :=
  Real.log (1 + 2 * s / ((j : ℝ) + 1)) -
    2 * Real.log (1 + s / ((j : ℝ) + 1))

private noncomputable def barnesError (s : ℝ) (j : ℕ) : ℝ :=
  barnesTerm (2 * s) j - 2 * barnesTerm s j - s ^ 2 * reciprocalGap j

private theorem summable_barnesError (s : ℝ) : Summable (barnesError s) :=
  ((summable_logBarnesGOneAdd_terms (2 * s)).sub
    ((summable_logBarnesGOneAdd_terms s).mul_left 2)).sub
      (summable_reciprocalGap.mul_left (s ^ 2))

private theorem summable_div_nat_add_one {a : ℕ → ℝ} (ha : Summable a) :
    Summable (fun j => a j / ((j : ℝ) + 1)) := by
  apply ha.norm.of_norm_bounded
  intro j
  rw [norm_div, Real.norm_eq_abs ((j : ℝ) + 1), abs_of_pos (by positivity)]
  exact div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) j])

private theorem logIncrement_eq (s : ℝ) (j : ℕ) :
    logIncrement s j = barnesError s j / ((j : ℝ) + 1) - s ^ 2 * reciprocalGap j := by
  unfold barnesError barnesTerm logIncrement
  rw [reciprocalGap_eq]
  field_simp
  ring

private theorem summable_logIncrement (s : ℝ) : Summable (logIncrement s) := by
  have h := (summable_div_nat_add_one (summable_barnesError s)).sub
    (summable_reciprocalGap.mul_left (s ^ 2))
  exact h.congr (fun j => (logIncrement_eq s j).symm)

private theorem tsum_barnesError (s : ℝ) :
    (∑' j, barnesError s j) = logBarnesGOneAdd (2 * s) -
      2 * logBarnesGOneAdd s + Real.eulerMascheroniConstant * s ^ 2 := by
  have h1 : Summable (barnesTerm (2 * s)) := summable_logBarnesGOneAdd_terms (2 * s)
  have h2 : Summable (barnesTerm s) := summable_logBarnesGOneAdd_terms s
  unfold barnesError
  rw [Summable.tsum_sub (h1.sub (h2.mul_left 2))
    (summable_reciprocalGap.mul_left (s ^ 2)), h1.tsum_sub (h2.mul_left 2),
    tsum_mul_left, tsum_mul_left, hasSum_reciprocalGap.tsum_eq]
  unfold logBarnesGOneAdd
  change (∑' j, barnesTerm (2 * s) j) - 2 * (∑' j, barnesTerm s j) - s ^ 2 * 1 = _
  change (∑' j, barnesTerm (2 * s) j) - 2 * (∑' j, barnesTerm s j) - s ^ 2 * 1 =
    (2 * s / 2 * Real.log (2 * Real.pi) -
      ((1 + Real.eulerMascheroniConstant) * (2 * s) ^ 2 + 2 * s) / 2 +
        ∑' j, barnesTerm (2 * s) j) -
    2 * (s / 2 * Real.log (2 * Real.pi) -
      ((1 + Real.eulerMascheroniConstant) * s ^ 2 + s) / 2 +
        ∑' j, barnesTerm s j) + Real.eulerMascheroniConstant * s ^ 2
  ring


private noncomputable def gammaLogDifference (s : ℝ) (n : ℕ) : ℝ :=
  Real.log (Real.Gamma (2 * s + ((n + 1 : ℕ) : ℝ))) +
    Real.log (Real.Gamma ((n + 1 : ℕ) : ℝ)) -
      2 * Real.log (Real.Gamma (s + ((n + 1 : ℕ) : ℝ)))

private theorem gammaLogDifference_zero {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    gammaLogDifference s 0 = -(∑' j, logIncrement s j) := by
  have h1 := tendsto_logGamma_shift_sum (show -1 < 2 * s by linarith)
  have h2 := tendsto_logGamma_shift_sum (show -1 < s by linarith)
  have h := h1.sub (h2.const_mul 2)
  have h' : Tendsto (fun n : ℕ => -(∑ j ∈ Finset.range n, logIncrement s j))
      atTop (𝓝 (gammaLogDifference s 0)) := by
    convert h using 1
    · funext n
      simp only [logIncrement, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum]
      ring
    · congr 1
      simp only [gammaLogDifference, Nat.zero_add, Nat.cast_one, Real.Gamma_one,
        Real.log_one, add_zero]
      rw [add_comm (1 : ℝ) (2 * s), add_comm (1 : ℝ) s]
      ring
  exact (tendsto_nhds_unique h' (summable_logIncrement s).hasSum.tendsto_sum_nat.neg)

private theorem logGamma_add_one {t : ℝ} (ht : 0 < t) :
    Real.log (Real.Gamma (t + 1)) = Real.log t + Real.log (Real.Gamma t) := by
  rw [Real.Gamma_add_one ht.ne', Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne']

private theorem log_shift_factor {u k : ℝ} (hk : 0 < k) (hu : 0 < u + k) :
    Real.log (u + k) = Real.log k + Real.log (1 + u / k) := by
  have hq : 0 < 1 + u / k := by
    rw [show 1 + u / k = (u + k) / k by field_simp; ring]
    exact div_pos hu hk
  rw [← Real.log_mul hk.ne' hq.ne']
  congr 1
  field_simp
  ring

private theorem gammaLogDifference_succ {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    gammaLogDifference s (n + 1) = gammaLogDifference s n + logIncrement s n := by
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have h2s : 0 < 2 * s + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1s : 0 < s + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  unfold gammaLogDifference
  rw [hcast, ← add_assoc (2 * s), ← add_assoc s,
    logGamma_add_one h2s, logGamma_add_one hn, logGamma_add_one h1s,
    log_shift_factor hn h2s, log_shift_factor hn h1s]
  unfold logIncrement
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private theorem gammaLogDifference_eq_partial {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    gammaLogDifference s n = gammaLogDifference s 0 +
      ∑ j ∈ Finset.range n, logIncrement s j := by
  induction n with
  | zero => simp
  | succ n ih => rw [gammaLogDifference_succ hs, ih, Finset.sum_range_succ]; ring

private theorem gammaLogDifference_eq_tail {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    gammaLogDifference s n = -(∑' j, logIncrement s (j + n)) := by
  rw [gammaLogDifference_eq_partial hs, gammaLogDifference_zero hs]
  have h := (summable_logIncrement s).sum_add_tsum_nat_add n
  linarith only [h]


private theorem tsum_reciprocalGap_tail (n : ℕ) :
    (∑' j, reciprocalGap (j + n)) = 1 / ((n : ℝ) + 1) := by
  have h := summable_reciprocalGap.sum_add_tsum_nat_add n
  rw [sum_reciprocalGap, hasSum_reciprocalGap.tsum_eq] at h
  linarith only [h]

private theorem gammaLogDifference_eq_error_tail {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    gammaLogDifference s n = s ^ 2 / ((n : ℝ) + 1) -
      ∑' j : ℕ, barnesError s (n + j) / ((n + j : ℕ) + 1 : ℝ) := by
  have he : Summable (fun j => barnesError s (j + n) / ((j + n : ℕ) + 1 : ℝ)) :=
    (summable_nat_add_iff n).mpr (summable_div_nat_add_one (summable_barnesError s))
  have hg : Summable (fun j => s ^ 2 * reciprocalGap (j + n)) :=
    ((summable_nat_add_iff n).mpr summable_reciprocalGap).mul_left _
  rw [gammaLogDifference_eq_tail hs]
  simp_rw [logIncrement_eq]
  rw [he.tsum_sub hg, tsum_mul_left, tsum_reciprocalGap_tail]
  simp_rw [Nat.add_comm n]
  ring

private theorem log_finiteGammaProduct (N : ℕ) {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    Real.log (finiteGammaProduct N s) = ∑ j ∈ Finset.range N, gammaLogDifference s j := by
  rw [finiteGammaProduct_eq, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro j hj
    have h1 : 0 < Real.Gamma (2 * s + ((j + 1 : ℕ) : ℝ)) :=
      Real.Gamma_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    have h2 : 0 < Real.Gamma ((j + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < Real.Gamma (s + ((j + 1 : ℕ) : ℝ)) :=
      Real.Gamma_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    rw [Real.log_div (mul_pos h1 h2).ne' (pow_pos h3 2).ne',
      Real.log_mul h1.ne' h2.ne', Real.log_pow]
    simp only [gammaLogDifference]
    ring
  · intro j hj
    apply ne_of_gt
    exact div_pos
      (mul_pos (Real.Gamma_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]))
        (Real.Gamma_pos_of_pos (by positivity)))
      (pow_pos (Real.Gamma_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])) 2)

private theorem log_finiteGammaProduct_eq (N : ℕ) {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    Real.log (finiteGammaProduct N s) = s ^ 2 * (harmonic N : ℝ) -
      ∑ n ∈ Finset.range N, ∑' j : ℕ, barnesError s (n + j) / ((n + j : ℕ) + 1 : ℝ) := by
  rw [log_finiteGammaProduct N hs]
  simp_rw [gammaLogDifference_eq_error_tail hs, Finset.sum_sub_distrib,
    div_eq_mul_inv, ← Finset.mul_sum]
  have hh : (harmonic N : ℝ) = ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) := by
    simp [harmonic, Rat.cast_sum, one_div]
  rw [hh]
  simp only [one_div]

/-- The normalized logarithm of the finite Gamma product has the Barnes constant. -/
theorem tendsto_log_finiteGammaProduct {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    Tendsto (fun N : ℕ => Real.log (finiteGammaProduct N s) - s ^ 2 * Real.log (N : ℝ))
      atTop (𝓝 (2 * logBarnesGOneAdd s - logBarnesGOneAdd (2 * s))) := by
  have hTail := (hasSum_tsum_nat_add_div (summable_barnesError s)).tendsto_sum_nat
  have h := (Real.tendsto_harmonic_sub_log.const_mul (s ^ 2)).sub hTail
  rw [tsum_barnesError] at h
  convert h using 1
  · funext N
    rw [log_finiteGammaProduct_eq N hs]
    ring
  · congr 1
    ring

/-- The second assertion of Theorem 2.4 for its explicit finite Gamma product. -/
theorem tendsto_finiteGammaProduct_normalized {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    Tendsto (fun N : ℕ => finiteGammaProduct N s / (N : ℝ) ^ (s ^ 2))
      atTop (𝓝 (barnesConstant s)) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_log_finiteGammaProduct hs)
  have hc : Real.exp (2 * logBarnesGOneAdd s - logBarnesGOneAdd (2 * s)) = barnesConstant s := by
    simp only [barnesConstant, barnesG, add_sub_cancel_right, Real.exp_sub]
    rw [show (2 : ℝ) * logBarnesGOneAdd s = (2 : ℕ) * logBarnesGOneAdd s by norm_num,
      Real.exp_nat_mul]
  rw [hc] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [Function.comp_def, Real.exp_sub,
    Real.exp_log (finiteGammaProduct_pos N s hs), Real.rpow_def_of_pos hp]
  rw [mul_comm (s ^ 2) (Real.log (N : ℝ))]

/-- Connect the numerical Barnes calculation to the finite Haar normalization.
The input is exactly the h = 0 identity proved by the finite integration argument. -/
theorem barnesNormalization_of_jointMoment_eq_finiteGammaProduct
    (hFinite : ∀ (s : ℝ), -(1 / 2 : ℝ) < s → ∀ N : ℕ, 0 < N →
      jointMoment N s 0 = finiteGammaProduct N s) : BarnesNormalization := by
  intro s hs
  constructor
  · intro N hN
    rw [hFinite s hs N hN, finiteGammaProduct_eq_barnesG N hs]
  · have hsucc : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
      tendsto_add_atTop_nat 1
    have h := (tendsto_finiteGammaProduct_normalized hs).comp hsucc
    convert h using 1
    funext N
    rw [hFinite s hs (N + 1) (by positivity)]
    simp only [Nat.cast_add, Nat.cast_one, Function.comp_def]


end JointMoments
