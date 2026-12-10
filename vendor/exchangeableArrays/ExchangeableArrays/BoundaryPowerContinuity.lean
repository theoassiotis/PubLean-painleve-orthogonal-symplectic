module

public import OrbitalBeta.Foundations.DiagonalContinuity
public import OrbitalBeta.Foundations.OVPowerSums

/-! Continuity of the finite-dimensional boundary statistics in (38)–(39). -/

public section

noncomputable section
open OrbitalBeta.Draft OrbitalBeta.Foundations

namespace ExchangeableArrays

private theorem continuous_tsum_pow_of_square_bound {a : Omega → ℕ → ℝ} {n : ℕ} (hn : 3 ≤ n)
    (ha : ∀ k, Continuous (fun ω => a ω k))
    (ha0 : ∀ ω k, 0 ≤ a ω k) (hanti : ∀ ω, Antitone (a ω))
    (ha2 : ∀ ω, Summable (fun k => (a ω k)^2))
    (hδ : ∀ ω, (∑' k, (a ω k)^2) ≤ ω.delta) :
    Continuous (fun ω => ∑' k, (a ω k)^n) := by
  let f (y : ℝ) : ℂ := (y : ℂ) ^ n
  have hf : Continuous f := Complex.continuous_ofReal.pow _
  have hnorm : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ‖f y‖ ≤ 1 * y^3 := by
    intro y hy hy1
    simp only [f, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy, one_mul]
    exact pow_le_pow_of_le_one hy hy1 hn
  have hsum (ω : Omega) : Summable (fun k => f (a ω k)) := by
    dsimp only [f]
    simp_rw [← Complex.ofReal_pow]
    apply Complex.summable_ofReal.mpr
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [hm, add_comm]
    exact summable_pow_add_two_of_antitone (ha0 ω) (hanti ω) (ha2 ω) m
  have hc := continuous_tsum_cubic_on_Omega hf (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) hnorm ha ha0 hanti ha2 hδ hsum
  have hc' := Complex.continuous_re.comp hc
  simpa only [Function.comp_def, f, ← Complex.ofReal_pow, ← Complex.ofReal_tsum,
    Complex.ofReal_re] using hc'

/-- The first order is the trace, the second is total square mass, and the
higher orders are continuous by cubic control of the small spikes. -/
theorem continuous_boundaryPowerSum {n : ℕ} (hn : 0 < n) :
    Continuous (fun ω : Omega => boundaryPowerSum ω n) := by
  by_cases h1 : n = 1
  · subst n
    simpa only [boundaryPowerSum_one] using continuous_gamma1
  by_cases h2 : n = 2
  · subst n
    simpa only [boundaryPowerSum_two] using continuous_delta
  have hn3 : 3 ≤ n := by omega
  have hPos : Continuous (fun ω : Omega => ∑' k, (ω.alphaPlus k)^n) := by
    apply continuous_tsum_pow_of_square_bound hn3 continuous_alphaPlus_eval
      (fun ω => ω.plus_nonneg) (fun ω => ω.plus_antitone) (fun ω => ω.plus_sq_summable)
    intro ω
    have h0 : 0 ≤ ∑' k, (ω.alphaMinus k)^2 := tsum_nonneg fun k => sq_nonneg (ω.alphaMinus k)
    unfold Omega.delta
    linarith [ω.gamma2_nonneg]
  have hNeg : Continuous (fun ω : Omega => ∑' k, (ω.alphaMinus k)^n) := by
    apply continuous_tsum_pow_of_square_bound hn3 continuous_alphaMinus_eval
      (fun ω => ω.minus_nonneg) (fun ω => ω.minus_antitone) (fun ω => ω.minus_sq_summable)
    intro ω
    have h0 : 0 ≤ ∑' k, (ω.alphaPlus k)^2 := tsum_nonneg fun k => sq_nonneg (ω.alphaPlus k)
    unfold Omega.delta
    linarith [ω.gamma2_nonneg]
  have hminus : (fun ω : Omega => ∑' k, (-ω.alphaMinus k)^n) =
      fun ω => (-1 : ℝ)^n * ∑' k, (ω.alphaMinus k)^n := by
    funext ω
    rw [← tsum_mul_left]
    exact tsum_congr fun k => neg_pow _ _
  simp only [boundaryPowerSum, ite_eq_right h1, ite_eq_right h2]
  change Continuous (fun ω : Omega => (∑' k, (ω.alphaPlus k)^n) +
    (fun v : Omega => ∑' k, (-v.alphaMinus k)^n) ω)
  rw [hminus]
  exact hPos.add (hNeg.const_mul ((-1 : ℝ)^n))

theorem continuous_boundaryPowerVector (d : ℕ) :
    Continuous (fun ω : Omega => fun j : Fin d => boundaryPowerSum ω (j.val + 1)) :=
  continuous_pi fun _ => continuous_boundaryPowerSum (Nat.succ_pos _)

end ExchangeableArrays
