module

public import ExchangeableArrays.LaguerreFormalJets
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Growth and convergence of the Laguerre entries in Lemma 4.4 and (45). -/

@[expose] public section

noncomputable section

open Finset MvPowerSeries Polynomial
open scoped BigOperators Topology

namespace ExchangeableArrays

private theorem norm_laguerreRising_le (d m j : ℕ) (hj : j ≤ d) :
    ‖laguerreRising ((d : ℂ) + 1 - (m : ℂ)) j‖ ≤
      ((2 * (d : ℝ) + 1) * (1 + (m : ℝ))) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjd : j ≤ d := by omega
    have hc : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hjd
    have hcast : ‖(d : ℂ) + 1 + (j : ℂ)‖ = (d : ℝ) + 1 + (j : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (d + 1 + j)
    have hfactor : ‖(d : ℂ) + 1 - (m : ℂ) + (j : ℂ)‖ ≤
        (2 * (d : ℝ) + 1) * (1 + (m : ℝ)) := by
      rw [show (d : ℂ) + 1 - (m : ℂ) + (j : ℂ) =
        ((d : ℂ) + 1 + (j : ℂ)) - (m : ℂ) by ring]
      calc
        _ ≤ ‖(d : ℂ) + 1 + (j : ℂ)‖ + ‖(m : ℂ)‖ := norm_sub_le _ _
        _ = (d : ℝ) + 1 + (j : ℝ) + (m : ℝ) := by rw [hcast, Complex.norm_natCast]
        _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) m]
    simp only [laguerreRising, ascPochhammer_succ_eval, norm_mul, pow_succ]
    exact mul_le_mul (ih hjd) hfactor (norm_nonneg _) (by positivity)

/-- On every complex time ball the Laguerre entries grow at most like
`(1+m)^d`, including the entry at index zero. -/
theorem integerLaguerrePhi_norm_le_on_ball (d : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (t : ℂ), ‖t‖ ≤ R →
      ‖integerLaguerrePhi d m t‖ ≤ C * (1 + (m : ℝ)) ^ d := by
  let c (k : Fin (d + 1)) : ℝ :=
    (d.choose k.val : ℝ) * (2 * (d : ℝ) + 1) ^ (d - k.val) * (2 * R) ^ k.val
  have hc (k : Fin (d + 1)) : 0 ≤ c k := by dsimp [c]; positivity
  have hsum : 0 ≤ ∑ k, c k := Finset.sum_nonneg fun k _ => hc k
  refine ⟨Real.exp R * (1 + ∑ k, c k), by positivity, ?_⟩
  intro m t ht
  have hexp : ‖Complex.exp (-t)‖ ≤ Real.exp R :=
    (Complex.norm_exp_le_exp_norm (-t)).trans (Real.exp_le_exp.mpr (by simpa))
  have hbase : (1 : ℝ) ≤ 1 + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hpow (k : Fin (d + 1)) :
      (1 + (m : ℝ)) ^ (d - k.val) ≤ (1 + (m : ℝ)) ^ d :=
    pow_le_pow_right₀ hbase (Nat.sub_le _ _)
  have hterm (k : Fin (d + 1)) :
      ‖(d.choose k.val : ℂ) * laguerreRising ((d : ℂ) + 1 - (m : ℂ)) (d - k.val) *
          (2 * t) ^ k.val‖ ≤ c k * (1 + (m : ℝ)) ^ d := by
    have htwot : ‖(2 : ℂ) * t‖ ≤ 2 * R := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
      gcongr
    have htime : ‖(2 : ℂ) * t‖ ^ k.val ≤ (2 * R) ^ k.val :=
      pow_le_pow_left₀ (norm_nonneg _) htwot _
    have hrise := norm_laguerreRising_le d m (d - k.val) (Nat.sub_le _ _)
    rw [mul_pow] at hrise
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ (d.choose k.val : ℝ) *
          ((2 * (d : ℝ) + 1) ^ (d - k.val) * (1 + (m : ℝ)) ^ (d - k.val)) *
          (2 * R) ^ k.val := by
        rw [← norm_mul]
        gcongr
      _ = c k * (1 + (m : ℝ)) ^ (d - k.val) := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow k) (hc k)
  unfold integerLaguerrePhi
  rw [eval_integerLaguerrePolynomial, norm_mul]
  calc
    _ ≤ Real.exp R * ∑ k : Fin (d + 1),
        ‖(d.choose k.val : ℂ) * laguerreRising ((d : ℂ) + 1 - (m : ℂ)) (d - k.val) *
          (2 * t) ^ k.val‖ :=
      mul_le_mul hexp (norm_sum_le _ _) (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ Real.exp R * ∑ k : Fin (d + 1), c k * (1 + (m : ℝ)) ^ d :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (Real.exp_nonneg _)
    _ = Real.exp R * (∑ k, c k) * (1 + (m : ℝ)) ^ d := by
      rw [← Finset.sum_mul, mul_assoc]
    _ ≤ _ := by gcongr; linarith

/-- The positive-index form of Lemma 4.4, with exponent `d+1=N+s`. -/
theorem integerLaguerrePhi_norm_le_on_ball_pos_index (d : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 0 < m → ∀ t : ℂ, ‖t‖ ≤ R →
      ‖integerLaguerrePhi d m t‖ ≤ C * (m : ℝ) ^ (d + 1) := by
  obtain ⟨C, hC, hbound⟩ := integerLaguerrePhi_norm_le_on_ball d R hR
  refine ⟨C * 2 ^ d, by positivity, ?_⟩
  intro m hm t ht
  have hm₁ : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ C * (1 + (m : ℝ)) ^ d := hbound m t ht
    _ ≤ C * (2 * (m : ℝ)) ^ d := by gcongr; linarith
    _ = C * 2 ^ d * (m : ℝ) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm₁ (Nat.le_succ _)) (by positivity)

private theorem summable_fin_factorialProduct (l : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun α : Fin l → ℕ => ∏ j, x ^ (α j) / ((α j).factorial : ℝ)) := by
  induction l with
  | zero => exact Summable.of_finite
  | succ l ih =>
    have hprod := ih.mul_of_nonneg (Real.summable_pow_div_factorial x)
      (fun α => Finset.prod_nonneg fun j _ => by positivity) (fun a => by positivity)
    have hsplit := (Fin.succFunEquiv ℕ l).summable_iff.mpr hprod
    rw [show (fun α : Fin (l + 1) → ℕ => ∏ j, x ^ (α j) / ((α j).factorial : ℝ)) =
      ((fun p : (Fin l → ℕ) × ℕ =>
        (∏ j, x ^ (p.1 j) / ((p.1 j).factorial : ℝ)) * (x ^ p.2 / (p.2.factorial : ℝ))) ∘
          Fin.succFunEquiv ℕ l) by
        funext α
        rw [Fin.prod_univ_castSucc]
        rfl]
    exact hsplit

private theorem summable_finsupp_factorialProduct (l : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun α : Fin l →₀ ℕ => ∏ j, x ^ (α j) / ((α j).factorial : ℝ)) := by
  let e : (Fin l →₀ ℕ) ≃ (Fin l → ℕ) := Finsupp.equivFunOnFinite
  change Summable ((fun α : Fin l → ℕ => ∏ j, x ^ (α j) / ((α j).factorial : ℝ)) ∘ e)
  exact e.summable_iff.mpr (summable_fin_factorialProduct l x hx)

/-- A single summable majorant dominates the terms of (45) whenever the first
time is in the radius-`R` ball and every higher time is in the radius-`S` ball. -/
theorem integerLaguerreJet_summable_majorant_on_balls (l N d m : ℕ) (hN : 0 < N)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ u : (Fin l →₀ ℕ) → ℝ, Summable u ∧
      ∀ (α : Fin l →₀ ℕ) (t : ℂ) (z : Fin l → ℂ), ‖t‖ ≤ R →
        (∀ j, ‖z j‖ ≤ S) →
        ‖coeff α (integerLaguerreJet l N d m t) * ∏ j, z j ^ (α j)‖ ≤ u α := by
  obtain ⟨C, hC, hbound⟩ := integerLaguerrePhi_norm_le_on_ball d R hR
  let B : ℝ := 1 + (m : ℝ) + ((l : ℝ) + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let x : ℝ := (2 : ℝ) ^ d * S / (N : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  refine ⟨fun α => (C * B ^ d) * ∏ j, x ^ (α j) / ((α j).factorial : ℝ),
    (summable_finsupp_factorialProduct l x hx).mul_left _, ?_⟩
  intro α t z ht hz
  let a : ℕ := ∑ j, α j
  let w : ℕ := ∑ j : Fin l, (j.val + 2) * α j
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have htN : ‖t / (N : ℂ)‖ ≤ R := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) hN₁).trans ht
  have hwa : w ≤ (l + 1) * a := by
    dsimp [w, a]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_right (α j) (by have := j.isLt; omega)
  have hw : (w : ℝ) ≤ ((l : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hwa
  have hind : 1 + (m : ℝ) + (w : ℝ) ≤ B * (1 + (a : ℝ)) := by
    dsimp [B]
    nlinarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) a,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) a)]
  have htwo : 1 + (a : ℝ) ≤ (2 : ℝ) ^ a := by
    exact_mod_cast (show 1 + a ≤ 2 ^ a by have := Nat.lt_two_pow_self (n := a); omega)
  have hgrowth : ‖integerLaguerreEntry N d (m + w) t‖ ≤ C * B ^ d * ((2 : ℝ) ^ d) ^ a := by
    calc
      _ ≤ C * (1 + ((m + w : ℕ) : ℝ)) ^ d := hbound (m + w) _ htN
      _ ≤ C * (B * (2 : ℝ) ^ a) ^ d := by
        gcongr
        simpa only [Nat.cast_add, add_assoc] using
          hind.trans (mul_le_mul_of_nonneg_left htwo hB)
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm a d, pow_mul, mul_assoc]
  have hprod : (∏ j, ‖z j ^ (α j)‖) ≤ S ^ a := by
    dsimp [a]
    simp only [norm_pow, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hz j) (α j)
  rw [coeff_integerLaguerreJet, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  simp only [norm_prod, Complex.norm_natCast]
  calc
    _ ≤ (C * B ^ d * ((2 : ℝ) ^ d) ^ a / ((N : ℝ) ^ a * ∏ j, ((α j).factorial : ℝ))) *
          S ^ a := by
      dsimp [a, w] at *
      gcongr
    _ = (C * B ^ d) * (x ^ a / ∏ j, ((α j).factorial : ℝ)) := by
      rw [show x = (2 : ℝ) ^ d * S / (N : ℝ) by rfl, div_pow, mul_pow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      dsimp [a]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

/-- The higher-time series in (45) is absolutely summable at every complex tuple. -/
theorem summable_norm_integerLaguerreJet (l N d m : ℕ) (hN : 0 < N)
    (t : ℂ) (z : Fin l → ℂ) :
    Summable (fun α : Fin l →₀ ℕ =>
      ‖coeff α (integerLaguerreJet l N d m t) * ∏ j, z j ^ (α j)‖) := by
  obtain ⟨u, hu, hbound⟩ := integerLaguerreJet_summable_majorant_on_balls l N d m hN
    ‖t‖ ‖z‖ (norm_nonneg _) (norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun α => hbound α t z le_rfl (norm_le_pi_norm z)) hu

/-- The partial sums of (45) converge uniformly on bounded first and higher times. -/
theorem tendstoUniformlyOn_integerLaguerreJet (l N d m : ℕ) (hN : 0 < N)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    TendstoUniformlyOn
      (fun A : Finset (Fin l →₀ ℕ) => fun q : ℂ × (Fin l → ℂ) =>
        ∑ α ∈ A, coeff α (integerLaguerreJet l N d m q.1) * ∏ j, q.2 j ^ (α j))
      (fun q : ℂ × (Fin l → ℂ) =>
        ∑' α, coeff α (integerLaguerreJet l N d m q.1) * ∏ j, q.2 j ^ (α j))
      Filter.atTop {q | ‖q.1‖ ≤ R ∧ ∀ j, ‖q.2 j‖ ≤ S} := by
  obtain ⟨u, hu, hbound⟩ := integerLaguerreJet_summable_majorant_on_balls l N d m hN R S hR hS
  exact tendstoUniformlyOn_tsum hu fun α q hq => hbound α q.1 q.2 hq.1 hq.2

private def integerLaguerreTerm (l N d m : ℕ) (t : ℂ) (z : Fin l → ℂ)
    (α : Fin l →₀ ℕ) : ℂ :=
  coeff α (integerLaguerreJet l N d m t) * ∏ j, z j ^ (α j)

/-- The analytic sum of the higher-time expansion in (45). -/
def integerLaguerreSeries (l N d m : ℕ) (t : ℂ) (z : Fin l → ℂ) : ℂ :=
  ∑' α : Fin l →₀ ℕ, coeff α (integerLaguerreJet l N d m t) * ∏ j, z j ^ (α j)

private theorem summable_integerLaguerreTerm (l N d m : ℕ) (hN : 0 < N)
    (t : ℂ) (z : Fin l → ℂ) : Summable (integerLaguerreTerm l N d m t z) :=
  (summable_norm_integerLaguerreJet l N d m hN t z).of_norm

/-- Termwise complex differentiation of (45) in the first time. -/
theorem hasDerivAt_integerLaguerreSeries (l N d m : ℕ) (hN : 0 < N)
    (t : ℂ) (z : Fin l → ℂ) :
    HasDerivAt (fun u => integerLaguerreSeries l N d m u z)
      ((N : ℂ)⁻¹ * (integerLaguerreSeries l N d m t z -
        2 * integerLaguerreSeries l N d (m + 1) t z)) t := by
  let R := ‖t‖ + 1
  have hR : (0 : ℝ) ≤ R := by dsimp [R]; positivity
  have ht : t ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, R]
  obtain ⟨u₀, hu₀, hb₀⟩ := integerLaguerreJet_summable_majorant_on_balls l N d m hN
    R ‖z‖ hR (norm_nonneg _)
  obtain ⟨u₁, hu₁, hb₁⟩ := integerLaguerreJet_summable_majorant_on_balls l N d (m + 1) hN
    R ‖z‖ hR (norm_nonneg _)
  let g (α : Fin l →₀ ℕ) (v : ℂ) :=
    (N : ℂ)⁻¹ * (integerLaguerreTerm l N d m v z α -
      2 * integerLaguerreTerm l N d (m + 1) v z α)
  have hder (α : Fin l →₀ ℕ) (v : ℂ) :
      HasDerivAt (fun q => integerLaguerreTerm l N d m q z α) (g α v) v := by
    have h := (hasDerivAt_coeff_integerLaguerreJet l N d m v α).mul_const
      (∏ j, z j ^ (α j))
    refine h.congr_deriv ?_
    dsimp only [g, integerLaguerreTerm]
    simp only [map_sub, MvPowerSeries.coeff_C_mul]
    ring
  have hmajor (α : Fin l →₀ ℕ) (v : ℂ) (hv : v ∈ Metric.ball (0 : ℂ) R) :
      ‖g α v‖ ≤ ‖(N : ℂ)⁻¹‖ * (u₀ α + ‖(2 : ℂ)‖ * u₁ α) := by
    have hv' : ‖v‖ ≤ R := (by simpa [Metric.mem_ball] using hv : ‖v‖ < R).le
    have ha := hb₀ α v z hv' (norm_le_pi_norm z)
    have hb := hb₁ α v z hv' (norm_le_pi_norm z)
    change ‖integerLaguerreTerm l N d m v z α‖ ≤ u₀ α at ha
    change ‖integerLaguerreTerm l N d (m + 1) v z α‖ ≤ u₁ α at hb
    dsimp only [g]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul]
    gcongr
  have hu := (hu₀.add (hu₁.mul_left ‖(2 : ℂ)‖)).mul_left ‖(N : ℂ)⁻¹‖
  have h₀ := summable_integerLaguerreTerm l N d m hN t z
  have h₁ := summable_integerLaguerreTerm l N d (m + 1) hN t z
  have h := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball Metric.isPreconnected_ball
    (fun α v _ => hder α v) hmajor ht h₀ ht
  have hsum : (∑' α, g α t) = (N : ℂ)⁻¹ * (integerLaguerreSeries l N d m t z -
      2 * integerLaguerreSeries l N d (m + 1) t z) := by
    change (∑' α, (N : ℂ)⁻¹ * (integerLaguerreTerm l N d m t z α -
      2 * integerLaguerreTerm l N d (m + 1) t z α)) =
      (N : ℂ)⁻¹ * ((∑' α, integerLaguerreTerm l N d m t z α) -
        2 * ∑' α, integerLaguerreTerm l N d (m + 1) t z α)
    rw [tsum_mul_left, h₀.tsum_sub (h₁.mul_left 2), tsum_mul_left]
  exact hsum ▸ h

private theorem laguerreMonomial_update {l : ℕ} (z : Fin l → ℂ)
    (j : Fin l) (v : ℂ) (α : Fin l →₀ ℕ) :
    (∏ i, (Function.update z j v) i ^ (α i)) =
      v ^ (α j) * ∏ i ∈ Finset.univ.erase j, z i ^ (α i) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (Function.update z j v) i ^ (α i))
    (Finset.mem_univ j), Function.update_self]
  exact congrArg (v ^ (α j) * ·) (Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

/-- Termwise complex differentiation of (45) in the higher time (j+2). -/
theorem hasDerivAt_integerLaguerreSeries_update (l N d m : ℕ) (hN : 0 < N)
    (t : ℂ) (z : Fin l → ℂ) (j : Fin l) :
    HasDerivAt (fun v => integerLaguerreSeries l N d m t (Function.update z j v))
      ((N : ℂ)⁻¹ * integerLaguerreSeries l N d (m + (j.val + 2)) t z) (z j) := by
  let g (α : Fin l →₀ ℕ) (v : ℂ) :=
    (α j : ℂ) * coeff α (integerLaguerreJet l N d m t) *
      (v ^ (α j - 1) * ∏ i ∈ Finset.univ.erase j, z i ^ (α i))
  have hder (α : Fin l →₀ ℕ) (v : ℂ) :
      HasDerivAt (fun u => integerLaguerreTerm l N d m t (Function.update z j u) α) (g α v) v := by
    have hp : HasDerivAt (fun u : ℂ => u ^ (α j)) ((α j : ℂ) * v ^ (α j - 1)) v := by
      have hp := (hasDerivAt_id v).pow (α j)
      change HasDerivAt (fun u : ℂ => u ^ (α j)) ((α j : ℂ) * v ^ (α j - 1) * 1) v at hp
      simpa only [mul_one] using hp
    have he : (fun u => integerLaguerreTerm l N d m t (Function.update z j u) α) =
        (fun u => ((coeff α (integerLaguerreJet l N d m t)) *
          ∏ i ∈ Finset.univ.erase j, z i ^ (α i)) * u ^ (α j)) := by
      funext u
      rw [integerLaguerreTerm, laguerreMonomial_update]
      ring
    rw [he]
    exact (hp.const_mul _).congr_deriv (by dsimp only [g]; ring)
  let up (β : Fin l →₀ ℕ) := β + Finsupp.single j 1
  have hInj : Function.Injective up := by
    intro β γ h
    exact add_right_cancel h
  have hzero (v : ℂ) (α : Fin l →₀ ℕ) (hα : α ∉ Set.range up) : g α v = 0 := by
    have hj : α j = 0 := by
      by_contra hj
      exact hα ⟨α - Finsupp.single j 1, tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))⟩
    simp [g, hj]
  have hshift (β : Fin l →₀ ℕ) (v : ℂ) :
      g (up β) v = (N : ℂ)⁻¹ *
        integerLaguerreTerm l N d (m + (j.val + 2)) t (Function.update z j v) β := by
    have hc := congrArg (fun φ : MvPowerSeries (Fin l) ℂ => MvPowerSeries.coeff β φ)
      (pderiv_integerLaguerreJet l N d m hN t j)
    simp only [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_C_mul] at hc
    have hrest : (∏ i ∈ Finset.univ.erase j, z i ^ (up β i)) =
        ∏ i ∈ Finset.univ.erase j, z i ^ (β i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [up, Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi),
        add_zero]
    have hj : up β j = β j + 1 := by simp [up, Finsupp.add_apply]
    calc
      _ = (coeff (up β) (integerLaguerreJet l N d m t) * ((β j : ℂ) + 1)) *
            (v ^ (β j) * ∏ i ∈ Finset.univ.erase j, z i ^ (β i)) := by
        dsimp only [g]
        rw [hrest, hj, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by
        change (coeff (β + Finsupp.single j 1) (integerLaguerreJet l N d m t) *
          ((β j : ℂ) + 1)) * _ = _
        rw [hc, integerLaguerreTerm, laguerreMonomial_update]
        ring
  let R := ‖z‖ + 1
  have hR : (0 : ℝ) ≤ R := by dsimp [R]; positivity
  have hzj : z j ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball] using (norm_le_pi_norm z j).trans_lt (lt_add_one _)
  obtain ⟨u, hu, hb⟩ := integerLaguerreJet_summable_majorant_on_balls
    l N d (m + (j.val + 2)) hN ‖t‖ R (norm_nonneg _) hR
  let U := Function.extend up (fun β => ‖(N : ℂ)⁻¹‖ * u β) (fun _ => 0)
  have hU : Summable U :=
    ((hasSum_extend_zero hInj).mpr ((hu.mul_left ‖(N : ℂ)⁻¹‖).hasSum)).summable
  have hmajor (α : Fin l →₀ ℕ) (v : ℂ) (hv : v ∈ Metric.ball (0 : ℂ) R) : ‖g α v‖ ≤ U α := by
    by_cases hα : α ∈ Set.range up
    · obtain ⟨β, rfl⟩ := hα
      have hv' : ‖v‖ ≤ R := (by simpa [Metric.mem_ball] using hv : ‖v‖ < R).le
      have hcoord (i : Fin l) : ‖(Function.update z j v) i‖ ≤ R := by
        by_cases hi : i = j
        · simpa [hi] using hv'
        · rw [Function.update_of_ne hi]
          exact (norm_le_pi_norm z i).trans (le_add_of_nonneg_right zero_le_one)
      rw [hshift, norm_mul]
      dsimp only [U]
      rw [hInj.extend_apply]
      exact mul_le_mul_of_nonneg_left (hb β t _ le_rfl hcoord) (norm_nonneg _)
    · rw [hzero v α hα, norm_zero]
      dsimp only [U]
      rw [Function.extend_apply' _ _ _ hα]
  have hmain := summable_integerLaguerreTerm l N d m hN t z
  have hdiff := hasDerivAt_tsum_of_isPreconnected hU Metric.isOpen_ball Metric.isPreconnected_ball
    (fun α v _ => hder α v) hmajor hzj
    (by simpa only [Function.update_eq_self] using hmain) hzj
  have hshifted := (summable_integerLaguerreTerm l N d (m + (j.val + 2)) hN t z).hasSum.mul_left
    ((N : ℂ)⁻¹)
  have hsum : HasSum (fun α => g α (z j))
      ((N : ℂ)⁻¹ * integerLaguerreSeries l N d (m + (j.val + 2)) t z) := by
    apply (hInj.hasSum_iff (hzero (z j))).mp
    change HasSum (fun β => g (up β) (z j)) _
    simp_rw [hshift, Function.update_eq_self]
    exact hshifted
  exact hdiff.congr_deriv hsum.tsum_eq

end ExchangeableArrays
