module

public import PainleveOrthogonalSymplectic.MomentMajorants
public import PainleveOrthogonalSymplectic.RHSmallNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
Algebra and norm estimates for the supplied Lax remainder equation in Lemma 4.4.
The Lax equation, its differentiability, and the coefficient bounds are explicit
premises; this file makes no assertion that an RH solution satisfies them.
The normed algebra hypothesis supplies the submultiplicative norm used in the paper.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The corrected absorption condition is `2 B ≤ r`, where `r = |ξ|`. -/
theorem lax_absorb_le_two {G C B r : ℝ} (hG : 0 ≤ G) (hr : 0 < r)
    (hBr : 2 * B ≤ r) (h : G ≤ C + (B / r) * G) : G ≤ 2 * C := by
  have hhalf : B / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hhalf hG]

private theorem absorb_half {G C q : ℝ} (hG : 0 ≤ G) (hq : q ≤ 1 / 2)
    (h : G ≤ C + q * G) : G ≤ 2 * C := by
  nlinarith [mul_le_mul_of_nonneg_right hq hG]

/-- The coefficient bound at derivative order zero is uniformly bounded down to zero. -/
theorem rho_zero_uniform_le {a x : ℝ} (ha : -1 < a) (hx : 0 < x) (hx₁ : x ≤ 1) :
    rho a 0 x ≤ 3 + 1 / (a + 1) := by
  have h := rho_mul_le ha 0 0 hx hx₁
  simp only [Nat.zero_add] at h
  exact le_of_mul_le_mul_right h (zero_lt_one.trans_le (rho_one_le a 0 hx.le))

/-- The derivative majorant `ρₐ,₁` is integrable at zero for the full range `a > -1`. -/
theorem intervalIntegrable_rho_one {a b : ℝ} (ha : -1 < a) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    IntervalIntegrable (rho a 1) volume 0 b := by
  classical
  unfold rho
  simp only [Nat.cast_one]
  have heq : a + 1 - (1 : ℝ) = a := by ring
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 b := intervalIntegrable_const
  by_cases hi : isNonnegativeInteger a
  · simp only [ite_eq_left hi, heq]
    exact hconst.add (intervalIntegrable_rpow_mul_abs_log ha hb hb₁)
  · simp only [ite_eq_right hi, heq, mul_one]
    exact hconst.add (intervalIntegral.intervalIntegrable_rpow' ha)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- A supplied first-derivative coefficient bound gives a uniform integral bound
on every truncated positive interval, including the logarithmic integer case. -/
theorem intervalIntegral_norm_le_rho_one {D : ℝ → A} {a l b K : ℝ}
    (ha : -1 < a) (hl : 0 ≤ l) (hlb : l ≤ b) (hb₁ : b ≤ 1) (hK : 0 ≤ K)
    (hD : ContinuousOn D (Icc l b))
    (hDb : ∀ t ∈ Icc l b, ‖D t‖ ≤ K * rho a 1 t) :
    (∫ t in l..b, ‖D t‖) ≤ K * ∫ t in (0 : ℝ)..b, rho a 1 t := by
  have hρ := intervalIntegrable_rho_one ha (hl.trans hlb) hb₁
  have hρ' : IntervalIntegrable (rho a 1) volume l b := by
    apply hρ.mono_set
    simpa only [uIcc_of_le hlb, uIcc_of_le (hl.trans hlb)] using
      (Icc_subset_Icc hl le_rfl : Icc l b ⊆ Icc 0 b)
  have hmono := intervalIntegral.integral_mono_on hlb
    (hD.norm.intervalIntegrable_of_Icc hlb) (hρ'.const_mul K) hDb
  rw [intervalIntegral.integral_const_mul] at hmono
  refine hmono.trans (mul_le_mul_of_nonneg_left ?_ hK)
  apply intervalIntegral.integral_mono_interval hl hlb le_rfl _ hρ
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact rho_nonneg a 1 ht.1.le

/-- For a scalar inverse spectral parameter `q`, the remainder equation is
`R' = q (D R) + q² (D C)`, with `D = C'`. -/
def laxRemainderRhs (q C D R : A) : A := q * (D * R) + q ^ 2 * (D * C)

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem norm_laxRemainderRhs_le (q C D R : A) :
    ‖laxRemainderRhs q C D R‖ ≤ ‖q‖ * ‖D‖ * ‖R‖ + ‖q‖ ^ 2 * ‖D‖ * ‖C‖ := by
  have hq2 : ‖q ^ 2‖ ≤ ‖q‖ ^ 2 := norm_pow_le' q (by norm_num)
  calc
    _ ≤ ‖q * (D * R)‖ + ‖q ^ 2 * (D * C)‖ := norm_add_le _ _
    _ ≤ ‖q‖ * (‖D‖ * ‖R‖) + ‖q‖ ^ 2 * (‖D‖ * ‖C‖) := by
      exact add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul hq2 (norm_mul_le _ _)
          (norm_nonneg _) (sq_nonneg _)))
    _ = _ := by ring

/-- Uniform base estimate on a compact positive-parameter interval. All coefficient
and derivative bounds are stated explicitly. The constant identity matrix is absent. -/
theorem laxRemainder_uniform_bound {q : A} {C D R : ℝ → A} {l b K B : ℝ}
    (hlb : l ≤ b) (hK : 0 ≤ K) (_hB : 0 ≤ B)
    (hC : ContinuousOn C (Icc l b)) (hD : ContinuousOn D (Icc l b))
    (hR : ContinuousOn R (Icc l b))
    (hCb : ∀ t ∈ Icc l b, ‖C t‖ ≤ K)
    (hDb : (∫ t in l..b, ‖D t‖) ≤ B)
    (hsmall : ‖q‖ * B ≤ 1 / 2)
    (hLax : ∀ t ∈ Ioo l b, HasDerivAt R (laxRemainderRhs q (C t) (D t) (R t)) t) :
    ∀ t ∈ Icc l b, ‖R t‖ ≤ 2 * (‖R b‖ + ‖q‖ ^ 2 * K * B) := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlb) hR.norm
  have hM : 0 ≤ ‖R m‖ := norm_nonneg _
  have hsub : Icc m b ⊆ Icc l b := Icc_subset_Icc hm.1 le_rfl
  have hcont : ContinuousOn (fun t => laxRemainderRhs q (C t) (D t) (R t)) (Icc m b) := by
    exact ((continuousOn_const.mul ((hD.mono hsub).mul (hR.mono hsub))).add
      (continuousOn_const.mul ((hD.mono hsub).mul (hC.mono hsub))))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm.2 (hR.mono hsub)
    (fun t ht => hLax t ⟨lt_of_le_of_lt hm.1 ht.1, ht.2⟩)
    (hcont.intervalIntegrable_of_Icc hm.2)
  have hpoint (t : ℝ) (ht : t ∈ Ioc m b) :
      ‖laxRemainderRhs q (C t) (D t) (R t)‖ ≤
        ‖D t‖ * (‖q‖ * ‖R m‖ + ‖q‖ ^ 2 * K) := by
    have ht' : t ∈ Icc l b := hsub ⟨ht.1.le, ht.2⟩
    have hRm : ‖R t‖ ≤ ‖R m‖ := hmax ht'
    refine (norm_laxRemainderRhs_le _ _ _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hRm (mul_nonneg (norm_nonneg q) (norm_nonneg (D t))),
      mul_le_mul_of_nonneg_left (hCb t ht') (mul_nonneg (sq_nonneg ‖q‖) (norm_nonneg (D t)))]
  have hDint : IntervalIntegrable (fun t => ‖D t‖) volume l b :=
    hD.norm.intervalIntegrable_of_Icc hlb
  have hDint' : IntervalIntegrable (fun t => ‖D t‖) volume m b :=
    (hD.mono hsub).norm.intervalIntegrable_of_Icc hm.2
  have hInt := intervalIntegral.norm_integral_le_of_norm_le hm.2
    (ae_of_all _ hpoint) (hDint'.mul_const (‖q‖ * ‖R m‖ + ‖q‖ ^ 2 * K))
  rw [intervalIntegral.integral_mul_const] at hInt
  have hmono : (∫ t in m..b, ‖D t‖) ≤ B := by
    refine (intervalIntegral.integral_mono_interval hm.1 hm.2 le_rfl ?_ hDint).trans hDb
    exact ae_of_all _ fun _ => norm_nonneg _
  have hcoef : 0 ≤ ‖q‖ * ‖R m‖ + ‖q‖ ^ 2 * K := by positivity
  have hnorm : ‖R m‖ ≤ ‖R b‖ + B * (‖q‖ * ‖R m‖ + ‖q‖ ^ 2 * K) := by
    have heq : R m = R b - ∫ t in m..b, laxRemainderRhs q (C t) (D t) (R t) := by
      rw [hFTC]
      abel
    have htriangle := norm_sub_le (R b) (∫ t in m..b, laxRemainderRhs q (C t) (D t) (R t))
    rw [← heq] at htriangle
    linarith [mul_le_mul_of_nonneg_right hmono hcoef]
  have hbound : ‖R m‖ ≤ 2 * (‖R b‖ + ‖q‖ ^ 2 * K * B) := by
    apply absorb_half hM hsmall
    nlinarith [hnorm]
  exact fun t ht => (hmax ht).trans hbound

/-- Spectral-parameter form of the base estimate, with the corrected cutoff
`r ≥ 2 B`. The coefficient `q` represents the scalar `1 / ξ`. -/
theorem laxRemainder_uniform_bound_of_radius {q : A} {C D R : ℝ → A} {l b K B H r : ℝ}
    (hlb : l ≤ b) (hK : 0 ≤ K) (hB : 0 ≤ B) (hr : 0 < r) (hBr : 2 * B ≤ r)
    (hq : ‖q‖ ≤ 1 / r) (hbase : ‖R b‖ ≤ H / r ^ 2)
    (hC : ContinuousOn C (Icc l b)) (hD : ContinuousOn D (Icc l b))
    (hR : ContinuousOn R (Icc l b))
    (hCb : ∀ t ∈ Icc l b, ‖C t‖ ≤ K) (hDb : (∫ t in l..b, ‖D t‖) ≤ B)
    (hLax : ∀ t ∈ Ioo l b, HasDerivAt R (laxRemainderRhs q (C t) (D t) (R t)) t) :
    ∀ t ∈ Icc l b, ‖R t‖ ≤ 2 * (H + K * B) / r ^ 2 := by
  have hsmall : ‖q‖ * B ≤ 1 / 2 := by
    have hqr : ‖q‖ * r ≤ 1 := (le_div_iff₀ hr).mp hq
    nlinarith [mul_le_mul_of_nonneg_left hBr (norm_nonneg q)]
  have hq2 : ‖q‖ ^ 2 ≤ 1 / r ^ 2 := by
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg q) hq 2
  intro t ht
  refine (laxRemainder_uniform_bound hlb hK hB hC hD hR hCb hDb hsmall hLax t ht).trans ?_
  calc
    _ ≤ 2 * (H / r ^ 2 + (1 / r ^ 2) * K * B) := by gcongr
    _ = _ := by ring

omit [CompleteSpace A] in
/-- Differentiating the supplied remainder equation yields the exact two-sum
recurrence (93). No Lax identity is inferred from RH labels. -/
theorem iteratedDeriv_laxRemainder {q : A} {C R : ℝ → A} {n : ℕ} {x : ℝ}
    (hC : ContDiffAt ℝ (n + 1) C x) (hR : ContDiffAt ℝ n R x)
    (hLax : ∀ᶠ y in 𝓝 x, HasDerivAt R
      (laxRemainderRhs q (C y) (deriv C y) (R y)) y) :
    iteratedDeriv (n + 1) R x =
      q * (∑ k ∈ Finset.range (n + 1), n.choose k •
        (iteratedDeriv (k + 1) C x * iteratedDeriv (n - k) R x)) +
      q ^ 2 * (∑ k ∈ Finset.range (n + 1), n.choose k •
        (iteratedDeriv (k + 1) C x * iteratedDeriv (n - k) C x)) := by
  have hD : ContDiffAt ℝ n (deriv C) x := hC.derivWithin (by simp)
  have hC' : ContDiffAt ℝ n C x := hC.of_le (by simp)
  have heq : deriv R =ᶠ[𝓝 x] fun y =>
      q * (deriv C y * R y) + q ^ 2 * (deriv C y * C y) :=
    hLax.mono fun y hy => hy.deriv
  rw [iteratedDeriv_succ', heq.iteratedDeriv_eq n,
    iteratedDeriv_fun_add (contDiffAt_const.mul (hD.mul hR)) (contDiffAt_const.mul (hD.mul hC')),
    iteratedDeriv_const_mul q (hD.mul hR), iteratedDeriv_const_mul (q ^ 2) (hD.mul hC'),
    iteratedDeriv_fun_mul hD hR, iteratedDeriv_fun_mul hD hC']
  simp only [← iteratedDeriv_succ', nsmul_eq_mul, mul_assoc]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- One weighted product step in the derivative induction. -/
theorem norm_laxRemainderRhs_le_rho {a x ε cD cR cC : ℝ} {p s : ℕ}
    {q C D R : A} (ha : -1 < a) (hx : 0 < x) (hx₁ : x ≤ 1)
    (hε : 0 ≤ ε) (hcD : 0 ≤ cD) (hcR : 0 ≤ cR) (hcC : 0 ≤ cC)
    (hq : ‖q‖ ≤ 1) (hq₂ : ‖q‖ ^ 2 ≤ ε)
    (hD : ‖D‖ ≤ cD * rho a p x) (hR : ‖R‖ ≤ cR * rho a s x * ε)
    (hC : ‖C‖ ≤ cC * rho a s x) :
    ‖laxRemainderRhs q C D R‖ ≤
      (3 + 1 / (a + 1)) * cD * (cR + cC) * rho a (p + s) x * ε := by
  have hρp := rho_nonneg a p hx.le
  have hρs := rho_nonneg a s hx.le
  have hfirst : ‖q‖ * ‖D‖ * ‖R‖ ≤ (cD * rho a p x) * (cR * rho a s x * ε) := by
    calc
      _ ≤ 1 * (cD * rho a p x) * (cR * rho a s x * ε) := by gcongr
      _ = _ := by ring
  have hsecond : ‖q‖ ^ 2 * ‖D‖ * ‖C‖ ≤ ε * (cD * rho a p x) * (cC * rho a s x) := by
    gcongr
  calc
    _ ≤ (cD * rho a p x) * (cR * rho a s x * ε) +
        ε * (cD * rho a p x) * (cC * rho a s x) :=
      (norm_laxRemainderRhs_le _ _ _ _).trans (add_le_add hfirst hsecond)
    _ = (cD * (cR + cC) * ε) * (rho a p x * rho a s x) := by ring
    _ ≤ (cD * (cR + cC) * ε) * ((3 + 1 / (a + 1)) * rho a (p + s) x) :=
      mul_le_mul_of_nonneg_left (rho_mul_le ha p s hx hx₁) (by positivity)
    _ = _ := by ring

/-- The derivative recurrence collected into one finite sum. -/
def laxRemainderJetRhs (q : A) (C R : ℕ → A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), n.choose k • laxRemainderRhs q (C (n - k)) (C (k + 1)) (R (n - k))

omit [CompleteSpace A] in
theorem iteratedDeriv_laxRemainder_eq_jetRhs {q : A} {C R : ℝ → A} {n : ℕ} {x : ℝ}
    (hC : ContDiffAt ℝ (n + 1) C x) (hR : ContDiffAt ℝ n R x)
    (hLax : ∀ᶠ y in 𝓝 x, HasDerivAt R
      (laxRemainderRhs q (C y) (deriv C y) (R y)) y) :
    iteratedDeriv (n + 1) R x =
      laxRemainderJetRhs q (fun k => iteratedDeriv k C x) (fun k => iteratedDeriv k R x) n := by
  rw [iteratedDeriv_laxRemainder hC hR hLax]
  simp only [laxRemainderJetRhs, laxRemainderRhs, nsmul_add, Finset.sum_add_distrib,
    mul_smul_comm, Finset.mul_sum]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- Explicit weighted induction bound for the finite recurrence. All coefficient
and lower-order remainder bounds are premises, as in the induction after (93). -/
theorem norm_laxRemainderJetRhs_le_rho {q : A} {C R : ℕ → A} {c d : ℕ → ℝ}
    {n : ℕ} {a x ε : ℝ} (ha : -1 < a) (hx : 0 < x) (hx₁ : x ≤ 1) (hε : 0 ≤ ε)
    (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k)
    (hq : ‖q‖ ≤ 1) (hq₂ : ‖q‖ ^ 2 ≤ ε)
    (hC : ∀ k ≤ n + 1, ‖C k‖ ≤ c k * rho a k x)
    (hR : ∀ k ≤ n, ‖R k‖ ≤ d k * rho a k x * ε) :
    ‖laxRemainderJetRhs q C R n‖ ≤
      ((3 + 1 / (a + 1)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c (k + 1) * (d (n - k) + c (n - k))) *
          rho a (n + 1) x * ε := by
  unfold laxRemainderJetRhs
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        ((3 + 1 / (a + 1)) * c (k + 1) * (d (n - k) + c (n - k)) * rho a (n + 1) x * ε) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hind : (k + 1) + (n - k) = n + 1 := by omega
      refine norm_nsmul_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← hind]
      exact norm_laxRemainderRhs_le_rho ha hx hx₁ hε (hc _) (hd _) (hc _) hq hq₂
        (hC _ (by omega)) (hR _ (by omega)) (hC _ (by omega))
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- Recursively computed constants for the finite derivative induction. -/
def laxRemainderMajorant (a : ℝ) (c : ℕ → ℝ) (d₀ : ℝ) : ℕ → ℝ
  | 0 => d₀
  | n + 1 => (3 + 1 / (a + 1)) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c (k + 1) *
        (laxRemainderMajorant a c d₀ (n - k) + c (n - k))
termination_by n => n
decreasing_by omega

theorem laxRemainderMajorant_nonneg {a d₀ : ℝ} {c : ℕ → ℝ}
    (ha : -1 < a) (hc : ∀ k, 0 ≤ c k) (hd₀ : 0 ≤ d₀) (n : ℕ) :
    0 ≤ laxRemainderMajorant a c d₀ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [laxRemainderMajorant] using hd₀
    | succ n =>
      rw [laxRemainderMajorant]
      have hapos : 0 < a + 1 := by linarith
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _))
        (add_nonneg (ih (n - k) (by omega)) (hc _))

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- Complete finite-order weighted induction from the explicit recurrence. This
allows the parameter interval and constants to depend on the requested order `N`. -/
theorem norm_laxRemainderJets_le_rho {q : A} {C R : ℕ → A} {c : ℕ → ℝ}
    {N : ℕ} {a x ε d₀ : ℝ} (ha : -1 < a) (hx : 0 < x) (hx₁ : x ≤ 1)
    (hε : 0 ≤ ε) (hc : ∀ k, 0 ≤ c k) (hd₀ : 0 ≤ d₀)
    (hq : ‖q‖ ≤ 1) (hq₂ : ‖q‖ ^ 2 ≤ ε)
    (hC : ∀ k ≤ N, ‖C k‖ ≤ c k * rho a k x)
    (hbase : ‖R 0‖ ≤ d₀ * rho a 0 x * ε)
    (hrec : ∀ n < N, R (n + 1) = laxRemainderJetRhs q C R n) :
    ∀ n ≤ N, ‖R n‖ ≤ laxRemainderMajorant a c d₀ n * rho a n x * ε := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simpa only [laxRemainderMajorant] using hbase
    | succ n =>
      rw [hrec n (by omega), laxRemainderMajorant]
      apply norm_laxRemainderJetRhs_le_rho ha hx hx₁ hε hc
        (laxRemainderMajorant_nonneg ha hc hd₀) hq hq₂
      · exact fun k hk => hC k (by omega)
      · exact fun k hk => ih k (by omega) (by omega)

omit [CompleteSpace A] in
/-- Local weighted bounds for the actual parameter derivatives of a supplied Lax
remainder. No uniformity of the coefficient estimates is silently assumed. -/
theorem norm_iteratedDeriv_laxRemainder_le_rho {q : A} {C R : ℝ → A} {c : ℕ → ℝ}
    {N : ℕ} {a x ε d₀ : ℝ} (ha : -1 < a) (hx : 0 < x) (hx₁ : x ≤ 1)
    (hε : 0 ≤ ε) (hc : ∀ k, 0 ≤ c k) (hd₀ : 0 ≤ d₀)
    (hq : ‖q‖ ≤ 1) (hq₂ : ‖q‖ ^ 2 ≤ ε)
    (hC : ContDiffAt ℝ N C x) (hR : ContDiffAt ℝ N R x)
    (hcoeff : ∀ k ≤ N, ‖iteratedDeriv k C x‖ ≤ c k * rho a k x)
    (hbase : ‖R x‖ ≤ d₀ * rho a 0 x * ε)
    (hLax : ∀ᶠ y in 𝓝 x, HasDerivAt R
      (laxRemainderRhs q (C y) (deriv C y) (R y)) y) :
    ∀ n ≤ N, ‖iteratedDeriv n R x‖ ≤
      laxRemainderMajorant a c d₀ n * rho a n x * ε := by
  apply norm_laxRemainderJets_le_rho ha hx hx₁ hε hc hd₀ hq hq₂ hcoeff
    (by simpa only [iteratedDeriv_zero] using hbase)
  intro n hn
  exact iteratedDeriv_laxRemainder_eq_jetRhs
    (hC.of_le (by exact_mod_cast (show n + 1 ≤ N by omega)))
    (hR.of_le (by exact_mod_cast (show n ≤ N by omega))) hLax

omit [CompleteSpace A] in
/-- Spectral-radius form of the finite-order derivative estimate (84). -/
theorem norm_iteratedDeriv_laxRemainder_le_div_sq {q : A} {C R : ℝ → A} {c : ℕ → ℝ}
    {N : ℕ} {a x r d₀ : ℝ} (ha : -1 < a) (hx : 0 < x) (hx₁ : x ≤ 1)
    (hr : 1 ≤ r) (hc : ∀ k, 0 ≤ c k) (hd₀ : 0 ≤ d₀) (hq : ‖q‖ ≤ 1 / r)
    (hC : ContDiffAt ℝ N C x) (hR : ContDiffAt ℝ N R x)
    (hcoeff : ∀ k ≤ N, ‖iteratedDeriv k C x‖ ≤ c k * rho a k x)
    (hbase : ‖R x‖ ≤ d₀ * rho a 0 x / r ^ 2)
    (hLax : ∀ᶠ y in 𝓝 x, HasDerivAt R
      (laxRemainderRhs q (C y) (deriv C y) (R y)) y) :
    ∀ n ≤ N, ‖iteratedDeriv n R x‖ ≤
      laxRemainderMajorant a c d₀ n * rho a n x / r ^ 2 := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hq₁ : ‖q‖ ≤ 1 := hq.trans ((div_le_iff₀ hr₀).mpr (by simpa using hr))
  have hq₂ : ‖q‖ ^ 2 ≤ 1 / r ^ 2 := by
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg q) hq 2
  have h := norm_iteratedDeriv_laxRemainder_le_rho ha hx hx₁
    (show 0 ≤ 1 / r ^ 2 by positivity) hc hd₀ hq₁ hq₂ hC hR hcoeff
    (by simpa only [div_eq_mul_inv, one_div, one_mul] using hbase) hLax
  simpa only [div_eq_mul_inv, one_div, one_mul] using h

end
end PainleveOrthogonalSymplectic
