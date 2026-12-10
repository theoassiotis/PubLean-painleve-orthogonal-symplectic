module

public import PainleveOrthogonalSymplectic.MomentMajorants
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Section 6 passage from logarithmic jets to Laplace jets.
The hypotheses are bounds for actual derivatives. In particular, they must
come from the differentiated estimates of Proposition 4.3 and the finite-rank
correction, rather than by differentiating Proposition 1.9's remainder. -/

open Filter Finset MeasureTheory Set
open scoped Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem iteratedDeriv_exp_recurrence {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Ioi 0)) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (n + 1) (fun t => Real.exp (g t)) x =
      ∑ k : Fin (n + 1), (n.choose k.val : ℝ) * iteratedDeriv (k.val + 1) g x *
        iteratedDeriv (n - k.val) (fun t => Real.exp (g t)) x := by
  have heq : deriv (fun t => Real.exp (g t)) =ᶠ[𝓝 x]
      (deriv g * fun t => Real.exp (g t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have hD := ((hg.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)).hasDerivAt.exp
    simpa only [Pi.mul_apply, mul_comm] using hD.deriv
  have hgAt := hg.contDiffAt (Ioi_mem_nhds hx)
  rw [iteratedDeriv_succ', heq.iteratedDeriv_eq n,
    iteratedDeriv_mul (hgAt.derivWithin (m := n) (by simp)) (hgAt.exp.of_le (by simp))]
  simp only [iteratedDeriv_succ']
  exact (Fin.sum_univ_eq_sum_range _ _).symm

/-- Uniform bounds for logarithmic derivatives through order `n` give a
uniform rho bound for the `n`th derivative of their exponential. Only the
finitely many required logarithmic jets are assumed. -/
theorem exp_jet_bound_of_log_jets {ι : Type*} {a δ M : ℝ}
    {g : ι → ℝ → ℝ} (ha : -1 < a) (hδ₁ : δ ≤ 1) (hM : 0 < M)
    (hg : ∀ i, ContDiffOn ℝ ⊤ (g i) (Ioi 0))
    (hExp : ∀ i x, x ∈ Ioc 0 δ → Real.exp (g i x) ≤ M)
    (n : ℕ)
    (hJets : ∀ j, 0 < j → j ≤ n → ∃ C > (0 : ℝ),
      ∀ i x, x ∈ Ioc 0 δ → |iteratedDeriv j (g i) x| ≤ C * rho a j x) :
    ∃ K > (0 : ℝ), ∀ i x, x ∈ Ioc 0 δ →
      |iteratedDeriv n (fun t => Real.exp (g i t)) x| ≤ K * rho a n x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨M, hM, fun i x hx => ?_⟩
      simpa only [iteratedDeriv_zero, abs_of_pos (Real.exp_pos _)] using
        (hExp i x hx).trans (le_mul_of_one_le_right hM.le (rho_one_le a 0 hx.1.le))
    | succ n =>
      classical
      choose A hApos hA using fun k : Fin (n + 1) =>
        hJets (k.val + 1) (Nat.succ_pos _) (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt))
      choose B hBpos hB using fun k : Fin (n + 1) =>
        ih (n - k.val) (by omega)
          (fun j hj hjn => hJets j hj (by omega))
      let Q : ℝ := 3 + 1 / (a + 1)
      let coeff (k : Fin (n + 1)) : ℝ := (n.choose k.val : ℝ) * A k * B k * Q
      let K : ℝ := (∑ k : Fin (n + 1), coeff k) + 1
      have hQ : 0 ≤ Q := by
        dsimp only [Q]
        have : 0 < a + 1 := by linarith
        positivity
      have hcoeff (k : Fin (n + 1)) : 0 ≤ coeff k := by
        dsimp only [coeff]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hApos k).le)
          (hBpos k).le) hQ
      have hK : 0 < K := by
        dsimp only [K]
        linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => hcoeff k)]
      refine ⟨K, hK, fun i x hx => ?_⟩
      rw [iteratedDeriv_exp_recurrence (hg i) n hx.1]
      calc
        _ ≤ ∑ k : Fin (n + 1),
            |(n.choose k.val : ℝ) * iteratedDeriv (k.val + 1) (g i) x *
              iteratedDeriv (n - k.val) (fun t => Real.exp (g i t)) x| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (n + 1), coeff k * rho a (n + 1) x := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hc : 0 ≤ (n.choose k.val : ℝ) * A k * B k :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hApos k).le) (hBpos k).le
          have hr := rho_mul_le ha (k.val + 1) (n - k.val) hx.1 (hx.2.trans hδ₁)
          have hindex : k.val + 1 + (n - k.val) = n + 1 := by omega
          rw [hindex] at hr
          calc
            _ ≤ ((n.choose k.val : ℝ) * (A k * rho a (k.val + 1) x)) *
                (B k * rho a (n - k.val) x) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hA k i x hx) (Nat.cast_nonneg _))
                (hB k i x hx) (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (hApos k).le (rho_nonneg a _ hx.1.le)))
            _ = ((n.choose k.val : ℝ) * A k * B k) *
                (rho a (k.val + 1) x * rho a (n - k.val) x) := by ring
            _ ≤ ((n.choose k.val : ℝ) * A k * B k) * (Q * rho a (n + 1) x) :=
              mul_le_mul_of_nonneg_left hr hc
            _ = coeff k * rho a (n + 1) x := by dsimp only [coeff]; ring
        _ = (∑ k : Fin (n + 1), coeff k) * rho a (n + 1) x :=
          (Finset.sum_mul ..).symm
        _ ≤ K * rho a (n + 1) x := by
          apply mul_le_mul_of_nonneg_right _ (rho_nonneg a _ hx.1.le)
          dsimp only [K]
          exact le_add_of_nonneg_right zero_le_one

/-- The preceding estimate applied to `g_N = log L_N`. Positivity identifies
the exponential with `L_N` on a neighborhood of every positive point. -/
theorem laplace_jet_bound_of_log_jets {ι : Type*} {a δ M : ℝ}
    {L : ι → ℝ → ℝ} (ha : -1 < a) (hδ₁ : δ ≤ 1) (hM : 0 < M)
    (hL : ∀ i, ContDiffOn ℝ ⊤ (L i) (Ioi 0))
    (hPos : ∀ i x, 0 < x → 0 < L i x)
    (hUpper : ∀ i x, x ∈ Ioc 0 δ → L i x ≤ M)
    (n : ℕ)
    (hJets : ∀ j, 0 < j → j ≤ n → ∃ C > (0 : ℝ),
      ∀ i x, x ∈ Ioc 0 δ →
        |iteratedDeriv j (fun t => Real.log (L i t)) x| ≤ C * rho a j x) :
    ∃ K > (0 : ℝ), ∀ i x, x ∈ Ioc 0 δ →
      |iteratedDeriv n (L i) x| ≤ K * rho a n x := by
  have hg (i : ι) : ContDiffOn ℝ ⊤ (fun t => Real.log (L i t)) (Ioi 0) :=
    (hL i).log (fun x hx => (hPos i x hx).ne')
  have hExp (i : ι) (x : ℝ) (hx : x ∈ Ioc 0 δ) :
      Real.exp (Real.log (L i x)) ≤ M := by
    rw [Real.exp_log (hPos i x hx.1)]
    exact hUpper i x hx
  obtain ⟨K, hK, hBound⟩ := exp_jet_bound_of_log_jets ha hδ₁ hM hg hExp n hJets
  refine ⟨K, hK, fun i x hx => ?_⟩
  have heq : (fun t => Real.exp (Real.log (L i t))) =ᶠ[𝓝 x] L i := by
    filter_upwards [Ioi_mem_nhds hx.1] with t ht
    exact Real.exp_log (hPos i t ht)
  rw [← heq.iteratedDeriv_eq n]
  exact hBound i x hx

/-- The weighted-average estimate used in (174). Its constants depend on
`a,j,k`, while the radius, input function and its bound may vary. The weight
leaves the integrable exponent `a` when `j = k+1`. -/
theorem weighted_average_rho_bound {a : ℝ} (ha : -1 < a) {j k : ℕ}
    (hjk : j ≤ k + 1) :
    ∃ K > (0 : ℝ), ∀ {δ C : ℝ} {f : ℝ → ℝ}, 0 ≤ C →
      ContinuousOn f (Ioi 0) →
      (∀ t ∈ Ioc 0 δ, |f t| ≤ C * rho a j t) →
      ∀ x ∈ Ioc 0 δ,
        IntervalIntegrable (fun y : ℝ => y ^ k * f (x * y)) volume 0 1 ∧
        |∫ y in (0 : ℝ)..1, y ^ k * f (x * y)| ≤ (C * K) * rho a j x := by
  obtain ⟨K, hK, hAvg⟩ := rho_average_bound ha hjk
  refine ⟨K, hK, fun {δ C f} hC hf hBound x hx => ?_⟩
  have hρ := hAvg x hx.1
  have hI := hρ.1.const_mul C
  have hpoint (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) :
      ‖y ^ k * f (x * y)‖ ≤ C * (y ^ k * rho a j (x * y)) := by
    have ht : x * y ∈ Ioc 0 δ :=
      ⟨mul_pos hx.1 hy.1, (mul_le_of_le_one_right hx.1.le hy.2).trans hx.2⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy.1.le _), Real.norm_eq_abs]
    calc
      _ ≤ y ^ k * (C * rho a j (x * y)) :=
        mul_le_mul_of_nonneg_left (hBound (x * y) ht) (pow_nonneg hy.1.le _)
      _ = _ := by ring
  have hCont : ContinuousOn (fun y : ℝ => y ^ k * f (x * y)) (Ioc 0 1) :=
    (continuousOn_id.pow k).mul (hf.comp (continuous_const.mul continuous_id).continuousOn
      (fun y hy => mul_pos hx.1 hy.1))
  have hInt : IntervalIntegrable (fun y : ℝ => y ^ k * f (x * y)) volume 0 1 := by
    refine hI.mono_fun' ?_ ?_
    · rw [uIoc_of_le zero_le_one]
      exact hCont.aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le zero_le_one]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy => hpoint y hy
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ y in (0 : ℝ)..1, C * (y ^ k * rho a j (x * y)) := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le
        zero_le_one (ae_of_all _ fun y hy => hpoint y hy) hI
    _ = C * ∫ y in (0 : ℝ)..1, y ^ k * rho a j (x * y) :=
      intervalIntegral.integral_const_mul C _
    _ ≤ C * (K * rho a j x) := mul_le_mul_of_nonneg_left hρ.2 hC
    _ = _ := by ring

/-- An exact averaged-derivative formula, once proved by differentiation
under the integral, transfers the actual Proposition 4.3/correction jet
bound to the corresponding logarithmic jet. No asymptotic differentiation
is inferred by this lemma. -/
theorem log_jet_bound_of_averaged_formula {ι : Type*} {a δ C : ℝ}
    {G D : ι → ℝ → ℝ} {j : ℕ} (ha : -1 < a) (hj : 0 < j) (hC : 0 ≤ C)
    (hD : ∀ i, ContinuousOn (D i) (Ioi 0))
    (hBound : ∀ i x, x ∈ Ioc 0 δ → |D i x| ≤ C * rho a j x)
    (hFormula : ∀ i x, x ∈ Ioc 0 δ →
      iteratedDeriv j (G i) x = ∫ y in (0 : ℝ)..1, y ^ (j - 1) * D i (x * y)) :
    ∃ K > (0 : ℝ), ∀ i x, x ∈ Ioc 0 δ →
      |iteratedDeriv j (G i) x| ≤ K * rho a j x := by
  obtain ⟨K, hK, hAvg⟩ := weighted_average_rho_bound ha
    (show j ≤ (j - 1) + 1 by omega)
  refine ⟨C * K + 1, by positivity, fun i x hx => ?_⟩
  rw [hFormula i x hx]
  exact (hAvg hC (hD i) (hBound i) x hx).2.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (rho_nonneg a j hx.1.le))

/-- Derivative-dependent radii can be replaced by one radius for the finite
prefix needed at any fixed moment order. This preserves uniformity in the
family index, for example all ranks above the common `N₀(a)`. -/
theorem laplace_jet_bound_of_local_log_jets {ι : Type*} {a M : ℝ}
    {L : ι → ℝ → ℝ} (ha : -1 < a) (hM : 0 < M)
    (hL : ∀ i, ContDiffOn ℝ ⊤ (L i) (Ioi 0))
    (hPos : ∀ i x, 0 < x → 0 < L i x)
    (hUpper : ∀ i x, x ∈ Ioc (0 : ℝ) 1 → L i x ≤ M)
    (hJets : ∀ j, 0 < j → ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ i x, x ∈ Ioc 0 δ →
        |iteratedDeriv j (fun t => Real.log (L i t)) x| ≤ C * rho a j x)
    (n : ℕ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∀ i x, x ∈ Ioc 0 δ →
      |iteratedDeriv n (L i) x| ≤ K * rho a n x := by
  have hPrefix : ∀ m : ℕ, ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ j, 0 < j → j ≤ m → ∃ C > (0 : ℝ), ∀ i x, x ∈ Ioc 0 δ →
        |iteratedDeriv j (fun t => Real.log (L i t)) x| ≤ C * rho a j x := by
    intro m
    induction m with
    | zero =>
      refine ⟨1 / 2, by norm_num, fun j hj hjm => ?_⟩
      omega
    | succ m ih =>
      obtain ⟨δ₀, hδ₀, hOld⟩ := ih
      obtain ⟨δ₁, hδ₁, C₁, hC₁, hNew⟩ := hJets (m + 1) (Nat.succ_pos _)
      refine ⟨min δ₀ δ₁, ⟨lt_min hδ₀.1 hδ₁.1, (min_le_left _ _).trans_lt hδ₀.2⟩,
        fun j hj hjm => ?_⟩
      by_cases hEq : j = m + 1
      · subst j
        exact ⟨C₁, hC₁, fun i x hx => hNew i x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩⟩
      · obtain ⟨C, hC, hBound⟩ := hOld j hj (by omega)
        exact ⟨C, hC, fun i x hx => hBound i x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩⟩
  obtain ⟨δ, hδ, hBounds⟩ := hPrefix n
  obtain ⟨K, hK, hBound⟩ := laplace_jet_bound_of_log_jets ha hδ.2.le hM hL hPos
    (fun i x hx => hUpper i x ⟨hx.1, hx.2.trans hδ.2.le⟩) n hBounds
  exact ⟨δ, hδ, K, hK, hBound⟩

end

end PainleveOrthogonalSymplectic
