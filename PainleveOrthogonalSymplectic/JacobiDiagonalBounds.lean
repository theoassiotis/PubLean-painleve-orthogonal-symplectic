module

public import PainleveOrthogonalSymplectic.JacobiKernelLimit
public import SymplecticOrthogonal.JacobiProjectionLaw
import all SymplecticOrthogonal.JacobiProjectionLimit
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Components of the finite Jacobi diagonal estimates in Lemma 5.1.

The energy estimate is stated with an explicit primitive of the potential bound.
This retains the factor `1 / k`, which is essential when the starting point is of
order `1 / k`; replacing the potential by a constant before integration would
lose the uniformity in the polynomial degree.
-/

@[expose] public noncomputable section

open Set Finset MeasureTheory SymplecticOrthogonal
open scoped Topology

namespace PainleveOrthogonalSymplectic

/-- Frequency in the Liouville form of the shifted Jacobi equation. -/
def jacobiLiouvilleFrequency (a b : ℝ) (n : ℕ) : ℝ :=
  n + (a + b + 1) / 2

/-- The Liouville potential, expressed in `x = sin²(θ/2)` coordinates. -/
def jacobiLiouvillePotential (a b x : ℝ) : ℝ :=
  (1 / 4 - a ^ 2) / (4 * x) + (1 / 4 - b ^ 2) / (4 * (1 - x))

/-- Logarithmic derivative of the Liouville multiplier
`x^(a/2+1/4) (1-x)^(b/2+1/4)`. -/
def jacobiLiouvilleLogDeriv (a b x : ℝ) : ℝ :=
  (a / 2 + 1 / 4) / x - (b / 2 + 1 / 4) / (1 - x)

/-- The polynomial ODE, evaluated at an arbitrary real point. -/
theorem jacobiEndpointPolynomial_ode_eval (a b : ℝ) (ha : -1 < a)
    (n : ℕ) (x : ℝ) :
    (x - x ^ 2) * (jacobiEndpointPolynomial a b n).derivative.derivative.eval x +
      (a + 1 - (a + b + 2) * x) *
        (jacobiEndpointPolynomial a b n).derivative.eval x +
      ((n : ℝ) * (n + a + b + 1)) *
        (jacobiEndpointPolynomial a b n).eval x = 0 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval x)
    (jacobiEndpointPolynomial_ode a b ha n)
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_zero] using h

/-- Algebraic cancellation of the first derivative in the Liouville transform. -/
theorem jacobiLiouville_coeff_identity (a b x : ℝ) (n : ℕ)
    (hx : x ≠ 0) (hx₁ : 1 - x ≠ 0) :
    x * (1 - x) *
        (-(a / 2 + 1 / 4) / x ^ 2 - (b / 2 + 1 / 4) / (1 - x) ^ 2 +
          jacobiLiouvilleLogDeriv a b x ^ 2) +
      (1 / 2 - x) * jacobiLiouvilleLogDeriv a b x +
      jacobiLiouvilleFrequency a b n ^ 2 + jacobiLiouvillePotential a b x =
        (n : ℝ) * (n + a + b + 1) := by
  unfold jacobiLiouvilleLogDeriv jacobiLiouvilleFrequency jacobiLiouvillePotential
  field_simp
  <;> ring

/-- The transformed ODE expressed in value, first-derivative and second-derivative jets.
The multipliers `v²=x(1-x)` and `v'=1/2-x` are exactly those of
`x(θ)=(1-cos θ)/2`. -/
theorem jacobiLiouville_ode_of_jets (a b x p p₁ p₂ r v : ℝ) (n : ℕ)
    (hx : x ≠ 0) (hx₁ : 1 - x ≠ 0)
    (hv : v ^ 2 = x * (1 - x))
    (hp : (x - x ^ 2) * p₂ + (a + 1 - (a + b + 2) * x) * p₁ +
      ((n : ℝ) * (n + a + b + 1)) * p = 0) :
    r * (v ^ 2 *
        (p₂ + 2 * jacobiLiouvilleLogDeriv a b x * p₁ +
          (-(a / 2 + 1 / 4) / x ^ 2 - (b / 2 + 1 / 4) / (1 - x) ^ 2 +
            jacobiLiouvilleLogDeriv a b x ^ 2) * p) +
      (1 / 2 - x) * (p₁ + jacobiLiouvilleLogDeriv a b x * p)) +
      (jacobiLiouvilleFrequency a b n ^ 2 + jacobiLiouvillePotential a b x) * (r * p) = 0 := by
  have hcoeff := jacobiLiouville_coeff_identity a b x n hx hx₁
  have hfirst : x * (1 - x) * 2 * jacobiLiouvilleLogDeriv a b x + (1 / 2 - x) =
      a + 1 - (a + b + 2) * x := by
    unfold jacobiLiouvilleLogDeriv
    field_simp
    <;> ring
  rw [hv]
  linear_combination r * hp + r * p * hcoeff + r * p₁ * hfirst

/-- Oscillator energy at frequency `k`. -/
def oscillatorEnergy (k u v : ℝ) : ℝ := u ^ 2 + (v / k) ^ 2

theorem oscillatorEnergy_nonneg (k u v : ℝ) : 0 ≤ oscillatorEnergy k u v := by
  unfold oscillatorEnergy
  positivity

/-- Exact energy derivative for `u'=v`, `v'=-(k²+V)u`. -/
theorem hasDerivAt_oscillatorEnergy {u v : ℝ → ℝ} {k V t : ℝ} (hk : k ≠ 0)
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (-(k ^ 2 + V) * u t) t) :
    HasDerivAt (fun s => oscillatorEnergy k (u s) (v s))
      (-2 * V * u t * v t / k ^ 2) t := by
  change HasDerivAt (fun s => u s ^ 2 + (v s / k) ^ 2) _ t
  convert (hu.fun_pow 2).add ((hv.div_const k).fun_pow 2) using 1
  norm_num
  field_simp [hk]
  <;> ring

/-- The energy growth loses only `|V|/k`, rather than a bound of order `k`. -/
theorem oscillatorEnergy_deriv_bound {k V u v : ℝ} (hk : 0 < k) :
    |-2 * V * u * v / k ^ 2| ≤ |V| / k * oscillatorEnergy k u v := by
  have hsq := sq_nonneg (|u| - |v / k|)
  have htwo : 2 * |u| * |v / k| ≤ oscillatorEnergy k u v := by
    simpa only [oscillatorEnergy, sq_abs] using
      (show 2 * |u| * |v / k| ≤ u ^ 2 + (v / k) ^ 2 by nlinarith [sq_abs u, sq_abs (v / k)])
  calc
    _ = (|V| / k) * (2 * |u| * |v / k|) := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hk),
        abs_div, abs_of_pos hk]
      norm_num
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htwo (div_nonneg (abs_nonneg _) hk.le)

/-- Propagation of Liouville energy with the integrated potential bound.
Only the increment of `Q` occurs in the exponential. -/
theorem oscillatorEnergy_le_exp_of_majorant {u v V Q q : ℝ → ℝ} {k s t : ℝ}
    (hk : 0 < k) (hst : s ≤ t)
    (hu : ∀ x ∈ Icc s t, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc s t, HasDerivAt v (-(k ^ 2 + V x) * u x) x)
    (hQ : ∀ x ∈ Icc s t, HasDerivAt Q (q x) x)
    (hbound : ∀ x ∈ Icc s t, |V x| / k ≤ q x) :
    oscillatorEnergy k (u t) (v t) ≤
      oscillatorEnergy k (u s) (v s) * Real.exp (Q t - Q s) := by
  let E (x : ℝ) := oscillatorEnergy k (u x) (v x)
  let g (x : ℝ) := E x * Real.exp (-Q x)
  have hE (x : ℝ) (hx : x ∈ Icc s t) :
      HasDerivAt E (-2 * V x * u x * v x / k ^ 2) x :=
    hasDerivAt_oscillatorEnergy hk.ne' (hu x hx) (hv x hx)
  have hg (x : ℝ) (hx : x ∈ Icc s t) :
      HasDerivAt g ((-2 * V x * u x * v x / k ^ 2 - q x * E x) *
        Real.exp (-Q x)) x := by
    convert (hE x hx).mul ((hQ x hx).neg.exp) using 1 <;> dsimp [g] <;> ring
  have hg₀ (x : ℝ) (hx : x ∈ Icc s t) :
      -2 * V x * u x * v x / k ^ 2 - q x * E x ≤ 0 := by
    have hb := (le_abs_self (-2 * V x * u x * v x / k ^ 2)).trans
      (oscillatorEnergy_deriv_bound (V := V x) (u := u x) (v := v x) hk)
    exact sub_nonpos.mpr (hb.trans
      (mul_le_mul_of_nonneg_right (hbound x hx) (oscillatorEnergy_nonneg k (u x) (v x))))
  have hanti : AntitoneOn g (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg x (interior_subset hx)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hg₀ x (interior_subset hx)) (Real.exp_nonneg _)
  have hgt := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  calc
    _ = g t * Real.exp (Q t) := by
      dsimp [g, E]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ g s * Real.exp (Q t) := mul_le_mul_of_nonneg_right hgt (Real.exp_nonneg _)
    _ = _ := by
      dsimp [g, E]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The exact-primitive version of the energy inequality. -/
theorem oscillatorEnergy_le_exp_of_primitive {u v V Q : ℝ → ℝ} {k s t : ℝ}
    (hk : 0 < k) (hst : s ≤ t)
    (hu : ∀ x ∈ Icc s t, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc s t, HasDerivAt v (-(k ^ 2 + V x) * u x) x)
    (hQ : ∀ x ∈ Icc s t, HasDerivAt Q (|V x| / k) x) :
    oscillatorEnergy k (u t) (v t) ≤
      oscillatorEnergy k (u s) (v s) * Real.exp (Q t - Q s) :=
  oscillatorEnergy_le_exp_of_majorant hk hst hu hv hQ (fun _ _ => le_rfl)

/-- Explicit propagation for a constant plus inverse-square potential.
At a starting point `s` proportional to `1/k`, the term `B/(k*s)` is bounded. -/
theorem oscillatorEnergy_le_exp_inverseSquare {u v V : ℝ → ℝ} {k s t A B : ℝ}
    (hk : 0 < k) (hs : 0 < s) (hst : s ≤ t)
    (hu : ∀ x ∈ Icc s t, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc s t, HasDerivAt v (-(k ^ 2 + V x) * u x) x)
    (hV : ∀ x ∈ Icc s t, |V x| ≤ A + B / x ^ 2) :
    oscillatorEnergy k (u t) (v t) ≤ oscillatorEnergy k (u s) (v s) *
      Real.exp (((A * t - B / t) - (A * s - B / s)) / k) := by
  let Q (x : ℝ) := (A * x - B / x) / k
  have hQ (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt Q ((A + B / x ^ 2) / k) x := by
    have hx₀ : x ≠ 0 := (hs.trans_le hx.1).ne'
    convert (((hasDerivAt_id x).const_mul A).sub
      ((hasDerivAt_inv hx₀).const_mul B)).div_const k using 1
    · ext y
      simp only [Q, div_eq_mul_inv, Pi.sub_apply, id_eq]
    · simp only [div_eq_mul_inv]
      ring
  have h := oscillatorEnergy_le_exp_of_majorant hk hst hu hv hQ
    (fun x hx => div_le_div_of_nonneg_right (hV x hx) hk.le)
  simpa only [Q, ← sub_div] using h

open private jacobiMehlerHeine_bound from SymplecticOrthogonal.JacobiProjectionLimit

/-- A degree-uniform bound for the regular endpoint polynomial on its natural
`n⁻²` scale, including degree zero. -/
theorem exists_jacobiEndpointPolynomial_bound (a b R : ℝ) (ha : -1 < a)
    (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (x : ℝ), 0 ≤ x → (n : ℝ) ^ 2 * x ≤ R →
      |(jacobiEndpointPolynomial a b n).eval x| ≤ B := by
  obtain ⟨B, hB, hP⟩ := jacobiMehlerHeine_bound a b R ha
  refine ⟨B, hB, fun n x hx hn => ?_⟩
  by_cases hn₀ : 0 < n
  · have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn₀.ne'
    have h := hP n ((n : ℝ) ^ 2 * x) (by rw [abs_of_nonneg (by positivity)]; exact hn)
    rw [jacobiMehlerHeinePolynomial_eq_eval a b hn₀, mul_div_cancel_left₀ x (pow_ne_zero 2 hnreal)] at h
    exact h
  · have hnzero : n = 0 := Nat.eq_zero_of_not_pos hn₀
    subst n
    simpa [jacobiMehlerHeinePolynomial, jacobiEndpointPolynomial,
      jacobiEndpointCoefficient, jacobiScaledRatio] using hP 0 0 (by simpa using hR)

/-- Uniform reciprocal-norm estimate for the positive degrees, in the full shape range. -/
theorem exists_inv_jacobiEndpointSqNorm_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      (jacobiEndpointSqNorm a b n)⁻¹ ≤ C * (n : ℝ) ^ (2 * a + 1) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _
    (tendsto_jacobiEndpointSqNorm_inv_scaled ha hb)).exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun n hn => ?_⟩
  have hnorm := (hC _ (Set.mem_range_self n)).trans (le_max_left C 0)
  have hle : (jacobiEndpointSqNorm a b n)⁻¹ / (n : ℝ) ^ (2 * a + 1) ≤ max C 0 :=
    (le_abs_self _).trans hnorm
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)).mp hle

/-- The second endpoint factor is uniformly bounded away from the right endpoint. -/
theorem jacobi_right_weight_bound (b x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    (1 - x) ^ b ≤ max 1 ((3 / 4 : ℝ) ^ b) := by
  by_cases hb : 0 ≤ b
  · exact (Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) hb).trans
      (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 3 / 4)
      (by linarith [hx.2]) (le_of_lt (lt_of_not_ge hb))).trans (le_max_right _ _)

/-- A Jacobi wave square in polynomial coordinates. -/
theorem jacobiWave_sq_eq (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    jacobiWave a b (jacobiEndpointSqNorm a b) n x ^ 2 =
      jacobiWeight a b x * (jacobiEndpointPolynomial a b n).eval x ^ 2 /
        jacobiEndpointSqNorm a b n := by
  rw [jacobiWave, div_pow, mul_pow,
    Real.sq_sqrt (jacobiWeight_pos hx).le,
    Real.sq_sqrt (jacobiEndpointSqNorm_pos n ha hb).le]

/-- Diagonal kernel reduction: a uniform bound on individual normalized waves
sums with exactly the rank factor. -/
theorem jacobiProjectionKernel_diag_le_of_wave_sq_le (a b x D : ℝ) (N : ℕ)
    (hD : ∀ n < N, jacobiWave a b (jacobiEndpointSqNorm a b) n x ^ 2 ≤ D) :
    jacobiProjectionKernel a b (jacobiEndpointSqNorm a b) N x x ≤ (N : ℝ) * D := by
  unfold jacobiProjectionKernel
  simp_rw [← sq]
  calc
    _ ≤ ∑ _j : Fin N, D := Finset.sum_le_sum fun j _ => hD j.val j.isLt
    _ = _ := by simp

/-- Local endpoint reduction before summing the reciprocal polynomial norms. -/
theorem exists_jacobiProjectionKernel_diag_endpoint_normSum_bound (a b R : ℝ)
    (ha : -1 < a) (hb : -1 < b) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x : ℝ), 0 < x → x ≤ 1 / 4 →
      (N : ℝ) ^ 2 * x ≤ R →
      jacobiProjectionKernel a b (jacobiEndpointSqNorm a b) N x x ≤
        C * x ^ a * ∑ j : Fin N, (jacobiEndpointSqNorm a b j.val)⁻¹ := by
  obtain ⟨B, hB, hP⟩ := exists_jacobiEndpointPolynomial_bound a b R ha hR
  let W : ℝ := max 1 ((3 / 4 : ℝ) ^ b)
  have hW : 0 ≤ W := zero_le_one.trans (le_max_left _ _)
  refine ⟨W * B ^ 2, by positivity, fun N x hx hx₁ hNx => ?_⟩
  have hxmem : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, by linarith⟩
  have hxp : 0 ≤ x ^ a := Real.rpow_nonneg hx.le _
  have hweight : jacobiWeight a b x ≤ x ^ a * W := by
    exact mul_le_mul_of_nonneg_left (jacobi_right_weight_bound b x ⟨hx.le, hx₁⟩) hxp
  have hterm (j : Fin N) : jacobiWave a b (jacobiEndpointSqNorm a b) j.val x ^ 2 ≤
      (W * B ^ 2 * x ^ a) * (jacobiEndpointSqNorm a b j.val)⁻¹ := by
    have hj : (j.val : ℝ) ≤ N := by exact_mod_cast j.isLt.le
    have hjscale : (j.val : ℝ) ^ 2 * x ≤ R :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2) hx.le).trans hNx
    have hp := hP j.val x hx.le hjscale
    have hpsq : (jacobiEndpointPolynomial a b j.val).eval x ^ 2 ≤ B ^ 2 :=
      by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr hp
    rw [jacobiWave_sq_eq a b ha hb j.val hxmem, div_eq_mul_inv]
    have hi : 0 ≤ (jacobiEndpointSqNorm a b j.val)⁻¹ :=
      inv_nonneg.mpr (jacobiEndpointSqNorm_pos j.val ha hb).le
    calc
      _ ≤ (x ^ a * W * B ^ 2) * (jacobiEndpointSqNorm a b j.val)⁻¹ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hweight hpsq (sq_nonneg _) (mul_nonneg hxp hW)) hi
      _ = _ := by ring
  unfold jacobiProjectionKernel
  simp_rw [← sq]
  calc
    _ ≤ ∑ j : Fin N, (W * B ^ 2 * x ^ a) * (jacobiEndpointSqNorm a b j.val)⁻¹ :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by rw [Finset.mul_sum]

/-- Reciprocal norm sums reduce to a power sum with exponent `2a+1>-1`.
The separate `1` includes the genuine degree-zero norm, including `a+b=-1`. -/
theorem exists_sum_inv_jacobiEndpointSqNorm_bound (a b : ℝ)
    (ha : -1 < a) (hb : -1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∑ j : Fin N, (jacobiEndpointSqNorm a b j.val)⁻¹) ≤
        C * (1 + ∑ j ∈ (range N).erase 0, (j : ℝ) ^ (2 * a + 1)) := by
  obtain ⟨D, hD, hnorm⟩ := exists_inv_jacobiEndpointSqNorm_bound a b ha hb
  let C : ℝ := max (jacobiEndpointSqNorm a b 0)⁻¹ D
  have hC : 0 ≤ C := hD.trans (le_max_right _ _)
  refine ⟨C, hC, fun N => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => (jacobiEndpointSqNorm a b j)⁻¹)]
  by_cases hN : 0 < N
  · have h₀ : 0 ∈ range N := mem_range.mpr hN
    rw [← sum_erase_add _ _ h₀]
    have hsum : (∑ j ∈ (range N).erase 0, (jacobiEndpointSqNorm a b j)⁻¹) ≤
        C * ∑ j ∈ (range N).erase 0, (j : ℝ) ^ (2 * a + 1) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro j hj
      have hj₀ : 0 < j := Nat.pos_of_ne_zero (mem_erase.mp hj).1
      exact (hnorm j hj₀).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    calc
      _ ≤ C * (∑ j ∈ (range N).erase 0, (j : ℝ) ^ (2 * a + 1)) + C :=
        add_le_add hsum (le_max_left _ _)
      _ = _ := by ring
  · have hzero : N = 0 := Nat.eq_zero_of_not_pos hN
    simp [hzero, hC]

/-- Sum of reciprocal Jacobi norms with the sharp rank power, for every `a,b>-1`. -/
theorem exists_sum_inv_jacobiEndpointSqNorm_rank_bound (a b : ℝ)
    (ha : -1 < a) (hb : -1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      (∑ j : Fin N, (jacobiEndpointSqNorm a b j.val)⁻¹) ≤
        C * (N : ℝ) ^ (2 * a + 2) := by
  obtain ⟨C, hC, hnorm⟩ := exists_sum_inv_jacobiEndpointSqNorm_bound a b ha hb
  obtain ⟨A, hA, hpow⟩ := sum_pos_nat_rpow_le (2 * a + 1) (by linarith)
  refine ⟨C * (1 + A), by positivity, fun N hN => ?_⟩
  have hone : 1 ≤ (N : ℝ) ^ (2 * a + 2) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  have hsum : (∑ j ∈ (range N).erase 0, (j : ℝ) ^ (2 * a + 1)) ≤
      A * (N : ℝ) ^ (2 * a + 2) := by simpa only [add_assoc, one_add_one_eq_two] using hpow N hN
  calc
    _ ≤ C * (1 + ∑ j ∈ (range N).erase 0, (j : ℝ) ^ (2 * a + 1)) := hnorm N
    _ ≤ C * ((N : ℝ) ^ (2 * a + 2) + A * (N : ℝ) ^ (2 * a + 2)) := by gcongr
    _ = _ := by ring

/-- The complete small-argument Jacobi diagonal estimate, in the full shape range. -/
theorem exists_jacobiKernel_diag_small_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 0 < N → ∀ x ∈ Ioc (0 : ℝ) ((1 / 4) / (N : ℝ) ^ 2),
      jacobiKernel N a b x x ≤ C * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * x) ^ a := by
  obtain ⟨D, hD, hendpoint⟩ := exists_jacobiProjectionKernel_diag_endpoint_normSum_bound
    a b (1 / 4) ha hb (by norm_num)
  obtain ⟨B, hB, hnorm⟩ := exists_sum_inv_jacobiEndpointSqNorm_rank_bound a b ha hb
  refine ⟨max (D * B) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun N hN x hx => ?_⟩
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN₀
  have hxscale : (N : ℝ) ^ 2 * x ≤ 1 / 4 := by
    have h := (le_div_iff₀ hNsq).mp hx.2
    nlinarith
  have hx₁ : x ≤ 1 / 4 := by
    have hNsq₁ : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN₁
    nlinarith [hx.1]
  have hpow : x ^ a * (N : ℝ) ^ (2 * a + 2) =
      (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * x) ^ a := by
    rw [Real.mul_rpow (sq_nonneg _) hx.1.le, ← Real.rpow_natCast_mul hN₀.le 2 a,
      Real.rpow_add hN₀ (2 * a) 2, Real.rpow_two]
    ring
  calc
    _ ≤ D * x ^ a * ∑ j : Fin N, (jacobiEndpointSqNorm a b j.val)⁻¹ :=
      hendpoint N x hx.1 hx₁ hxscale
    _ ≤ D * x ^ a * (B * (N : ℝ) ^ (2 * a + 2)) :=
      mul_le_mul_of_nonneg_left (hnorm N hN) (mul_nonneg hD (Real.rpow_nonneg hx.1.le _))
    _ = (D * B) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * x) ^ a) := by rw [← hpow]; ring
    _ ≤ _ := by
      have hnonneg : 0 ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * x) ^ a :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hx.1.le) _)
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (le_max_left (D * B) 1) hnonneg

/-- The multiplier removing the first derivative after passage to angle coordinates. -/
def jacobiLiouvilleMultiplier (a b x : ℝ) : ℝ :=
  x ^ (a / 2 + 1 / 4) * (1 - x) ^ (b / 2 + 1 / 4)

def jacobiLiouvilleFirstJet (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  jacobiLiouvilleMultiplier a b x * ((jacobiEndpointPolynomial a b n).derivative.eval x +
    jacobiLiouvilleLogDeriv a b x * (jacobiEndpointPolynomial a b n).eval x)

def jacobiLiouvilleSecondJet (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  jacobiLiouvilleMultiplier a b x *
    ((jacobiEndpointPolynomial a b n).derivative.derivative.eval x +
      2 * jacobiLiouvilleLogDeriv a b x * (jacobiEndpointPolynomial a b n).derivative.eval x +
      (-(a / 2 + 1 / 4) / x ^ 2 - (b / 2 + 1 / 4) / (1 - x) ^ 2 +
        jacobiLiouvilleLogDeriv a b x ^ 2) * (jacobiEndpointPolynomial a b n).eval x)

theorem hasDerivAt_jacobiLiouvilleMultiplier (a b : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jacobiLiouvilleMultiplier a b)
      (jacobiLiouvilleMultiplier a b x * jacobiLiouvilleLogDeriv a b x) x := by
  have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
  convert ((hasDerivAt_id x).rpow_const (Or.inl hx.1.ne')).mul
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const
      (Or.inl hx₁.ne')) using 1
  · rfl
  · simp only [id_eq, Pi.sub_apply, one_mul, zero_sub, jacobiLiouvilleMultiplier, jacobiLiouvilleLogDeriv,
      Real.rpow_sub_one hx.1.ne', Real.rpow_sub_one hx₁.ne']
    ring

private theorem hasDerivAt_jacobiLiouvilleLogDeriv (a b : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jacobiLiouvilleLogDeriv a b)
      (-(a / 2 + 1 / 4) / x ^ 2 - (b / 2 + 1 / 4) / (1 - x) ^ 2) x := by
  convert ((hasDerivAt_const x (a / 2 + 1 / 4)).div (hasDerivAt_id x) hx.1.ne').sub
    ((hasDerivAt_const x (b / 2 + 1 / 4)).div
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) (sub_pos.mpr hx.2).ne') using 1
  · rfl
  · simp only [id_eq, Pi.sub_apply, zero_mul, one_mul, zero_sub, mul_neg, mul_one, sub_zero, neg_neg]

private theorem hasDerivAt_jacobiLiouvilleFirstJet (a b : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jacobiLiouvilleFirstJet a b n) (jacobiLiouvilleSecondJet a b n x) x := by
  convert (hasDerivAt_jacobiLiouvilleMultiplier a b hx).mul
    (((jacobiEndpointPolynomial a b n).derivative.hasDerivAt x).add
      ((hasDerivAt_jacobiLiouvilleLogDeriv a b hx).mul
        ((jacobiEndpointPolynomial a b n).hasDerivAt x))) using 1
  · rfl
  · dsimp [jacobiLiouvilleFirstJet, jacobiLiouvilleSecondJet]
    ring

/-- The unscaled Jacobi angle coordinate. -/
def jacobiAngleCoordinate (θ : ℝ) : ℝ := (1 - Real.cos θ) / 2

/-- The actual Liouville-transformed Jacobi wave before norm normalization. -/
def jacobiLiouvilleWave (a b : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  let x := jacobiAngleCoordinate θ
  jacobiLiouvilleMultiplier a b x * (jacobiEndpointPolynomial a b n).eval x

/-- Its first derivative, recorded explicitly so the energy estimate can be applied. -/
def jacobiLiouvilleVelocity (a b : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin θ / 2 * jacobiLiouvilleFirstJet a b n (jacobiAngleCoordinate θ)

private theorem hasDerivAt_jacobiAngleCoordinate (θ : ℝ) :
    HasDerivAt jacobiAngleCoordinate (Real.sin θ / 2) θ := by
  change HasDerivAt (fun θ => (1 - Real.cos θ) / 2) _ θ
  convert ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).div_const 2 using 1 <;> simp

private theorem jacobiAngleCoordinate_velocity_sq (θ : ℝ) :
    (Real.sin θ / 2) ^ 2 = jacobiAngleCoordinate θ * (1 - jacobiAngleCoordinate θ) := by
  dsimp [jacobiAngleCoordinate]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem hasDerivAt_jacobiLiouvilleWave (a b : ℝ) (n : ℕ) {θ : ℝ}
    (hθ : jacobiAngleCoordinate θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jacobiLiouvilleWave a b n) (jacobiLiouvilleVelocity a b n θ) θ := by
  have h := ((hasDerivAt_jacobiLiouvilleMultiplier a b hθ).mul
    ((jacobiEndpointPolynomial a b n).hasDerivAt (jacobiAngleCoordinate θ))).comp θ
      (hasDerivAt_jacobiAngleCoordinate θ)
  convert h using 1
  · rfl
  · dsimp [jacobiLiouvilleVelocity, jacobiLiouvilleFirstJet]
    ring

/-- The actual Liouville equation for the Jacobi polynomial, with all derivatives checked. -/
theorem hasDerivAt_jacobiLiouvilleVelocity (a b : ℝ) (ha : -1 < a) (n : ℕ) {θ : ℝ}
    (hθ : jacobiAngleCoordinate θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jacobiLiouvilleVelocity a b n)
      (-(jacobiLiouvilleFrequency a b n ^ 2 +
        jacobiLiouvillePotential a b (jacobiAngleCoordinate θ)) * jacobiLiouvilleWave a b n θ) θ := by
  have h := ((Real.hasDerivAt_sin θ).div_const 2).mul
    ((hasDerivAt_jacobiLiouvilleFirstJet a b n hθ).comp θ
      (hasDerivAt_jacobiAngleCoordinate θ))
  convert h using 1
  · rfl
  · have hj := jacobiLiouville_ode_of_jets a b (jacobiAngleCoordinate θ)
      ((jacobiEndpointPolynomial a b n).eval (jacobiAngleCoordinate θ))
      ((jacobiEndpointPolynomial a b n).derivative.eval (jacobiAngleCoordinate θ))
      ((jacobiEndpointPolynomial a b n).derivative.derivative.eval (jacobiAngleCoordinate θ))
      (jacobiLiouvilleMultiplier a b (jacobiAngleCoordinate θ)) (Real.sin θ / 2) n
      hθ.1.ne' (sub_pos.mpr hθ.2).ne' (jacobiAngleCoordinate_velocity_sq θ)
      (jacobiEndpointPolynomial_ode_eval a b ha n (jacobiAngleCoordinate θ))
    have hc : Real.cos θ / 2 = 1 / 2 - jacobiAngleCoordinate θ := by
      dsimp [jacobiAngleCoordinate]
      ring
    dsimp [jacobiLiouvilleWave, jacobiLiouvilleFirstJet, jacobiLiouvilleSecondJet]
    rw [hc]
    linear_combination -hj

/-- Uniform derivative control on the `n⁻²` endpoint scale. -/
theorem exists_jacobiEndpointPolynomial_derivative_bound (a b R : ℝ) (ha : -1 < a)
    (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (x : ℝ), 0 ≤ x → (n : ℝ) ^ 2 * x ≤ R →
      |(jacobiEndpointPolynomial a b n).derivative.eval x| ≤ B * (n : ℝ) ^ 2 := by
  obtain ⟨D, hD, hP⟩ := exists_jacobiEndpointPolynomial_bound (a + 1) (b + 1) R (by linarith) hR
  refine ⟨(1 + |a + b + 1|) * D, by positivity, fun n x hx hn => ?_⟩
  rcases n with _ | n
  · simp [jacobiEndpointPolynomial, jacobiEndpointCoefficient]
  · have hn₁ : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hns : (n : ℝ) ^ 2 * x ≤ R :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) 2) hx).trans hn
    have hp := hP n x hx hns
    have hcoeff : |((n + 1 : ℕ) : ℝ) + a + b + 1| ≤
        ((n + 1 : ℕ) : ℝ) * (1 + |a + b + 1|) := by
      calc
        _ = |((n + 1 : ℕ) : ℝ) + (a + b + 1)| := by congr 1 <;> ring
        _ ≤ |((n + 1 : ℕ) : ℝ)| + |a + b + 1| := abs_add_le _ _
        _ ≤ _ := by rw [abs_of_nonneg (by positivity)]; nlinarith [abs_nonneg (a + b + 1)]
    rw [derivative_jacobiEndpointPolynomial_succ, Polynomial.eval_mul, Polynomial.eval_C,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
    push_cast at hcoeff ⊢
    calc
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * (1 + |a + b + 1|)) * D := by gcongr
      _ = _ := by ring

/-- The Jacobi potential has precisely the constant-plus-inverse-square form
needed by the degree-uniform energy argument. -/
theorem abs_jacobiLiouvillePotential_le (a b c θ x : ℝ)
    (hc : 0 < c) (hθ : 0 < θ) (hx : x ∈ Ioc (0 : ℝ) (1 / 4))
    (hscale : c * θ ^ 2 ≤ x) :
    |jacobiLiouvillePotential a b x| ≤ |1 / 4 - b ^ 2| / 3 +
      (|1 / 4 - a ^ 2| / (4 * c)) / θ ^ 2 := by
  have hx₁ : 0 < 1 - x := by linarith [hx.2]
  calc
    _ ≤ |(1 / 4 - a ^ 2) / (4 * x)| + |(1 / 4 - b ^ 2) / (4 * (1 - x))| := abs_add_le _ _
    _ = |1 / 4 - a ^ 2| / (4 * x) + |1 / 4 - b ^ 2| / (4 * (1 - x)) := by
      rw [abs_div, abs_div, abs_of_pos (mul_pos (by norm_num) hx.1), abs_of_pos (by positivity : 0 < 4 * (1 - x))]
    _ ≤ |1 / 4 - a ^ 2| / (4 * (c * θ ^ 2)) + |1 / 4 - b ^ 2| / 3 := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
      · exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith [hx.2])
    _ = _ := by ring

/-- Propagation for the actual Jacobi Liouville wave, with its explicit potential.
This is the analytic part of the intermediate-argument polynomial estimate. -/
theorem jacobiLiouvilleEnergy_le_exp_inverseSquare (a b : ℝ) (ha : -1 < a)
    (n : ℕ) {s t A B : ℝ} (hk : 0 < jacobiLiouvilleFrequency a b n)
    (hs : 0 < s) (hst : s ≤ t)
    (hcoord : ∀ θ ∈ Icc s t, jacobiAngleCoordinate θ ∈ Ioo (0 : ℝ) 1)
    (hV : ∀ θ ∈ Icc s t, |jacobiLiouvillePotential a b (jacobiAngleCoordinate θ)| ≤
      A + B / θ ^ 2) :
    oscillatorEnergy (jacobiLiouvilleFrequency a b n)
        (jacobiLiouvilleWave a b n t) (jacobiLiouvilleVelocity a b n t) ≤
      oscillatorEnergy (jacobiLiouvilleFrequency a b n)
        (jacobiLiouvilleWave a b n s) (jacobiLiouvilleVelocity a b n s) *
          Real.exp (((A * t - B / t) - (A * s - B / s)) / jacobiLiouvilleFrequency a b n) := by
  exact oscillatorEnergy_le_exp_inverseSquare hk hs hst
    (fun θ hθ => hasDerivAt_jacobiLiouvilleWave a b n (hcoord θ hθ))
    (fun θ hθ => hasDerivAt_jacobiLiouvilleVelocity a b ha n (hcoord θ hθ)) hV

/-- Squared Liouville multiplier, with the half-powers made explicit. -/
theorem jacobiLiouvilleMultiplier_sq (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    jacobiLiouvilleMultiplier a b x ^ 2 =
      x ^ (a + 1 / 2) * (1 - x) ^ (b + 1 / 2) := by
  rw [jacobiLiouvilleMultiplier, mul_pow,
    ← Real.rpow_mul_natCast hx.1.le (a / 2 + 1 / 4) 2,
    ← Real.rpow_mul_natCast (sub_pos.mpr hx.2).le (b / 2 + 1 / 4) 2]
  congr 2 <;> ring

/-- The Liouville amplitude and normalized Jacobi wave differ only by the
square root of the angle-coordinate Jacobian and the polynomial norm. -/
theorem jacobiLiouvilleWave_sq_eq (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (n : ℕ) {θ : ℝ} (hx : jacobiAngleCoordinate θ ∈ Ioo (0 : ℝ) 1) :
    jacobiLiouvilleWave a b n θ ^ 2 =
      Real.sqrt (jacobiAngleCoordinate θ * (1 - jacobiAngleCoordinate θ)) *
        jacobiEndpointSqNorm a b n *
        jacobiWave a b (jacobiEndpointSqNorm a b) n (jacobiAngleCoordinate θ) ^ 2 := by
  rw [jacobiWave_sq_eq a b ha hb n hx]
  have hn := (jacobiEndpointSqNorm_pos n ha hb).ne'
  rw [jacobiLiouvilleWave, mul_pow, jacobiLiouvilleMultiplier_sq a b hx,
    Real.rpow_add hx.1 a (1 / 2), Real.rpow_add (sub_pos.mpr hx.2) b (1 / 2),
    Real.sqrt_mul hx.1.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  unfold jacobiWeight
  simp only [Real.rpow_eq_pow]
  field_simp
  <;> ring

/-- Checked passage from normalized Liouville energy to the intermediate wave bound. -/
theorem jacobiWave_sq_le_of_liouvilleEnergy (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (n : ℕ) {θ C : ℝ} (hx : jacobiAngleCoordinate θ ∈ Ioc (0 : ℝ) (1 / 4))
    (hC : 0 ≤ C)
    (henergy : oscillatorEnergy (jacobiLiouvilleFrequency a b n)
      (jacobiLiouvilleWave a b n θ) (jacobiLiouvilleVelocity a b n θ) ≤
        C * jacobiEndpointSqNorm a b n) :
    jacobiWave a b (jacobiEndpointSqNorm a b) n (jacobiAngleCoordinate θ) ^ 2 ≤
      2 * C / Real.sqrt (jacobiAngleCoordinate θ) := by
  have hx₁ : jacobiAngleCoordinate θ < 1 := by linarith [hx.2]
  have hn : 0 < jacobiEndpointSqNorm a b n := jacobiEndpointSqNorm_pos n ha hb
  have hu : jacobiLiouvilleWave a b n θ ^ 2 ≤ C * jacobiEndpointSqNorm a b n :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans henergy
  rw [jacobiLiouvilleWave_sq_eq a b ha hb n ⟨hx.1, hx₁⟩] at hu
  have hr : 1 / 2 ≤ Real.sqrt (1 - jacobiAngleCoordinate θ) := by
    apply Real.le_sqrt_of_sq_le
    linarith [hx.2]
  have hs : 0 < Real.sqrt (jacobiAngleCoordinate θ) := Real.sqrt_pos.mpr hx.1
  have hw : 0 ≤ jacobiWave a b (jacobiEndpointSqNorm a b) n (jacobiAngleCoordinate θ) ^ 2 := sq_nonneg _
  rw [Real.sqrt_mul hx.1.le] at hu
  have hbound : (Real.sqrt (jacobiAngleCoordinate θ) / 2) *
      jacobiWave a b (jacobiEndpointSqNorm a b) n (jacobiAngleCoordinate θ) ^ 2 ≤ C := by
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hn.le (mul_nonneg hs.le hw))]
  exact (le_div_iff₀ hs).mpr (by nlinarith)

theorem jacobiAngleCoordinate_eq_sin_sq (θ : ℝ) :
    jacobiAngleCoordinate θ = Real.sin (θ / 2) ^ 2 := by
  rw [Real.sin_sq_eq_half_sub, show (2 : ℝ) * (θ / 2) = θ by ring]
  dsimp [jacobiAngleCoordinate]
  ring

theorem jacobiAngleCoordinate_le_sq (θ : ℝ) : jacobiAngleCoordinate θ ≤ θ ^ 2 / 4 := by
  rw [jacobiAngleCoordinate_eq_sin_sq]
  nlinarith [Real.sin_sq_le_sq (x := θ / 2)]

/-- Uniform elementary bounds in the angular region corresponding to `0<x≤1/4`. -/
theorem jacobiAngleCoordinate_bounds {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (Real.pi / 3)) :
    θ ^ 2 / Real.pi ^ 2 ≤ jacobiAngleCoordinate θ ∧
      jacobiAngleCoordinate θ ∈ Ioc (0 : ℝ) (1 / 4) := by
  have hsin := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith [hθ.1])
    (show θ / 2 ≤ Real.pi / 2 by linarith [hθ.2, Real.pi_pos])
  have hsin' : θ / Real.pi ≤ Real.sin (θ / 2) := by convert hsin using 1 <;> ring
  have hsq := pow_le_pow_left₀ (div_nonneg hθ.1.le Real.pi_pos.le) hsin' 2
  rw [div_pow, ← jacobiAngleCoordinate_eq_sin_sq] at hsq
  have hpos : 0 < jacobiAngleCoordinate θ :=
    (div_pos (sq_pos_of_pos hθ.1) (sq_pos_of_pos Real.pi_pos)).trans_le hsq
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1.le
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hθ.2
  rw [Real.cos_pi_div_three] at hcos
  exact ⟨hsq, hpos, by dsimp [jacobiAngleCoordinate]; linarith⟩

/-- Every `x` in the intermediate interval has an angle in `(0,π/3]`. -/
theorem exists_jacobiAngleCoordinate {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 4)) :
    ∃ θ ∈ Ioc (0 : ℝ) (Real.pi / 3), jacobiAngleCoordinate θ = x := by
  have hc : Continuous jacobiAngleCoordinate := by unfold jacobiAngleCoordinate; fun_prop
  have he0 : jacobiAngleCoordinate 0 = 0 := by simp [jacobiAngleCoordinate]
  have he1 : jacobiAngleCoordinate (Real.pi / 3) = 1 / 4 := by norm_num [jacobiAngleCoordinate, Real.cos_pi_div_three]
  have he : x ∈ Icc (jacobiAngleCoordinate 0) (jacobiAngleCoordinate (Real.pi / 3)) := by
    rw [he0, he1]
    exact ⟨hx.1.le, hx.2⟩
  obtain ⟨θ, hθ, hθx⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 3) hc.continuousOn he
  refine ⟨θ, ⟨?_, hθ.2⟩, hθx⟩
  by_contra hnonpos
  have : θ = 0 := le_antisymm (le_of_not_gt hnonpos) hθ.1
  subst θ
  have hxzero : x = 0 := by simpa [jacobiAngleCoordinate] using hθx.symm
  exact hx.1.ne' hxzero

/-- Frequency remains comparable to the positive polynomial degree in the full shape range. -/
theorem jacobiLiouvilleFrequency_lower (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (n : ℕ) (hn : 0 < n) : (n : ℝ) / 2 ≤ jacobiLiouvilleFrequency a b n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [jacobiLiouvilleFrequency]
  linarith

private theorem rpow_le_max_of_mem_Icc {x c R p : ℝ} (hc : 0 < c)
    (hx : x ∈ Icc c R) : x ^ p ≤ max (c ^ p) (R ^ p) := by
  by_cases hp : 0 ≤ p
  · exact (Real.rpow_le_rpow (hc.le.trans hx.1) hx.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hc hx.1 (le_of_lt (lt_of_not_ge hp))).trans (le_max_left _ _)

/-- The normalized Liouville multiplier is bounded on any fixed positive endpoint annulus. -/
theorem exists_jacobiLiouvilleMultiplier_norm_bound (a b c : ℝ)
    (ha : -1 < a) (hb : -1 < b) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < n → ∀ x ∈ Ioc (0 : ℝ) (1 / 4),
      (n : ℝ) ^ 2 * x ∈ Icc c (1 / 4) →
      jacobiLiouvilleMultiplier a b x ^ 2 ≤ K * jacobiEndpointSqNorm a b n := by
  obtain ⟨D, hD, hnorm⟩ := exists_inv_jacobiEndpointSqNorm_bound a b ha hb
  let Z : ℝ := max (c ^ (a + 1 / 2)) ((1 / 4 : ℝ) ^ (a + 1 / 2))
  let W : ℝ := max 1 ((3 / 4 : ℝ) ^ (b + 1 / 2))
  have hZ : 0 ≤ Z := (Real.rpow_nonneg hc.le _).trans (le_max_left _ _)
  have hW : 0 ≤ W := zero_le_one.trans (le_max_left _ _)
  refine ⟨D * Z * W, by positivity, fun n hn x hx hz => ?_⟩
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hx₁ : x < 1 := by linarith [hx.2]
  have hp : 0 ≤ jacobiLiouvilleMultiplier a b x ^ 2 := sq_nonneg _
  have hnormpos : 0 < jacobiEndpointSqNorm a b n := jacobiEndpointSqNorm_pos n ha hb
  apply (div_le_iff₀ hnormpos).mp
  rw [div_eq_mul_inv]
  calc
    _ ≤ jacobiLiouvilleMultiplier a b x ^ 2 * (D * (n : ℝ) ^ (2 * a + 1)) :=
      mul_le_mul_of_nonneg_left (hnorm n hn) hp
    _ = D * (((n : ℝ) ^ 2 * x) ^ (a + 1 / 2) * (1 - x) ^ (b + 1 / 2)) := by
      rw [jacobiLiouvilleMultiplier_sq a b ⟨hx.1, hx₁⟩,
        Real.mul_rpow (sq_nonneg _) hx.1.le,
        ← Real.rpow_natCast_mul hn₀.le 2 (a + 1 / 2)]
      norm_num only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * (a + 1 / 2) = 2 * a + 1 by ring]
      ring
    _ ≤ D * (Z * W) := by
      apply mul_le_mul_of_nonneg_left _ hD
      exact mul_le_mul (rpow_le_max_of_mem_Icc hc hz)
        (jacobi_right_weight_bound (b + 1 / 2) x ⟨hx.1.le, hx.2⟩)
        (Real.rpow_nonneg (by linarith : 0 ≤ 1 - x) _) hZ
    _ = _ := by ring

private theorem scaled_velocity_bound {n x v k : ℝ} (hn : 1 ≤ n)
    (hk : n / 2 ≤ k) (hv : v ^ 2 ≤ x) (hscale : n ^ 2 * x ≤ 1 / 4) :
    |v / k| ≤ 1 / n ^ 2 := by
  have hn₀ : 0 < n := by linarith
  have hk₀ : 0 < k := by linarith
  have hvn : |v| * n ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hv (sq_nonneg n)
    have habs := sq_abs v
    nlinarith [abs_nonneg v]
  have hmul := mul_le_mul_of_nonneg_right hvn hn₀.le
  rw [abs_div, abs_of_pos hk₀]
  apply (div_le_div_iff₀ hk₀ (sq_pos_of_pos hn₀)).mpr
  nlinarith

private theorem scaled_velocity_logDeriv_bound (a b : ℝ) {n x v k c : ℝ}
    (hn : 1 ≤ n) (hc : 0 < c) (hx : x ∈ Ioc (0 : ℝ) (1 / 4))
    (hscale : n ^ 2 * x ∈ Icc c (1 / 4)) (hk : n / 2 ≤ k) (hv : v ^ 2 ≤ x) :
    |v / k| * |jacobiLiouvilleLogDeriv a b x| ≤
      |a / 2 + 1 / 4| / c + 2 * |b / 2 + 1 / 4| := by
  have hn₀ : 0 < n := by linarith
  have hx₁ : 0 < 1 - x := by linarith [hx.2]
  have hvk := scaled_velocity_bound hn hk hv hscale.2
  have hlog : |jacobiLiouvilleLogDeriv a b x| ≤
      |a / 2 + 1 / 4| / x + |b / 2 + 1 / 4| / (1 - x) := by
    unfold jacobiLiouvilleLogDeriv
    calc
      _ ≤ |(a / 2 + 1 / 4) / x| + |(b / 2 + 1 / 4) / (1 - x)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le ((a / 2 + 1 / 4) / x) 0 ((b / 2 + 1 / 4) / (1 - x))
      _ = _ := by rw [abs_div, abs_div, abs_of_pos hx.1, abs_of_pos hx₁]
  have hden : 1 / 2 ≤ n ^ 2 * (1 - x) := by
    have hn₂ : 1 ≤ n ^ 2 := one_le_pow₀ hn
    calc
      (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
      _ ≤ n ^ 2 * (1 - x) := mul_le_mul hn₂ (by linarith [hx.2]) (by norm_num) (sq_nonneg _)
  calc
    _ ≤ (1 / n ^ 2) * (|a / 2 + 1 / 4| / x + |b / 2 + 1 / 4| / (1 - x)) :=
      mul_le_mul hvk hlog (abs_nonneg _) (by positivity)
    _ = |a / 2 + 1 / 4| / (n ^ 2 * x) + |b / 2 + 1 / 4| / (n ^ 2 * (1 - x)) := by
      field_simp [hn₀.ne', hx.1.ne', hx₁.ne']
      <;> ring
    _ ≤ |a / 2 + 1 / 4| / c + |b / 2 + 1 / 4| / (1 / 2) :=
      add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hc hscale.1)
        (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden)
    _ = _ := by ring

/-- Normalized Liouville energy is uniformly bounded on a fixed positive endpoint annulus.
Both the polynomial and its derivative are controlled by their regular endpoint expansions. -/
theorem exists_jacobiLiouvilleEnergy_annulus_bound (a b c : ℝ)
    (ha : -1 < a) (hb : -1 < b) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ θ : ℝ,
      jacobiAngleCoordinate θ ∈ Ioc (0 : ℝ) (1 / 4) →
      (n : ℝ) ^ 2 * jacobiAngleCoordinate θ ∈ Icc c (1 / 4) →
      oscillatorEnergy (jacobiLiouvilleFrequency a b n)
        (jacobiLiouvilleWave a b n θ) (jacobiLiouvilleVelocity a b n θ) ≤
          C * jacobiEndpointSqNorm a b n := by
  obtain ⟨P, hP, hpoly⟩ := exists_jacobiEndpointPolynomial_bound a b (1 / 4) ha (by norm_num)
  obtain ⟨D, hD, hderiv⟩ := exists_jacobiEndpointPolynomial_derivative_bound a b (1 / 4) ha (by norm_num)
  obtain ⟨K, hK, hmult⟩ := exists_jacobiLiouvilleMultiplier_norm_bound a b c ha hb hc
  let L : ℝ := |a / 2 + 1 / 4| / c + 2 * |b / 2 + 1 / 4|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨K * (P ^ 2 + (D + L * P) ^ 2), by positivity, fun n hn θ hx hz => ?_⟩
  let x := jacobiAngleCoordinate θ
  let v := Real.sin θ / 2
  let k := jacobiLiouvilleFrequency a b n
  let p := (jacobiEndpointPolynomial a b n).eval x
  let q := (jacobiEndpointPolynomial a b n).derivative.eval x
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (n : ℝ) / 2 ≤ k := jacobiLiouvilleFrequency_lower a b ha hb n hn
  have hv : v ^ 2 ≤ x := by
    have he := jacobiAngleCoordinate_velocity_sq θ
    change v ^ 2 = x * (1 - x) at he
    nlinarith [sq_nonneg x]
  have hvk := scaled_velocity_bound hn₁ hk hv hz.2
  have hvL := scaled_velocity_logDeriv_bound a b hn₁ hc hx hz hk hv
  have hp := hpoly n x hx.1.le hz.2
  have hq := hderiv n x hx.1.le hz.2
  have hfirst : |v / k| * |q| ≤ D := by
    calc
      _ ≤ (1 / (n : ℝ) ^ 2) * (D * (n : ℝ) ^ 2) := mul_le_mul hvk hq (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hsecond : |v / k| * |jacobiLiouvilleLogDeriv a b x| * |p| ≤ L * P :=
    mul_le_mul hvL hp (abs_nonneg _) hL
  have htotal : |v / k * (q + jacobiLiouvilleLogDeriv a b x * p)| ≤ D + L * P := by
    calc
      _ ≤ |v / k| * (|q| + |jacobiLiouvilleLogDeriv a b x| * |p|) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_mul])) (abs_nonneg _)
      _ = |v / k| * |q| + |v / k| * |jacobiLiouvilleLogDeriv a b x| * |p| := by ring
      _ ≤ _ := add_le_add hfirst hsecond
  have hpsq : p ^ 2 ≤ P ^ 2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p) hP).mpr hp
  have hvsq : (v / k * (q + jacobiLiouvilleLogDeriv a b x * p)) ^ 2 ≤ (D + L * P) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ D + L * P)).mpr htotal
  calc
    _ = jacobiLiouvilleMultiplier a b x ^ 2 *
        (p ^ 2 + (v / k * (q + jacobiLiouvilleLogDeriv a b x * p)) ^ 2) := by
      dsimp [oscillatorEnergy, jacobiLiouvilleWave, jacobiLiouvilleVelocity,
        jacobiLiouvilleFirstJet, x, v, k, p, q]
      ring
    _ ≤ jacobiLiouvilleMultiplier a b x ^ 2 * (P ^ 2 + (D + L * P) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hpsq hvsq) (sq_nonneg _)
    _ ≤ (K * jacobiEndpointSqNorm a b n) * (P ^ 2 + (D + L * P) ^ 2) :=
      mul_le_mul_of_nonneg_right (hmult n hn x hx hz) (by positivity)
    _ = _ := by ring

private theorem jacobiLiouville_initial_point (n : ℕ) (hn : 0 < n) :
    (1 / (2 * (n : ℝ))) ∈ Ioc (0 : ℝ) (Real.pi / 3) ∧
      (n : ℝ) ^ 2 * jacobiAngleCoordinate (1 / (2 * (n : ℝ))) ∈
        Set.Icc (1 / (4 * Real.pi ^ 2)) (1 / 4) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let s : ℝ := 1 / (2 * (n : ℝ))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 / 2 := by
    dsimp [s]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hsmem : s ∈ Ioc (0 : ℝ) (Real.pi / 3) := ⟨hs, by linarith [Real.two_le_pi]⟩
  have hl := mul_le_mul_of_nonneg_left (jacobiAngleCoordinate_bounds hsmem).1 (sq_nonneg (n : ℝ))
  have hu := mul_le_mul_of_nonneg_left (jacobiAngleCoordinate_le_sq s) (sq_nonneg (n : ℝ))
  have hel : (n : ℝ) ^ 2 * (s ^ 2 / Real.pi ^ 2) = 1 / (4 * Real.pi ^ 2) := by
    dsimp [s]
    field_simp [hn₀.ne', Real.pi_ne_zero]
    <;> ring
  have heu : (n : ℝ) ^ 2 * (s ^ 2 / 4) = 1 / 16 := by
    dsimp [s]
    field_simp [hn₀.ne']
    <;> ring
  rw [hel] at hl
  rw [heu] at hu
  exact ⟨hsmem, hl, hu.trans (by norm_num)⟩

/-- The uniformly normalized initial energy at a point proportional to the inverse degree. -/
theorem exists_jacobiLiouville_initialEnergy_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      oscillatorEnergy (jacobiLiouvilleFrequency a b n)
        (jacobiLiouvilleWave a b n (1 / (2 * (n : ℝ))))
        (jacobiLiouvilleVelocity a b n (1 / (2 * (n : ℝ)))) ≤
          C * jacobiEndpointSqNorm a b n := by
  obtain ⟨C, hC, henergy⟩ := exists_jacobiLiouvilleEnergy_annulus_bound a b
    (1 / (4 * Real.pi ^ 2)) ha hb (by positivity)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hpoint := jacobiLiouville_initial_point n hn
  exact henergy n hn _ (jacobiAngleCoordinate_bounds hpoint.1).2 hpoint.2

/-- The oscillatory Jacobi region has a degree-uniform normalized energy bound. -/
theorem exists_jacobiLiouvilleEnergy_large_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 3),
      1 / (2 * (n : ℝ)) ≤ θ →
      oscillatorEnergy (jacobiLiouvilleFrequency a b n)
        (jacobiLiouvilleWave a b n θ) (jacobiLiouvilleVelocity a b n θ) ≤
          C * jacobiEndpointSqNorm a b n := by
  obtain ⟨C, hC, hinitial⟩ := exists_jacobiLiouville_initialEnergy_bound a b ha hb
  let A : ℝ := |1 / 4 - b ^ 2| / 3
  let B : ℝ := |1 / 4 - a ^ 2| / (4 * (1 / Real.pi ^ 2))
  let H : ℝ := 2 * A * (Real.pi / 3) + 4 * B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨C * Real.exp H, by positivity, fun n hn θ hθ hsθ => ?_⟩
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let s : ℝ := 1 / (2 * (n : ℝ))
  let k : ℝ := jacobiLiouvilleFrequency a b n
  have hs : 0 < s := by dsimp [s]; positivity
  have hk : (n : ℝ) / 2 ≤ k := jacobiLiouvilleFrequency_lower a b ha hb n hn
  have hk₀ : 0 < k := by linarith
  have hcoord (t : ℝ) (ht : t ∈ Icc s θ) : jacobiAngleCoordinate t ∈ Ioo (0 : ℝ) 1 := by
    have hbnd := (jacobiAngleCoordinate_bounds ⟨hs.trans_le ht.1, ht.2.trans hθ.2⟩).2
    exact ⟨hbnd.1, by linarith [hbnd.2]⟩
  have hV (t : ℝ) (ht : t ∈ Icc s θ) : |jacobiLiouvillePotential a b (jacobiAngleCoordinate t)| ≤ A + B / t ^ 2 := by
    have ht₀ := hs.trans_le ht.1
    have hbnd := jacobiAngleCoordinate_bounds ⟨ht₀, ht.2.trans hθ.2⟩
    exact abs_jacobiLiouvillePotential_le a b (1 / Real.pi ^ 2) t (jacobiAngleCoordinate t)
      (by positivity) ht₀ hbnd.2 (by simpa only [div_eq_mul_inv, mul_comm, mul_one] using hbnd.1)
  have hprop := jacobiLiouvilleEnergy_le_exp_inverseSquare a b ha n hk₀ hs hsθ hcoord hV
  have hnum : (A * θ - B / θ) - (A * s - B / s) ≤ A * (Real.pi / 3) + 2 * B * (n : ℝ) := by
    have has := mul_nonneg hA hs.le
    have hbt := div_nonneg hB hθ.1.le
    have hat := mul_le_mul_of_nonneg_left hθ.2 hA
    have hbs : B / s = 2 * B * (n : ℝ) := by dsimp [s]; field_simp [hn₀.ne'] <;> ring
    rw [hbs]
    linarith
  have hexponent : ((A * θ - B / θ) - (A * s - B / s)) / k ≤ H := by
    apply (div_le_iff₀ hk₀).mpr
    have hkH := mul_le_mul_of_nonneg_left hk hH
    have hnA := mul_le_mul_of_nonneg_left hn₁ (mul_nonneg hA (by positivity : 0 ≤ Real.pi / 3))
    dsimp [H] at hkH ⊢
    nlinarith
  calc
    _ ≤ oscillatorEnergy k (jacobiLiouvilleWave a b n s) (jacobiLiouvilleVelocity a b n s) *
        Real.exp (((A * θ - B / θ) - (A * s - B / s)) / k) := hprop
    _ ≤ (C * jacobiEndpointSqNorm a b n) * Real.exp H :=
      mul_le_mul (hinitial n hn) (Real.exp_le_exp.mpr hexponent) (Real.exp_nonneg _)
        (mul_nonneg hC (jacobiEndpointSqNorm_pos n ha hb).le)
    _ = _ := by ring

/-- Each positive-degree Jacobi wave has the sharp bound beyond its endpoint scale. -/
theorem exists_jacobiWave_sq_large_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (x : ℝ), x ∈ Ioc (0 : ℝ) (1 / 4) →
      1 / 4 ≤ (n : ℝ) ^ 2 * x →
      jacobiWave a b (jacobiEndpointSqNorm a b) n x ^ 2 ≤ C / Real.sqrt x := by
  obtain ⟨C, hC, henergy⟩ := exists_jacobiLiouvilleEnergy_large_bound a b ha hb
  refine ⟨max (2 * C) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n x hx hscale => ?_⟩
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    norm_num at hscale
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨θ, hθ, hθx⟩ := exists_jacobiAngleCoordinate hx
  have hθn : 1 / 2 ≤ θ * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (jacobiAngleCoordinate_le_sq θ) (sq_nonneg (n : ℝ))
    rw [hθx] at hmul
    nlinarith [mul_pos hθ.1 hn₀]
  have hsθ : 1 / (2 * (n : ℝ)) ≤ θ :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mpr (by nlinarith)
  have he := henergy n hn θ hθ hsθ
  have hw := jacobiWave_sq_le_of_liouvilleEnergy a b ha hb n
    (show jacobiAngleCoordinate θ ∈ Ioc (0 : ℝ) (1 / 4) by simpa only [hθx] using hx) hC he
  rw [hθx] at hw
  exact hw.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- The low-degree block contributes at most `C/x` when its rank is at most order `x⁻¹/²`. -/
theorem exists_jacobiKernel_diag_lowDegree_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ x ∈ Ioc (0 : ℝ) (1 / 4),
      (N : ℝ) ^ 2 * x ≤ 1 → jacobiKernel N a b x x ≤ C / x := by
  obtain ⟨D, hD, hendpoint⟩ := exists_jacobiProjectionKernel_diag_endpoint_normSum_bound
    a b 1 ha hb zero_le_one
  obtain ⟨B, hB, hnorm⟩ := exists_sum_inv_jacobiEndpointSqNorm_rank_bound a b ha hb
  refine ⟨D * B, mul_nonneg hD hB, fun N hN x hx hscale => ?_⟩
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hpower : x ^ a * (N : ℝ) ^ (2 * a + 2) ≤ 1 / x := by
    apply (le_div_iff₀ hx.1).mpr
    calc
      _ = ((N : ℝ) ^ 2 * x) ^ (a + 1) := by
        rw [Real.mul_rpow (sq_nonneg _) hx.1.le,
          ← Real.rpow_natCast_mul hN₀.le 2 (a + 1)]
        norm_num only [Nat.cast_ofNat]
        rw [show (2 : ℝ) * (a + 1) = 2 * a + 2 by ring,
          Real.rpow_add_one hx.1.ne' a]
        ring
      _ ≤ 1 := Real.rpow_le_one (mul_nonneg (sq_nonneg _) hx.1.le) hscale (by linarith)
  calc
    _ ≤ D * x ^ a * ∑ j : Fin N, (jacobiEndpointSqNorm a b j.val)⁻¹ :=
      hendpoint N x hx.1 hx.2 hscale
    _ ≤ D * x ^ a * (B * (N : ℝ) ^ (2 * a + 2)) :=
      mul_le_mul_of_nonneg_left (hnorm N hN) (mul_nonneg hD (Real.rpow_nonneg hx.1.le _))
    _ = (D * B) * (x ^ a * (N : ℝ) ^ (2 * a + 2)) := by ring
    _ ≤ (D * B) * (1 / x) := mul_le_mul_of_nonneg_left hpower (mul_nonneg hD hB)
    _ = _ := by ring

theorem jacobiKernel_diag_eq_sum (N : ℕ) (a b x : ℝ) :
    jacobiKernel N a b x x =
      ∑ j ∈ range N, jacobiWave a b (jacobiEndpointSqNorm a b) j x ^ 2 := by
  unfold jacobiKernel jacobiProjectionKernel
  simp only [← sq]
  exact Fin.sum_univ_eq_sum_range (fun j => jacobiWave a b (jacobiEndpointSqNorm a b) j x ^ 2) N

/-- The complete intermediate Jacobi diagonal bound, including negative shapes.
The degrees below `ceil(1/(2√x))` are summed using the endpoint estimate;
the remaining waves use the Liouville estimate. -/
theorem exists_jacobiKernel_diag_intermediate_bound (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 0 < N →
      ∀ x ∈ Set.Icc ((1 / 4) / (N : ℝ) ^ 2) (1 / 4),
        jacobiKernel N a b x x ≤ C * N / Real.sqrt x := by
  obtain ⟨D, hD, hlow⟩ := exists_jacobiKernel_diag_lowDegree_bound a b ha hb
  obtain ⟨E, hE, hhigh⟩ := exists_jacobiWave_sq_large_bound a b ha hb
  refine ⟨2 * D + E, by linarith, fun N hN x hx => ?_⟩
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hx₀ : 0 < x := (div_pos (by norm_num : (0 : ℝ) < 1 / 4) (sq_pos_of_pos hN₀)).trans_le hx.1
  have hxmem : x ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hx₀, hx.2⟩
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx₀
  have hs₂ : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx₀.le
  have hs₁ : Real.sqrt x ≤ 1 / 2 := by nlinarith [Real.sqrt_nonneg x, hx.2]
  have hNx : 1 / 2 ≤ (N : ℝ) * Real.sqrt x := by
    have hscale := (div_le_iff₀ (sq_pos_of_pos hN₀)).mp hx.1
    nlinarith [mul_pos hN₀ hs]
  have hratio : D / x ≤ 2 * D * N / Real.sqrt x := by
    apply (div_le_div_iff₀ hx₀ hs).mpr
    have hm := mul_le_mul_of_nonneg_right hNx hs.le
    have hscaled : Real.sqrt x ≤ 2 * N * x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hscaled hD]
  let r : ℝ := 1 / (2 * Real.sqrt x)
  let M : ℕ := ⌈r⌉₊
  have hr : 0 < r := by dsimp [r]; positivity
  have hM : 0 < M := Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using hr)
  have hceil : r ≤ (M : ℝ) := Nat.le_ceil r
  have hceilup : (M : ℝ) < r + 1 := Nat.ceil_lt_add_one hr.le
  have hrprod : r * Real.sqrt x = 1 / 2 := by dsimp [r]; field_simp [hs.ne']
  have hMprod_low : 1 / 2 ≤ (M : ℝ) * Real.sqrt x := by
    simpa only [hrprod] using mul_le_mul_of_nonneg_right hceil hs.le
  have hMprod : (M : ℝ) * Real.sqrt x ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hceilup.le hs.le
    nlinarith
  have hMscale : (M : ℝ) ^ 2 * x ≤ 1 := by
    have hm := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hs.le) hMprod 2
    simpa only [mul_pow, hs₂, one_pow] using hm
  have hfinish (h : jacobiKernel N a b x x ≤ D / x) :
      jacobiKernel N a b x x ≤ (2 * D + E) * N / Real.sqrt x := by
    calc
      _ ≤ D / x := h
      _ ≤ 2 * D * N / Real.sqrt x := hratio
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hE.le hN₀.le]) hs.le
  by_cases hNM : N ≤ M
  · apply hfinish
    exact hlow N hN x hxmem
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNM) 2) hx₀.le).trans hMscale)
  · have hMN : M ≤ N := (Nat.le_of_lt (Nat.lt_of_not_ge hNM))
    let f (j : ℕ) := jacobiWave a b (jacobiEndpointSqNorm a b) j x ^ 2
    have hsplit : jacobiKernel N a b x x = jacobiKernel M a b x x +
        ∑ j ∈ range (N - M), f (M + j) := by
      rw [jacobiKernel_diag_eq_sum N, jacobiKernel_diag_eq_sum M]
      change (∑ j ∈ range N, f j) = _
      rw [← Nat.add_sub_of_le hMN, Finset.sum_range_add]
      simp only [Nat.add_sub_cancel_left, f]
    have htail : (∑ j ∈ range (N - M), f (M + j)) ≤ (N : ℝ) * (E / Real.sqrt x) := by
      calc
        _ ≤ ∑ _j ∈ range (N - M), E / Real.sqrt x := by
          apply sum_le_sum
          intro j _
          apply hhigh (M + j) x hxmem
          have hprod : 1 / 2 ≤ ((M + j : ℕ) : ℝ) * Real.sqrt x :=
            hMprod_low.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right M j) hs.le)
          have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hprod 2
          rw [mul_pow, hs₂] at hpow
          norm_num at hpow
          simpa only [Nat.cast_add] using hpow
        _ = ((N - M : ℕ) : ℝ) * (E / Real.sqrt x) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N M) (div_nonneg hE.le hs.le)
    calc
      _ = jacobiKernel M a b x x + ∑ j ∈ range (N - M), f (M + j) := hsplit
      _ ≤ D / x + (N : ℝ) * (E / Real.sqrt x) := add_le_add (hlow M hM x hxmem hMscale) htail
      _ ≤ 2 * D * N / Real.sqrt x + (N : ℝ) * (E / Real.sqrt x) := add_le_add hratio le_rfl
      _ = _ := by ring

/-- Lemma 5.1: both finite Jacobi diagonal estimates hold for every `a,b>-1`. -/
theorem jacobiDiagonalBounds : JacobiDiagonalBounds := by
  intro a b ha hb
  obtain ⟨C, hC, hsmall⟩ := exists_jacobiKernel_diag_small_bound a b ha hb
  obtain ⟨D, hD, hintermediate⟩ := exists_jacobiKernel_diag_intermediate_bound a b ha hb
  refine ⟨1 / 4, by constructor <;> norm_num, 1, by decide, max C D,
    hC.trans_le (le_max_left _ _), fun N hN => ⟨?_, ?_⟩⟩
  · intro x hx
    have h := hsmall N hN x hx
    exact h.trans (by
      simpa only [mul_assoc, Real.rpow_eq_pow] using mul_le_mul_of_nonneg_right (le_max_left C D)
        (mul_nonneg (sq_nonneg (N : ℝ)) (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hx.1.le) a)))
  · intro x hx
    exact (hintermediate N hN x hx).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C D) (Nat.cast_nonneg N)) (Real.sqrt_nonneg x))

end PainleveOrthogonalSymplectic
