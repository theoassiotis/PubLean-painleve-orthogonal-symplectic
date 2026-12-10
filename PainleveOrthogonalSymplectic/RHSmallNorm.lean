module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
The Banach-space operator step of the small-norm argument in Sections 3–4 of
arXiv:2610.29947v1. All projections and multiplication operators are explicit bounded
linear maps supplied as premises. No contour boundary estimate or RH reconstruction
is asserted here. On an unbounded contour the unknown is the error `R₋ - I`, with
forcing `C₋ Δ`; the constant matrix `I` is not required to belong to the Banach space.
-/

open ContinuousLinearMap
open scoped Topology Ring ContDiff

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- The bounded perturbation operator, with projection and multiplication supplied
explicitly. In the RH application these are `C₋` and right multiplication by `Δ`. -/
def rhPerturbationOperator (P M : E →L[𝕜] E) : E →L[𝕜] E := P.comp M

omit [CompleteSpace E] in
theorem norm_rhPerturbationOperator_le (P M : E →L[𝕜] E) :
    ‖rhPerturbationOperator P M‖ ≤ ‖P‖ * ‖M‖ :=
  P.opNorm_comp_le M

omit [CompleteSpace E] in
theorem rhPerturbationOperator_small (P M : E →L[𝕜] E)
    (h : ‖P‖ * ‖M‖ < 1) : ‖rhPerturbationOperator P M‖ < 1 :=
  (norm_rhPerturbationOperator_le P M).trans_lt h

/-- The resolvent `(1 - T)⁻¹`, considered as an element of the operator algebra. -/
def smallNormResolvent (T : E →L[𝕜] E) : E →L[𝕜] E := Ring.inverse (1 - T)

/-- Solution of the inhomogeneous equation `u = b + T u`. -/
def smallNormSolution (T : E →L[𝕜] E) (b : E) : E := smallNormResolvent T b

theorem hasSum_smallNormResolvent (T : E →L[𝕜] E) (hT : ‖T‖ < 1) :
    HasSum (fun n : ℕ => T ^ n) (smallNormResolvent T) :=
  hasSum_geom_series_inverse T hT

theorem one_sub_mul_smallNormResolvent (T : E →L[𝕜] E) (hT : ‖T‖ < 1) :
    (1 - T) * smallNormResolvent T = 1 := by
  rw [smallNormResolvent, NormedRing.inverse_one_sub T hT]
  exact (Units.oneSub T hT).val_inv

theorem smallNormResolvent_mul_one_sub (T : E →L[𝕜] E) (hT : ‖T‖ < 1) :
    smallNormResolvent T * (1 - T) = 1 := by
  rw [smallNormResolvent, NormedRing.inverse_one_sub T hT]
  exact (Units.oneSub T hT).inv_val

theorem norm_smallNormResolvent_le (T : E →L[𝕜] E) (hT : ‖T‖ < 1) :
    ‖smallNormResolvent T‖ ≤ (1 - ‖T‖)⁻¹ := by
  have hn := tsum_geometric_le_of_norm_lt_one T hT
  have hi : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [← (hasSum_smallNormResolvent T hT).tsum_eq]
  linarith

theorem smallNormSolution_eq (T : E →L[𝕜] E) (hT : ‖T‖ < 1) (b : E) :
    smallNormSolution T b = b + T (smallNormSolution T b) := by
  have h := congrArg (fun A : E →L[𝕜] E => A b) (one_sub_mul_smallNormResolvent T hT)
  change smallNormSolution T b - T (smallNormSolution T b) = b at h
  exact sub_eq_iff_eq_add.mp h

theorem smallNormSolution_unique (T : E →L[𝕜] E) (hT : ‖T‖ < 1)
    (b u : E) (hu : u = b + T u) : u = smallNormSolution T b := by
  have heq : (1 - T) u = b := by
    change u - T u = b
    exact sub_eq_iff_eq_add.mpr hu
  have h := congrArg (fun A : E →L[𝕜] E => A u) (smallNormResolvent_mul_one_sub T hT)
  change smallNormResolvent T ((1 - T) u) = u at h
  rw [heq] at h
  exact h.symm

/-- Existence and uniqueness for the small-norm equation. -/
theorem existsUnique_smallNormSolution (T : E →L[𝕜] E) (hT : ‖T‖ < 1) (b : E) :
    ∃! u : E, u = b + T u :=
  ⟨smallNormSolution T b, smallNormSolution_eq T hT b,
    fun u hu => smallNormSolution_unique T hT b u hu⟩

theorem norm_smallNormSolution_le (T : E →L[𝕜] E) (hT : ‖T‖ < 1) (b : E) :
    ‖smallNormSolution T b‖ ≤ ‖b‖ / (1 - ‖T‖) := by
  calc
    ‖smallNormSolution T b‖ ≤ ‖smallNormResolvent T‖ * ‖b‖ :=
      (smallNormResolvent T).le_opNorm b
    _ ≤ (1 - ‖T‖)⁻¹ * ‖b‖ := mul_le_mul_of_nonneg_right
      (norm_smallNormResolvent_le T hT) (norm_nonneg _)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

/-- The usual `2 ‖b‖` estimate when the perturbation norm is at most one half. -/
theorem norm_smallNormSolution_le_two (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1 / 2) (b : E) :
    ‖smallNormSolution T b‖ ≤ 2 * ‖b‖ := by
  have hsmall : ‖T‖ < 1 := by linarith
  refine (norm_smallNormSolution_le T hsmall b).trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 1 - ‖T‖)).mpr
  nlinarith [norm_nonneg b]

/-- For the circle problem, subtracting the identity vector is equivalent to using
forcing `T e`. This version requires the chosen identity vector `e` to belong to `E`. -/
theorem smallNormSolution_sub_eq (T : E →L[𝕜] E) (hT : ‖T‖ < 1) (e : E) :
    smallNormSolution T e - e = smallNormSolution T (T e) := by
  apply smallNormSolution_unique T hT (T e)
  rw [map_sub]
  have heq : T e + (T (smallNormSolution T e) - T e) = T (smallNormSolution T e) := by abel
  rw [heq]
  exact sub_eq_iff_eq_add.mpr ((smallNormSolution_eq T hT e).trans (add_comm _ _))

/-- The explicit error equation on an unbounded contour. Here `Δ` belongs to `E`,
`M` is a supplied bounded multiplication operator, and `P` is a supplied projection. -/
theorem existsUnique_rhSmallNormError (P M : E →L[𝕜] E)
    (hsmall : ‖P‖ * ‖M‖ < 1) (Δ : E) :
    ∃! u : E, u = P Δ + P (M u) :=
  existsUnique_smallNormSolution (rhPerturbationOperator P M)
    (rhPerturbationOperator_small P M hsmall) (P Δ)

/-- The abstract `L²` error estimate behind equation (44), with the projection
norm and the forcing norm retained explicitly. -/
theorem norm_rhSmallNormError_le (P M : E →L[𝕜] E)
    (hsmall : ‖P‖ * ‖M‖ ≤ 1 / 2) (Δ : E) :
    ‖smallNormSolution (rhPerturbationOperator P M) (P Δ)‖ ≤ 2 * ‖P‖ * ‖Δ‖ := by
  have hT : ‖rhPerturbationOperator P M‖ ≤ 1 / 2 :=
    (norm_rhPerturbationOperator_le P M).trans hsmall
  calc
    _ ≤ 2 * ‖P Δ‖ := norm_smallNormSolution_le_two _ hT _
    _ ≤ 2 * (‖P‖ * ‖Δ‖) := mul_le_mul_of_nonneg_left (P.le_opNorm Δ) (by norm_num)
    _ = _ := by ring

/-- Exact finite Neumann expansion, before making any asymptotic estimates. -/
theorem smallNormResolvent_neumann_remainder (T : E →L[𝕜] E) (hT : ‖T‖ < 1) (n : ℕ) :
    smallNormResolvent T = (∑ k ∈ Finset.range n, T ^ k) +
      T ^ n * smallNormResolvent T :=
  NormedRing.inverse_one_sub_nth_order' n hT

theorem smallNormSolution_neumann_remainder (T : E →L[𝕜] E) (hT : ‖T‖ < 1)
    (b : E) (n : ℕ) :
    smallNormSolution T b = (∑ k ∈ Finset.range n, (T ^ k) b) +
      (T ^ n) (smallNormSolution T b) := by
  simpa only [smallNormSolution, add_apply, sum_apply, mul_apply_eq_comp]
    using congrArg (fun A : E →L[𝕜] E => A b)
      (smallNormResolvent_neumann_remainder T hT n)

/-- The error after `n` Neumann terms is bounded in the Banach-space norm. -/
theorem norm_smallNormSolution_neumann_remainder_le (T : E →L[𝕜] E) (hT : ‖T‖ < 1)
    (b : E) (n : ℕ) :
    ‖smallNormSolution T b - ∑ k ∈ Finset.range n, (T ^ k) b‖ ≤
      ‖T‖ ^ n * (‖b‖ / (1 - ‖T‖)) := by
  have hpow : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
    cases n with
    | zero =>
      change ‖(1 : E →L[𝕜] E)‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    | succ n => exact norm_pow_le' T (Nat.succ_pos n)
  have heq := smallNormSolution_neumann_remainder T hT b n
  rw [← sub_eq_iff_eq_add'] at heq
  rw [heq]
  calc
    ‖(T ^ n) (smallNormSolution T b)‖ ≤ ‖T ^ n‖ * ‖smallNormSolution T b‖ :=
      (T ^ n).le_opNorm _
    _ ≤ ‖T‖ ^ n * (‖b‖ / (1 - ‖T‖)) :=
      mul_le_mul hpow (norm_smallNormSolution_le T hT b)
        (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

/-- Parameter derivative of the resolvent, in operator norm. -/
theorem hasDerivAt_smallNormResolvent {T : 𝕜 → E →L[𝕜] E} {T' : E →L[𝕜] E} {x : 𝕜}
    (hT : HasDerivAt T T' x) (hsmall : ‖T x‖ < 1) :
    HasDerivAt (fun y => smallNormResolvent (T y))
      (smallNormResolvent (T x) * T' * smallNormResolvent (T x)) x := by
  have hinner : HasDerivAt (fun y => 1 - T y) (-T') x :=
    HasDerivAt.const_sub 1 hT
  have hinv := (hasFDerivAt_ringInverse (𝕜 := 𝕜) (Units.oneSub (T x) hsmall)).comp_hasDerivAt
    x hinner
  simpa only [Function.comp_def, smallNormResolvent, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, neg_mul, mul_neg, neg_neg,
    ← NormedRing.inverse_one_sub (T x) hsmall] using hinv

/-- Differentiating `u = b + T u` gives `u' = (1-T)⁻¹ (b' + T' u)`.
The hypotheses concern derivatives in the Banach/operator norms. -/
theorem hasDerivAt_smallNormSolution {T : 𝕜 → E →L[𝕜] E} {T' : E →L[𝕜] E}
    {b : 𝕜 → E} {b' : E} {x : 𝕜}
    (hT : HasDerivAt T T' x) (hb : HasDerivAt b b' x) (hsmall : ‖T x‖ < 1) :
    HasDerivAt (fun y => smallNormSolution (T y) (b y))
      (smallNormSolution (T x) (b' + T' (smallNormSolution (T x) (b x)))) x := by
  simpa only [smallNormSolution, map_add, mul_apply_eq_comp, add_comm]
    using (hasDerivAt_smallNormResolvent hT hsmall).clm_apply hb

/-- Parameter differentiation with a fixed bounded projection and explicit
operator-norm and Banach-space derivatives of the multiplication and jump data. -/
theorem hasDerivAt_rhSmallNormError (P : E →L[𝕜] E)
    {M : 𝕜 → E →L[𝕜] E} {M' : E →L[𝕜] E} {Δ : 𝕜 → E} {Δ' : E} {x : 𝕜}
    (hM : HasDerivAt M M' x) (hΔ : HasDerivAt Δ Δ' x)
    (hsmall : ‖P‖ * ‖M x‖ < 1) :
    HasDerivAt (fun y => smallNormSolution (rhPerturbationOperator P (M y)) (P (Δ y)))
      (smallNormSolution (rhPerturbationOperator P (M x))
        (P Δ' + P (M' (smallNormSolution (rhPerturbationOperator P (M x)) (P (Δ x)))))) x := by
  have hT : HasDerivAt (fun y => rhPerturbationOperator P (M y)) (P.comp M') x := by
    simpa only [rhPerturbationOperator, zero_comp, zero_add] using
      (hasDerivAt_const x P).clm_comp hM
  have hb : HasDerivAt (fun y => P (Δ y)) (P Δ') x := by
    simpa only [zero_apply, zero_add] using (hasDerivAt_const x P).clm_apply hΔ
  exact hasDerivAt_smallNormSolution hT hb (rhPerturbationOperator_small P (M x) hsmall)

/-- Analytic parameter dependence follows from analyticity in operator norm. -/
theorem analyticAt_smallNormResolvent {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : F → E →L[𝕜] E} {x : F} (hT : AnalyticAt 𝕜 T x) (hsmall : ‖T x‖ < 1) :
    AnalyticAt 𝕜 (fun y => smallNormResolvent (T y)) x := by
  have hinner : AnalyticAt 𝕜 (fun y => 1 - T y) x := analyticAt_const.sub hT
  have hinv : AnalyticAt 𝕜 (Ring.inverse : (E →L[𝕜] E) → E →L[𝕜] E) (1 - T x) :=
    analyticAt_inverse (𝕜 := 𝕜) (Units.oneSub (T x) hsmall)
  simpa only [smallNormResolvent, Function.comp_def] using hinv.comp (f := fun y : F => 1 - T y) (x := x) hinner

theorem analyticAt_smallNormSolution {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : F → E →L[𝕜] E} {b : F → E} {x : F}
    (hT : AnalyticAt 𝕜 T x) (hb : AnalyticAt 𝕜 b x) (hsmall : ‖T x‖ < 1) :
    AnalyticAt 𝕜 (fun y => smallNormSolution (T y) (b y)) x := by
  exact ((ContinuousLinearMap.apply 𝕜 E).flip.analyticAt_bilinear _).comp₂
    (analyticAt_smallNormResolvent hT hsmall) hb

theorem contDiffAt_smallNormResolvent {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {T : F → E →L[𝕜] E} {x : F}
    (hT : ContDiffAt 𝕜 n T x) (hsmall : ‖T x‖ < 1) :
    ContDiffAt 𝕜 n (fun y => smallNormResolvent (T y)) x := by
  have hinv : ContDiffAt 𝕜 n (Ring.inverse : (E →L[𝕜] E) → E →L[𝕜] E) (1 - T x) :=
    contDiffAt_ringInverse 𝕜 (Units.oneSub (T x) hsmall)
  simpa only [smallNormResolvent, Function.comp_def] using
    hinv.comp x (contDiffAt_const.sub hT)

theorem contDiffAt_smallNormSolution {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {T : F → E →L[𝕜] E} {b : F → E} {x : F}
    (hT : ContDiffAt 𝕜 n T x) (hb : ContDiffAt 𝕜 n b x) (hsmall : ‖T x‖ < 1) :
    ContDiffAt 𝕜 n (fun y => smallNormSolution (T y) (b y)) x :=
  (contDiffAt_smallNormResolvent hT hsmall).clm_apply hb

omit [CompleteSpace E] in
/-- The ordinary Leibniz formula for applying an operator-valued parameter family
to a vector-valued parameter family. -/
theorem iteratedDeriv_clm_apply {T : 𝕜 → E →L[𝕜] E} {u : 𝕜 → E} {n : ℕ} {x : 𝕜}
    (hT : ContDiffAt 𝕜 n T x) (hu : ContDiffAt 𝕜 n u x) :
    iteratedDeriv n (fun y => T y (u y)) x =
      ∑ k ∈ Finset.range (n + 1), n.choose k •
        (iteratedDeriv k T x) (iteratedDeriv (n - k) u x) := by
  let : IsBoundedSMul (E →L[𝕜] E) E :=
    .of_norm_smul_le fun T u => T.le_opNorm u
  let : IsScalarTower 𝕜 (E →L[𝕜] E) E := ⟨fun _ _ _ => rfl⟩
  have h := iteratedDerivWithin_smul (Set.mem_univ x) uniqueDiffOn_univ
    hT.contDiffWithinAt hu.contDiffWithinAt
  change iteratedDerivWithin n (fun y => T y (u y)) Set.univ x = _ at h
  simpa only [iteratedDerivWithin_univ, ContinuousLinearMap.smul_def] using h

/-- Exact recursion for every parameter derivative. The right side uses only lower
derivatives of the solution and derivatives of the supplied operator and forcing. -/
theorem iteratedDeriv_smallNormSolution {T : 𝕜 → E →L[𝕜] E} {b : 𝕜 → E}
    {n : ℕ} {x : 𝕜} (hT : ContDiffAt 𝕜 n T x) (hb : ContDiffAt 𝕜 n b x)
    (hsmall : ‖T x‖ < 1) :
    iteratedDeriv n (fun y => smallNormSolution (T y) (b y)) x =
      smallNormSolution (T x) (iteratedDeriv n b x +
        ∑ k ∈ Finset.range n, n.choose (k + 1) •
          (iteratedDeriv (k + 1) T x)
            (iteratedDeriv (n - (k + 1)) (fun y => smallNormSolution (T y) (b y)) x)) := by
  let u : 𝕜 → E := fun y => smallNormSolution (T y) (b y)
  have hu : ContDiffAt 𝕜 n u x := contDiffAt_smallNormSolution hT hb hsmall
  have heq : u =ᶠ[𝓝 x] (fun y => b y + T y (u y)) := by
    filter_upwards [hT.continuousAt.norm.eventually (gt_mem_nhds hsmall)] with y hy
    exact smallNormSolution_eq (T y) hy (b y)
  have hd := heq.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_add hb (hT.clm_apply hu), iteratedDeriv_clm_apply hT hu,
    Finset.sum_range_succ'] at hd
  simp only [Nat.choose_zero_right, one_smul, iteratedDeriv_zero, Nat.sub_zero] at hd
  apply smallNormSolution_unique (T x) hsmall
  simpa only [u, add_assoc] using hd

/-- Quantitative form of the derivative recursion, retaining each supplied
operator derivative norm explicitly. -/
theorem norm_iteratedDeriv_smallNormSolution_le {T : 𝕜 → E →L[𝕜] E} {b : 𝕜 → E}
    {n : ℕ} {x : 𝕜} (hT : ContDiffAt 𝕜 n T x) (hb : ContDiffAt 𝕜 n b x)
    (hsmall : ‖T x‖ < 1) :
    ‖iteratedDeriv n (fun y => smallNormSolution (T y) (b y)) x‖ ≤
      (‖iteratedDeriv n b x‖ +
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * ‖iteratedDeriv (k + 1) T x‖ *
          ‖iteratedDeriv (n - (k + 1)) (fun y => smallNormSolution (T y) (b y)) x‖) /
        (1 - ‖T x‖) := by
  rw [iteratedDeriv_smallNormSolution hT hb hsmall]
  refine (norm_smallNormSolution_le (T x) hsmall _).trans ?_
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hsmall).le
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  calc
    ‖n.choose (k + 1) • (iteratedDeriv (k + 1) T x)
        (iteratedDeriv (n - (k + 1)) (fun y => smallNormSolution (T y) (b y)) x)‖ ≤
      (n.choose (k + 1) : ℝ) * ‖(iteratedDeriv (k + 1) T x)
        (iteratedDeriv (n - (k + 1)) (fun y => smallNormSolution (T y) (b y)) x)‖ :=
      norm_nsmul_le
    _ ≤ (n.choose (k + 1) : ℝ) * (‖iteratedDeriv (k + 1) T x‖ *
        ‖iteratedDeriv (n - (k + 1)) (fun y => smallNormSolution (T y) (b y)) x‖) :=
      mul_le_mul_of_nonneg_left ((iteratedDeriv (k + 1) T x).le_opNorm _) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end
end PainleveOrthogonalSymplectic
