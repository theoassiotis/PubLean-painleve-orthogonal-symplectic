module

public import MatrixBougerol.GeneralL2PicardSDE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! The source phase equation on a finite interval, made autonomous by adjoining
its deterministic clock. The clock is clipped only outside the source interval. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal

namespace SineBetaPhaseFinite

abbrev State := Fin 2 → ℝ

def clampClock (s : ℝ) : ℝ := max 0 (min s 1)

lemma clampClock_mem (s : ℝ) : clampClock s ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

lemma clampClock_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clampClock s = s := by
  simp [clampClock, min_eq_left hs.2, max_eq_right hs.1]

lemma lipschitz_clampClock : LipschitzWith 1 clampClock :=
  (LipschitzWith.id.min_const 1).const_max 0

def forcing (a x s : ℝ) : ℝ := a * x / 2 * Real.exp (a * (clampClock s - 1) / 2)

def forcingBound (a x : ℝ) : ℝ := |a * x / 2| * Real.exp |a|
def forcingLip (a x : ℝ) : ℝ≥0 :=
  ⟨|a * x / 2| * Real.exp |a| * (|a| / 2), by positivity⟩

lemma exp_bound {a s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Real.exp (a * (s - 1) / 2) ≤ Real.exp |a| := by
  apply Real.exp_le_exp.mpr
  have ha : -|a| ≤ a := neg_abs_le a
  have hb : a ≤ |a| := le_abs_self a
  have hc : |a| ≥ 0 := abs_nonneg a
  have hmul := mul_nonneg (show 0 ≤ a + |a| by linarith) hs.1
  have hmul' := mul_nonneg (show 0 ≤ |a| - a by linarith) hs.1
  have hmul'' := mul_nonneg hc (show 0 ≤ 1 - s by linarith [hs.2])
  nlinarith [mul_nonneg (show 0 ≤ a + |a| by linarith)
    (show 0 ≤ 1 - s by linarith [hs.2])]

lemma norm_forcing_le (a x s : ℝ) : ‖forcing a x s‖ ≤ forcingBound a x := by
  rw [forcing, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (exp_bound (clampClock_mem s)) (abs_nonneg _)

lemma lipschitz_forcing (a x : ℝ) : LipschitzWith (forcingLip a x) (forcing a x) := by
  let f : ℝ → ℝ := fun s => a * x / 2 * Real.exp (a * (s - 1) / 2)
  have hd (s : ℝ) : HasDerivAt f
      (a * x / 2 * Real.exp (a * (s - 1) / 2) * (a / 2)) s := by
    convert (((hasDerivAt_id s).sub_const 1).const_mul a |>.div_const 2).exp.const_mul
      (a * x / 2) using 1 <;> simp [f]; ring
  have hl : LipschitzOnWith (forcingLip a x) f (Icc 0 1) := by
    apply (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun s _ => (hd s).hasDerivWithinAt)
    intro s hs
    change ‖a * x / 2 * Real.exp (a * (s - 1) / 2) * (a / 2)‖ ≤ _
    simp only [norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      abs_of_pos (Real.exp_pos _)]
    change |a * x| / 2 * Real.exp (a * (s - 1) / 2) * (|a| / 2) ≤
      |a * x / 2| * Real.exp |a| * (|a| / 2)
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_bound hs) (by positivity)) (by positivity)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  exact (hl.dist_le_mul _ (clampClock_mem s) _ (clampClock_mem t)).trans
    (mul_le_mul_of_nonneg_left (by simpa using lipschitz_clampClock.dist_le_mul s t) (by positivity))

def drift (a x ell : ℝ) (z : State) (i : Fin 2) : ℝ :=
  if i = 0 then forcing a x (z 1) - a * Real.sin (z 0) + ell * (Real.cos (z 0) - 1)
  else 1

def diffusion (z : State) (i u : Fin 2) : ℝ :=
  if i = 0 then if u = 0 then Real.cos (z 0) - 1 else Real.sin (z 0) else 0

def initial (theta : ℝ) : State := fun i => if i = 0 then theta else 0

lemma lipschitz_eval (i : Fin 2) : LipschitzWith 1 (fun z : State => z i) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa [dist_eq_norm] using norm_le_pi_norm (z - w) i

def driftLip (a x ell : ℝ) : ℝ≥0 := forcingLip a x + ⟨|a|, abs_nonneg _⟩ +
  ⟨|ell|, abs_nonneg _⟩

lemma lipschitz_drift (a x ell : ℝ) (i : Fin 2) :
    LipschitzWith (driftLip a x ell) (fun z => drift a x ell z i) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  by_cases hi : i = 0
  · simp only [drift, hi, ↓reduceIte, dist_eq_norm]
    have hf := ((lipschitz_forcing a x).comp (lipschitz_eval 1)).dist_le_mul z w
    have hs := (Real.lipschitzWith_sin.comp (lipschitz_eval 0)).dist_le_mul z w
    have hc := (Real.lipschitzWith_cos.comp (lipschitz_eval 0)).dist_le_mul z w
    simp only [Function.comp_apply, dist_eq_norm, NNReal.coe_one, one_mul, mul_one] at hf hs hc
    calc
      _ = ‖(forcing a x (z 1) - forcing a x (w 1)) -
          a * (Real.sin (z 0) - Real.sin (w 0)) +
          ell * (Real.cos (z 0) - Real.cos (w 0))‖ := by congr 1; ring
      _ ≤ (‖forcing a x (z 1) - forcing a x (w 1)‖ +
          ‖a * (Real.sin (z 0) - Real.sin (w 0))‖) +
          ‖ell * (Real.cos (z 0) - Real.cos (w 0))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (forcingLip a x : ℝ) * ‖z - w‖ + |a| * ‖z - w‖ +
          |ell| * ‖z - w‖ := by
        simp only [norm_mul, Real.norm_eq_abs] at *
        exact add_le_add (add_le_add hf (mul_le_mul_of_nonneg_left hs (abs_nonneg a)))
          (mul_le_mul_of_nonneg_left hc (abs_nonneg ell))
      _ = _ := by
        change _ = ((forcingLip a x : ℝ) + |a| + |ell|) * ‖z - w‖
        ring
  · simp only [drift, hi, ↓reduceIte, dist_self]
    positivity

lemma lipschitz_diffusion (i u : Fin 2) :
    LipschitzWith 1 (fun z => diffusion z i u) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  by_cases hi : i = 0
  · by_cases hu : u = 0
    · simpa [diffusion, hi, hu, dist_eq_norm, Function.comp_apply] using
        (Real.lipschitzWith_cos.comp (lipschitz_eval 0)).dist_le_mul z w
    · simpa [diffusion, hi, hu, Function.comp_apply] using
        (Real.lipschitzWith_sin.comp (lipschitz_eval 0)).dist_le_mul z w
  · simp [diffusion, hi]

def driftBound (a x ell : ℝ) : ℝ≥0 :=
  ⟨forcingBound a x + |a| + 2 * |ell| + 1, by unfold forcingBound; positivity⟩

lemma norm_drift_le (a x ell : ℝ) (z : State) (i : Fin 2) :
    ‖drift a x ell z i‖ ≤ (driftBound a x ell : ℝ) := by
  by_cases hi : i = 0
  · simp only [drift, hi, ↓reduceIte]
    have hs : ‖a * Real.sin (z 0)‖ ≤ |a| := by
      simpa [norm_mul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (z 0)) (abs_nonneg a)
    have hc : ‖ell * (Real.cos (z 0) - 1)‖ ≤ 2 * |ell| := by
      have hh : ‖Real.cos (z 0) - 1‖ ≤ 2 := by
        calc
          _ ≤ ‖Real.cos (z 0)‖ + ‖(1 : ℝ)‖ := norm_sub_le _ _
          _ ≤ 2 := by simpa only [Real.norm_eq_abs, norm_one] using
            (show |Real.cos (z 0)| + 1 ≤ 2 by linarith [Real.abs_cos_le_one (z 0)])
      rw [norm_mul]
      simpa [Real.norm_eq_abs, mul_comm] using
        mul_le_mul_of_nonneg_left hh (norm_nonneg ell)
    calc
      _ ≤ ‖forcing a x (z 1) - a * Real.sin (z 0)‖ +
          ‖ell * (Real.cos (z 0) - 1)‖ := norm_add_le _ _
      _ ≤ forcingBound a x + |a| + 2 * |ell| :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_forcing_le a x _) hs)) hc
      _ ≤ _ := by change _ ≤ forcingBound a x + |a| + 2 * |ell| + 1; linarith
  · simp only [drift, hi, ↓reduceIte, norm_one]
    change 1 ≤ forcingBound a x + |a| + 2 * |ell| + 1
    have hh : 0 ≤ forcingBound a x := by unfold forcingBound; positivity
    linarith [abs_nonneg a, abs_nonneg ell]

lemma drift_growth (a x ell : ℝ) (z : State) (i : Fin 2) :
    ‖drift a x ell z i‖ ≤ (driftBound a x ell : ℝ) * (1 + ‖z‖) :=
  (norm_drift_le a x ell z i).trans (by nlinarith [(driftBound a x ell).coe_nonneg, norm_nonneg z])

lemma norm_diffusion_le (z : State) (i u : Fin 2) : ‖diffusion z i u‖ ≤ 2 := by
  by_cases hi : i = 0
  · by_cases hu : u = 0
    · simp only [diffusion, hi, hu, ↓reduceIte]
      exact (norm_sub_le _ _).trans (by simpa only [Real.norm_eq_abs, norm_one] using
          (show |Real.cos (z 0)| + 1 ≤ 2 by linarith [Real.abs_cos_le_one (z 0)]))
    · simpa [diffusion, hi, hu, Real.norm_eq_abs] using
        (Real.abs_sin_le_one (z 0)).trans (show (1 : ℝ) ≤ 2 by norm_num)
  · simp [diffusion, hi]

lemma diffusion_growth (z : State) (i u : Fin 2) :
    ‖diffusion z i u‖ ≤ (2 : ℝ≥0) * (1 + ‖z‖) :=
  (norm_diffusion_le z i u).trans (by norm_num)

section Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A zero integrand has zero actual continuous local Itô integral, simultaneously
at every time. This follows from its canonical terminal L² characterization. -/
lemma continuousLocalIto_eq_zero {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hK0 : ∀ t ω, K t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hB ℱ hBa hind K hKa hKc t ω = 0 := by
  have hc : ∀ᵐ ω ∂P, Continuous (fun _ : ℝ≥0 => (0 : ℝ)) :=
    Filter.Eventually.of_forall fun _ => continuous_const
  have hNI (T : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun _ _ => 0) T ∧
      (fun _ : Ω => (0 : ℝ)) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    refine ⟨0, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.prod P)] with z hz
      simpa [horizonIntegrand] using hz
    · simp only [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
      exact hω.symm
  have hagree := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind K hKa hKc
    (fun _ _ => 0) (stronglyAdapted_const ℱ 0) hc 0
    (Filter.Eventually.of_forall fun _ _ => by simp)
    (fun _ _ => 0) hc hNI
  filter_upwards [hagree] with ω hω
  intro t
  exact hω t (fun s _ => hK0 s ω) t le_rfl

/-- Canonical continuous local Itô integral for either coefficient of the
augmented phase process. -/
def phaseIto (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → State) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (i u : Fin 2) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB u) ℱ (hBa u) (hind u)
    (fun t ω => diffusion (X t ω) i u)
    (fun t => (lipschitz_diffusion i u).continuous.comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ h => (lipschitz_diffusion i u).continuous.comp h)

/-- Actual global adapted strong solution of the globally Lipschitz augmented
system. Brownian laws, adaptation and independence from the past are the exact
hypotheses of the pinned L² Picard solver. -/
theorem exists_augmented_phase (a x ell theta : ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P) :
    ∃ X : ℝ≥0 → Ω → State,
    ∃ hXa : StronglyAdapted ℱ X,
    ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
      (∀ t, MemLp (X t) 2 P) ∧
      (X 0 =ᵐ[P] fun _ => initial theta) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ T i, X T ω i - X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (X r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind X hXa hXc i u T ω) := by
  have hex := MatrixBougerol.GeneralL2PicardSDE.exists_general_sde
    2 2 B hB ℱ hBa hind (drift a x ell) diffusion
    (driftLip a x ell) 1 (driftBound a x ell) 2
    (lipschitz_drift a x ell) lipschitz_diffusion
    (drift_growth a x ell) diffusion_growth
    (fun _ : Ω => initial theta) stronglyMeasurable_const (memLp_const _)
  obtain ⟨X, hXa, hXc, J, hX2, hX0, hcap, hJ, heq⟩ := hex
  exact ⟨X, hXa, hXc, hX2, hX0, hcap, heq⟩

/-- On a finite source horizon the augmented clock is deterministic and the
clamp can be removed. This applies to the translated solution above. -/
theorem finite_phase_unclamp (a x ell theta : ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → State) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX0 : X 0 =ᵐ[P] fun _ => initial theta)
    (hXeq : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 → ∀ i,
      X T ω i - X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (X r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind X hXa hXc i u T ω) :
    (∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 → X T ω 1 = (T : ℝ)) ∧
    (∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
      X T ω 0 - theta -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a * x / 2 * Real.exp (a * (r - 1) / 2) -
            a * Real.sin (X r.toNNReal ω 0) +
            ell * (Real.cos (X r.toNNReal ω 0) - 1))) =
        phaseIto B hB ℱ hBa hind X hXa hXc 0 0 T ω +
        phaseIto B hB ℱ hBa hind X hXa hXc 0 1 T ω) := by
  have hz (u : Fin 2) : ∀ᵐ ω ∂P, ∀ T,
      phaseIto B hB ℱ hBa hind X hXa hXc 1 u T ω = 0 := by
    apply continuousLocalIto_eq_zero
    intro t ω
    simp [diffusion]
  have hclock : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 → X T ω 1 = (T : ℝ) := by
    filter_upwards [hXeq, hX0, ae_all_iff.mpr hz] with ω he h0 hzero
    intro T hT
    have h := he T hT 1
    have h01 : X 0 ω 1 = 0 := by simpa [initial] using congrFun h0 1
    have hint : (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (X r.toNNReal ω) 1) =
        (T : ℝ) := by
      simp [drift, integral_const, Real.volume_real_Ioc_of_le T.coe_nonneg]
    rw [h01, hint, Fin.sum_univ_two, hzero 0 T, hzero 1 T] at h
    linarith
  refine ⟨hclock, ?_⟩
  filter_upwards [hXeq, hX0, hclock] with ω he h0 hc
  intro T hT
  have hint : (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (X r.toNNReal ω) 0) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ),
        (a * x / 2 * Real.exp (a * (r - 1) / 2) -
          a * Real.sin (X r.toNNReal ω 0) +
          ell * (Real.cos (X r.toNNReal ω 0) - 1)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hr1 : r ≤ 1 := hr.2.trans (by exact_mod_cast hT)
    have hrnn : r.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hr1
    simp only [drift, ↓reduceIte, forcing, hc _ hrnn, Real.coe_toNNReal _ hr0,
      clampClock_eq ⟨hr0, hr1⟩]
  have h00 : X 0 ω 0 = theta := by simpa [initial] using congrFun h0 0
  have h := he T hT 0
  rw [h00, hint, Fin.sum_univ_two] at h
  exact h

/-- The source equation on `0 ≤ t ≤ 1`, with the auxiliary clock recovered
exactly. Replacing `t` by `u + 1` gives the forcing
`a*x/2 * exp(a*u/2)` on the source interval `-1 ≤ u ≤ 0`.
The two stochastic terms are the actual continuous local Itô integrals against
the supplied Brownian drivers. -/
theorem exists_finite_phase (a x ell theta : ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P) :
    ∃ X : ℝ≥0 → Ω → State,
    ∃ hXa : StronglyAdapted ℱ X,
    ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
      (∀ t, MemLp (X t) 2 P) ∧
      (X 0 =ᵐ[P] fun _ => initial theta) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ t, X t ω 1 = (t : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
        X T ω 0 - theta -
          (∫ r in Ioc (0 : ℝ) (T : ℝ),
            (a * x / 2 * Real.exp (a * (r - 1) / 2) -
              a * Real.sin (X r.toNNReal ω 0) +
              ell * (Real.cos (X r.toNNReal ω 0) - 1))) =
          phaseIto B hB ℱ hBa hind X hXa hXc 0 0 T ω +
          phaseIto B hB ℱ hBa hind X hXa hXc 0 1 T ω) := by
  obtain ⟨X, hXa, hXc, hX2, hX0, hcap, heq⟩ :=
    exists_augmented_phase a x ell theta B hB ℱ hBa hind
  have hz (u : Fin 2) : ∀ᵐ ω ∂P, ∀ T,
      phaseIto B hB ℱ hBa hind X hXa hXc 1 u T ω = 0 := by
    apply continuousLocalIto_eq_zero
    intro t ω
    simp [diffusion]
  have hclock : ∀ᵐ ω ∂P, ∀ T, X T ω 1 = (T : ℝ) := by
    filter_upwards [heq, hX0, ae_all_iff.mpr hz] with ω he h0 hzero
    intro T
    have h := he T 1
    have h01 : X 0 ω 1 = 0 := by simpa [initial] using congrFun h0 1
    have hint : (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (X r.toNNReal ω) 1) =
        (T : ℝ) := by
      simp [drift, integral_const, Real.volume_real_Ioc_of_le T.coe_nonneg]
    rw [h01, hint, Fin.sum_univ_two, hzero 0 T, hzero 1 T] at h
    linarith
  have he := (finite_phase_unclamp a x ell theta B hB ℱ hBa hind X hXa hXc hX0
    (heq.mono fun _ h T _ => h T)).2
  exact ⟨X, hXa, hXc, hX2, hX0, hcap, hclock, he⟩

end Stochastic
end SineBetaPhaseFinite
