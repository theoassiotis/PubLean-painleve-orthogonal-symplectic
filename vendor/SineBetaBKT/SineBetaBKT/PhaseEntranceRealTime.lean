module

public import SineBetaBKT.PhaseEntranceFuture
public import SineBetaBKT.PhaseEntranceReceiving

/-! Real source times and elapsed Brownian times describe the same drift
integral and the same complex left sums on the BKT restart window. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal
open LaguerreGeneral.Internal
open SineBetaBKT.PhaseEntranceFuture SineBetaBKT.PhaseEntranceInputs

namespace SineBetaBKT.PhaseEntranceReceiving

variable {Ω : Type*}

/-- The equispaced real source grid on `[s,t]` with `n+1` subintervals. -/
def absolutePhaseTime (s t : ℝ) (n i : ℕ) : ℝ := s+(i:ℝ)*(t-s)/(n+1)

/-- The real part of the complex sum over the absolute-time grid. -/
def absoluteComplexPhaseLeftSum (W : ℝ → Ω → ℂ) (Y : ℝ → Ω → ℝ) (s t : ℝ)
    (n : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n+1),
    ((Complex.exp (-(Y (absolutePhaseTime s t n i) w:ℂ)*Complex.I)-1)*
      (W (absolutePhaseTime s t n (i+1)) w - W (absolutePhaseTime s t n i) w)).re

/-- The exact Qu–Valkó drift residual after specializing the two parameters. -/
def absolutePhaseResidual (a x : ℝ) (Y : ℝ → Ω → ℝ) (s t : ℝ) (w : Ω) : ℝ :=
  Y t w-Y s w-∫ r in Ioc s t, a*x/2*Real.exp (a*r/2)-a*Real.sin (Y r w)

theorem absolutePhaseTime_eq (s : ℝ) (T : ℝ≥0) (n i : ℕ) :
    absolutePhaseTime s (s+(T:ℝ)) n i = s+(uniformItoTime T n i:ℝ) := by
  simp [absolutePhaseTime, uniformItoTime]

/-- The absolute-time source sum and the elapsed-time sum agree at every mesh
size and at every sample after the origin is moved to `-1`. -/
theorem absoluteComplexPhaseLeftSum_eq (W : ℝ → Ω → ℂ) (phase : ℝ → ℝ → Ω → ℝ)
    (x : ℝ) (T : ℝ≥0) (n : ℕ) :
    absoluteComplexPhaseLeftSum W (phase x) (-1) (-1+(T:ℝ)) n =
      complexPhaseLeftSum (recentered W (-1)) (sourceWindow phase x) T n := by
  funext w
  simp only [absoluteComplexPhaseLeftSum, complexPhaseLeftSum, absolutePhaseTime_eq,
    recentered_sub, sourceWindow]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (uniformItoTime T n i:ℝ)-1 = -1+(uniformItoTime T n i:ℝ) by ring]

/-- The deterministic drift translation is valid on the entire restart
window, with the singleton endpoint conventions of the source integral. -/
theorem absolutePhaseResidual_eq (a x : ℝ) (phase : ℝ → ℝ → Ω → ℝ) (T : ℝ≥0) :
    absolutePhaseResidual a x (phase x) (-1) (-1+(T:ℝ)) =
      windowResidual a x (sourceWindow phase x) T := by
  funext w
  have hT : (0:ℝ) ≤ T := T.coe_nonneg
  have hshift : (-1:ℝ) ≤ -1+(T:ℝ) := le_add_of_nonneg_right hT
  let g (r : ℝ) := a*x/2*Real.exp (a*r/2)-a*Real.sin (phase x r w)
  have hg : (∫ r in Ioc (-1:ℝ) (-1+(T:ℝ)), g r) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), g (r-1) := by
    rw [← intervalIntegral.integral_of_le hshift, ← intervalIntegral.integral_of_le hT]
    simpa only [sub_eq_add_neg, add_comm (-1:ℝ), zero_add] using
      (intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := (T:ℝ)) (f := g) (-1)).symm
  have htrunc : (∫ r in Ioc (0:ℝ) (T:ℝ), g (r-1)) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), a*x/2*Real.exp (a*(r-1)/2) -
        a*Real.sin (sourceWindow phase x r.toNNReal w) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    simp only [g, sourceWindow, Real.coe_toNNReal _ hr.1.le]
  simp only [absolutePhaseResidual, windowResidual, sourceWindow, NNReal.coe_zero, zero_sub]
  rw [show (-1:ℝ)+(T:ℝ) = (T:ℝ)-1 by ring]
  change _ - _ - (∫ r in Ioc (-1:ℝ) ((T:ℝ)-1), g r) = _
  rw [show (T:ℝ)-1 = -1+(T:ℝ) by ring, hg, htrunc]
  rfl

/-- An absolute-time limit along a sequence of meshes is equivalent to the
corresponding elapsed-time limit along the same meshes. -/
theorem tendstoInMeasure_absolute_iff [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} (index : ι → ℕ)
    (a x : ℝ) (W : ℝ → Ω → ℂ) (phase : ℝ → ℝ → Ω → ℝ) (T : ℝ≥0) :
    TendstoInMeasure μ
        (fun i => absoluteComplexPhaseLeftSum W (phase x) (-1) (-1+(T:ℝ)) (index i)) l
        (absolutePhaseResidual a x (phase x) (-1) (-1+(T:ℝ))) ↔
      TendstoInMeasure μ
        (fun i => complexPhaseLeftSum (recentered W (-1)) (sourceWindow phase x) T (index i)) l
        (windowResidual a x (sourceWindow phase x) T) := by
  simp only [absoluteComplexPhaseLeftSum_eq, absolutePhaseResidual_eq]

end SineBetaBKT.PhaseEntranceReceiving
