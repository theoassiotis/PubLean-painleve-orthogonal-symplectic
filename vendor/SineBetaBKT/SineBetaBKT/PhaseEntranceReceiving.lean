module

public import SineBetaBKT.PhaseEntranceInputs

/-! Receive the real-tilt Qu–Valkó phase equation in its complex left-sum
form. The receiving residual is identified with the two actual scalar Itô
integrals using uniqueness of the limit in measure on the same basis. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology
open LaguerreGeneral.Internal SineBetaBKT.CappedBrownianShift
open SineBetaBKT.PhaseEntranceInputs SineBetaBKT.PhaseRestartScalarUniqueness
open SineBetaBKT.CanonicalPhaseFamily
open MatrixBougerol.InitiallyKnownItoReversal MatrixBougerol.CanonicalItoLeftSum
open MatrixBougerol.ContinuousPredictableL2

namespace SineBetaBKT.PhaseEntranceReceiving

/-- Conversion from the spectral equation's parameters to `a = β / 2`. -/
theorem phase_drift_specialize (a x u y : ℝ) :
    x * ((2*a)/4) * Real.exp ((2*a)*u/4) - a*Real.sin y =
      a*x/2*Real.exp (a*u/2)-a*Real.sin y := by
  rw [show (2*a)*u/4 = a*u/2 by ring]
  ring

/-- Translating time in the phase equation rescales only the spectral parameter. -/
theorem phase_drift_translate (a x s u y : ℝ) :
    a*x/2*Real.exp (a*(s+u)/2)-a*Real.sin y =
      a*(x*Real.exp (a*s/2))/2*Real.exp (a*u/2)-a*Real.sin y := by
  rw [show a*(s+u)/2 = a*s/2 + a*u/2 by ring, Real.exp_add]
  ring

/-- The sign of the second real driver is positive in the source phase. -/
theorem complex_noise_re (y : ℝ) (z : ℂ) :
    ((Complex.exp (-(y:ℂ)*Complex.I)-1)*z).re =
      (Real.cos y-1)*z.re + Real.sin y*z.im := by
  have hre : (-(y:ℂ)*Complex.I).re = 0 := by simp [Complex.mul_re]
  have him : (-(y:ℂ)*Complex.I).im = -y := by simp [Complex.mul_im]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_re, Complex.exp_im, hre, him, Real.exp_zero, Real.cos_neg, Real.sin_neg,
    one_mul, sub_zero]
  ring

/-- The complex real-tilt drift of the two-sided source specializes to the
BKT drift at `β = 2a`, `δ = a`. -/
theorem complex_phase_drift_specialize (a x u y : ℝ) :
    x*((2*a)/4)*Real.exp ((2*a)*u/4) +
      ((Complex.exp (-(y:ℂ)*Complex.I)-1)*(-(a:ℂ)*Complex.I)).re =
        a*x/2*Real.exp (a*u/2)-a*Real.sin y := by
  rw [complex_noise_re]
  have hRe : (-(a:ℂ)*Complex.I).re = 0 := by simp [Complex.mul_re]
  have hIm : (-(a:ℂ)*Complex.I).im = -a := by simp [Complex.mul_im]
  rw [hRe,hIm,mul_zero,zero_add,show Real.sin y*(-a) = -(a*Real.sin y) by ring,← sub_eq_add_neg]
  exact phase_drift_specialize a x u y

variable {Ω : Type*}

/-- Complex Brownian left sums on the BKT uniform mesh, with the real part
taken as in the source equation. The driver may be an absolute Brownian
level process, since only increments are used. -/
def complexPhaseLeftSum (W : ℝ≥0 → Ω → ℂ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ)
    (w : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n+1),
    ((Complex.exp (-(X (uniformItoTime T n i) w : ℂ)*Complex.I)-1)*
      (W (uniformItoTime T n (i+1)) w - W (uniformItoTime T n i) w)).re

/-- Decompose the complex sums into the two real left sums with the exact
phase diffusion coefficients. -/
theorem complexPhaseLeftSum_eq (W : ℝ≥0 → Ω → ℂ) (X : ℝ≥0 → Ω → ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (w : Ω)
    (hCoord : ∀ t, (W t w).re = B 0 t w ∧ (W t w).im = B 1 t w) :
    complexPhaseLeftSum W X T n w = ∑ j : Fin 2, randomLeftSum (B j)
      (fun t w => restartPhaseNoise j (X t w)) T n w := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [complexPhaseLeftSum, complex_noise_re, Complex.sub_re, Complex.sub_im,
    fun t => (hCoord t).1, fun t => (hCoord t).2,
    Fin.sum_univ_two, randomLeftSum, simpleItoSum, Finset.sum_add_distrib, restartPhaseNoise,
    ite_true, hne, ite_false]

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}
variable (F : CanonicalFutureBasis (P := P) (μ := μ))

/-- The real phase residual at a time measured from source time `-1`. -/
def windowResidual (a x : ℝ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (w : Ω) : ℝ :=
  X T w - X 0 w - ∫ r in Ioc (0:ℝ) (T:ℝ),
    a*x/2*Real.exp (a*(r-1)/2) - a*Real.sin (X r.toNNReal w)

omit [IsProbabilityMeasure P] in
/-- The convergence of the complex left sums identifies the residual with
the two scalar canonical integrals at a fixed terminal time. -/
theorem windowResidual_eq_Ito (a x : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted F.filtration X) (hXc : ∀ᵐ w ∂μ, Continuous (fun t => X t w))
    (W : ℝ≥0 → Ω → ℂ)
    (hW : ∀ᵐ w ∂μ, ∀ t, (W t w).re = F.drivers 0 t w ∧ (W t w).im = F.drivers 1 t w)
    (T : ℝ≥0) (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (hR : TendstoInMeasure μ (fun n => complexPhaseLeftSum W X T (mesh n)) atTop
      (windowResidual a x X T)) :
    windowResidual a x X T =ᵐ[μ] (fun w => ∑ j, scalarSourceIto F.drivers
      (F.isBrownian (hB := hB) (hC := hC)) F.filtration F.adapted F.increment X hXa hXc j T w) := by
  let K (j : Fin 2) := fun t w => restartPhaseNoise j (X t w)
  have hKa (j : Fin 2) : StronglyAdapted F.filtration (K j) := fun t =>
    (continuous_restartPhaseNoise j).comp_stronglyMeasurable (hXa t)
  have hKc (j : Fin 2) : ∀ᵐ w ∂μ, Continuous (fun t => K j t w) :=
    hXc.mono fun _ hw => (continuous_restartPhaseNoise j).comp hw
  have hconv := MatrixBougerol.JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
    (fun j : Fin 2 => randomLeftSum (F.drivers j) (K j) T)
    (fun j => scalarSourceIto F.drivers (F.isBrownian (hB := hB) (hC := hC)) F.filtration
      F.adapted F.increment X hXa hXc j T)
    (fun j _ n => (randomLeftSum_measurable F.filtration (F.adapted j) (K j) (hKa j) T n).aestronglyMeasurable)
    (fun j _ => continuousLocalIto_leftSum_tendstoInMeasure
      (F.isBrownian (hB := hB) (hC := hC) j) F.filtration (F.adapted j) (F.increment j)
        (K j) (hKa j) (hKc j) T)
  refine tendstoInMeasure_ae_unique hR ?_
  refine TendstoInMeasure.congr (fun n => ?_) (ae_eq_refl _) (hconv.comp hmesh)
  filter_upwards [hW] with w hw
  exact (complexPhaseLeftSum_eq W X F.drivers T (mesh n) w hw).symm

omit mΩ in
private theorem continuous_windowResidual (a x : ℝ) (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (hX : Continuous (fun t => X t w)) : Continuous (fun T => windowResidual a x X T w) := by
  let d := fun r : ℝ => a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (X r.toNNReal w)
  have hd : Continuous d := by
    have he := hX.comp continuous_real_toNNReal
    unfold d
    fun_prop
  have hi : Continuous (fun u : ℝ => ∫ r in (0 : ℝ)..u, d r) :=
    continuous_iff_continuousAt.2 fun u => (hd.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  convert (hX.sub (continuous_const (y := X 0 w))).sub (hi.comp NNReal.continuous_coe) using 1
  funext T
  rw [windowResidual, show (fun r : ℝ => a*x/2*Real.exp (a*(r-1)/2)-
    a*Real.sin (X r.toNNReal w)) = d from rfl, ← intervalIntegral.integral_of_le T.coe_nonneg]
  rfl

omit [IsProbabilityMeasure P] in
/-- One full-measure event gives the actual real source equation for the
whole unit window. The complex convergence need only be fixed-time. -/
theorem windowResidual_eq_Ito_all_times (a x : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted F.filtration X) (hXc : ∀ᵐ w ∂μ, Continuous (fun t => X t w))
    (W : ℝ≥0 → Ω → ℂ)
    (hW : ∀ᵐ w ∂μ, ∀ t, (W t w).re = F.drivers 0 t w ∧ (W t w).im = F.drivers 1 t w)
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (hR : ∀ T : ℝ≥0, T ≤ 1 →
      TendstoInMeasure μ (fun n => complexPhaseLeftSum W X T (mesh n)) atTop
        (windowResidual a x X T)) :
    ∀ᵐ w ∂μ, ∀ T : ℝ≥0, T ≤ 1 → windowResidual a x X T w = ∑ j, scalarSourceIto F.drivers
      (F.isBrownian (hB := hB) (hC := hC)) F.filtration F.adapted F.increment X hXa hXc j T w := by
  let J (j : Fin 2) := scalarSourceIto F.drivers (F.isBrownian (hB := hB) (hC := hC))
    F.filtration F.adapted F.increment X hXa hXc j
  have hJ (j : Fin 2) : ∀ᵐ w ∂μ, Continuous (fun t => J j t w) :=
    (continuousLocalIto_spec (F.isBrownian (hB := hB) (hC := hC) j) F.filtration
      (F.adapted j) (F.increment j) _ _ _).2.1
  let d : ℕ → Icc (0 : ℝ≥0) 1 := TopologicalSpace.denseSeq _
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hp : ∀ᵐ w ∂μ, ∀ n, windowResidual a x X (d n) w = ∑ j, J j (d n) w :=
    ae_all_iff.2 fun n => windowResidual_eq_Ito (hB := hB) (hC := hC) F a x X hXa hXc
      W hW (d n) mesh hmesh (hR (d n) (d n).2.2)
  filter_upwards [hp, hXc, ae_all_iff.2 hJ] with w hw hX hJw
  have hleft : Continuous (fun t : Icc (0 : ℝ≥0) 1 => windowResidual a x X t w) :=
    (continuous_windowResidual a x X w hX).comp continuous_subtype_val
  have hright : Continuous (fun t : Icc (0 : ℝ≥0) 1 => ∑ j, J j t w) :=
    continuous_finsetSum _ (fun j _ => (hJw j).comp continuous_subtype_val)
  have he := Continuous.ext_on hd hleft hright (by rintro _ ⟨n,rfl⟩; exact hw n)
  intro T hT
  exact congrFun he ⟨T, bot_le, hT⟩

/-- Receive a continuous two-sided source phase with a complex finite-window
left-sum equation. The law at time zero is the actual image measure. -/
def actualPhaseEntranceOfComplexLeftSums (a : ℝ) (phase : ℝ → ℝ → Ω → ℝ)
    (hm : ∀ x, 0 < x → ∀ u, Measurable (phase x u))
    (hc : ∀ x, 0 < x → ∀ᵐ w ∂μ, Continuous (fun u => phase x u w))
    (he : ∀ᵐ w ∂μ, Tendsto (fun u => phase 1 u w) atBot (𝓝 0))
    (hs : ∀ x, 0 < x → ∀ u, μ.map (phase x u) = μ.map (phase (x*Real.exp (a*u/2)) 0))
    (ha : ∀ x, 0 < x → StronglyAdapted F.filtration (sourceWindow phase x))
    (hi : ∀ x, 0 < x → IndepFun (phase x (-1)) F.path μ)
    (W : ℝ≥0 → Ω → ℂ)
    (hW : ∀ᵐ w ∂μ, ∀ t, (W t w).re = F.drivers 0 t w ∧ (W t w).im = F.drivers 1 t w)
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (hR : ∀ x, 0 < x → ∀ T : ℝ≥0, T ≤ 1 → TendstoInMeasure μ
      (fun n => complexPhaseLeftSum W (sourceWindow phase x) T (mesh n)) atTop
      (windowResidual a x (sourceWindow phase x) T)) :
    ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a (fun x => μ.map (phase x 0)) where
  phase := phase
  measurable_phase := hm
  continuous_phase := hc
  entrance := he
  scale_law := hs
  future := F
  adapted_window := ha
  initial_independent_future := hi
  equation x hx := windowResidual_eq_Ito_all_times (hB := hB) (hC := hC) F a x
    (sourceWindow phase x) (ha x hx) (sourceWindow_continuous phase x (hc x hx)) W hW mesh hmesh (hR x hx)

end SineBetaBKT.PhaseEntranceReceiving
