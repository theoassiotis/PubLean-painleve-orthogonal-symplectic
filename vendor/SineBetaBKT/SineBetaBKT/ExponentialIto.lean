module

public import MatrixBougerol.GeneralContinuousVectorIto
public import MatrixBougerol.ContinuousPredictableL2
public import MatrixBougerol.FiniteLinearItoAssembly
public import MatrixBougerol.ContinuousLocalItoLinearity
public import SineBetaBKT.GaussianItoMoments
public import SineBetaBKT.ExponentialMartingaleTail

/-! Canonical exponential martingales and the dyadic maximal-inequality input
for two bounded continuous Brownian integrands. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SineBetaBKT.ExponentialIto

open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralContinuousVectorIto
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousPredictableL2
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

noncomputable def scalarExp (x : Unit → ℝ) : ℝ := Real.exp (x ())

lemma scalarExp_contDiff : ContDiff ℝ 2 scalarExp :=
  ((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).contDiff).exp

lemma scalarExp_fderiv (x : Unit → ℝ) :
    fderiv ℝ scalarExp x = Real.exp (x ()) • ContinuousLinearMap.proj () := by
  exact (((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)).exp).fderiv

lemma scalarExp_partial (x : Unit → ℝ) : vectorPartial scalarExp () x = scalarExp x := by
  simp [vectorPartial, scalarExp_fderiv, scalarExp]

lemma scalarExp_secondPartial (x : Unit → ℝ) :
    vectorSecondPartial scalarExp () () x = scalarExp x := by
  have hdf : fderiv ℝ scalarExp = fun y => Real.exp (y ()) •
      (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ) := funext scalarExp_fderiv
  unfold vectorSecondPartial
  rw [hdf]
  have hd := ((((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)).exp).smul_const
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)).fderiv
  change ((fderiv ℝ (fun y => Real.exp ((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ) y) •
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) x) (Pi.single () 1)) (Pi.single () 1) = _
  rw [hd]
  simp [scalarExp]


lemma scalarExp_partial_all (i : Unit) (x : Unit → ℝ) :
    vectorPartial scalarExp i x = scalarExp x := by
  cases i
  exact scalarExp_partial x

lemma scalarExp_secondPartial_all (i j : Unit) (x : Unit → ℝ) :
    vectorSecondPartial scalarExp i j x = scalarExp x := by
  cases i
  cases j
  exact scalarExp_secondPartial x

set_option backward.isDefEq.respectTransparency false in


 
theorem exp_martingale_of_compensated_ito_of_memLp
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (U : ℝ≥0 → Ω → ℝ)
    (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hU0 : Integrable (fun ω => Real.exp (U 0 ω)) P)
    (hEnergy : ∀ j T, MemLp (horizonIntegrand
      (fun t ω => Real.exp (U t ω) * K j t ω) T) 2 (volume.prod P))
    (hUI : ∀ T, (fun ω => U T ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), -(1 / 2 : ℝ) * ∑ j, K j r.toNNReal ω ^ 2)
      =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω) :
    Martingale (fun t ω => Real.exp (U t ω)) ℱ P := by
  classical
  let X : ℝ≥0 → Ω → Unit → ℝ := fun t ω _ => U t ω
  let a : ℝ≥0 → Ω → Unit → ℝ := fun t ω _ => -(1 / 2 : ℝ) * ∑ j, K j t ω ^ 2
  let Kv : Unit → α → ℝ≥0 → Ω → ℝ := fun _ => K
  have hXa : StronglyAdapted ℱ X := fun t =>
    (show Continuous (fun x : ℝ => fun _ : Unit => x) from continuous_pi fun _ => continuous_id)
      |>.comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hUc.mono fun _ h => continuous_pi fun _ => h
  have ha (_ : Unit) : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω ()) volume s t := by
    filter_upwards [ae_all_iff.mpr hKc] with ω hω
    intro s t
    exact (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      ((hω j).comp continuous_real_toNNReal).pow 2)).intervalIntegrable s t
  have hXI (_ : Unit) T := hUI T
  have hformula T := continuous_vector_ito_C2_fixedTime B hB ℱ hBa hind hcross hjoint
    X a Kv hXa hXc ha (fun _ => hKa) (fun _ => hKc) hXI
    scalarExp scalarExp_contDiff T
  let F : ℝ≥0 → Ω → ℝ := fun t ω => vectorPartial scalarExp () (X t ω)
  have hFa : StronglyAdapted ℱ F := fun t =>
    (vectorPartial_continuous scalarExp scalarExp_contDiff ()).comp_stronglyMeasurable (hXa t)
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω) :=
    hXc.mono fun _ hc => (vectorPartial_continuous scalarExp scalarExp_contDiff ()).comp hc
  let J := fun j => weightedLocalIto (hB j) ℱ (hBa j) (hind j) F (K j) hFa (hKa j) hFc (hKc j)
  have hJ j : Martingale (J j) ℱ P := by
    apply continuousLocalIto_martingale_of_memLp
    intro T
    simpa only [F, scalarExp_partial, scalarExp, X] using hEnergy j T
  have hsum := MatrixBougerol.FiniteLinearItoAssembly.finite_linear_martingale
    ℱ (fun _ => (1 : ℝ)) J hJ
  have hconst := martingale_const_fun ℱ P
    (Real.continuous_exp.comp_stronglyMeasurable (hUa 0)) hU0
  have hm := hconst.add hsum
  apply hm.congr (fun t => Real.continuous_exp.comp_stronglyMeasurable (hUa t))
  intro T
  filter_upwards [hformula T] with ω hω
  have hcancel : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      scalarExp (X r.toNNReal ω) * (-(1 / 2 : ℝ) * ∑ j, K j r.toNNReal ω ^ 2)) +
      (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
      scalarExp (X r.toNNReal ω) * ∑ j, K j r.toNNReal ω * K j r.toNNReal ω) = 0 := by
    simp only [← pow_two]
    rw [show (fun r : ℝ => scalarExp (X r.toNNReal ω) *
      (-(1 / 2 : ℝ) * ∑ j, K j r.toNNReal ω ^ 2)) =
      fun r => -(1 / 2 : ℝ) * (scalarExp (X r.toNNReal ω) * ∑ j, K j r.toNNReal ω ^ 2) by
        funext r; ring, integral_const_mul]
    ring
  simp only [Finset.univ_unique, Finset.sum_singleton, scalarExp_partial_all,
    scalarExp_secondPartial_all, a, Kv] at hω
  change scalarExp (X T ω) - scalarExp (X 0 ω) =
    (∑ j, J j T ω) + _ + _ at hω
  have hc := hcancel
  change Real.exp (U T ω) - Real.exp (U 0 ω) = _ at hω
  simp only [Pi.add_apply, MatrixBougerol.FiniteLinearItoAssembly.finiteLinearProcess,
    one_mul]
  linarith only [hω, hc]

/-- Deterministic monotone sampling retains a genuine martingale. -/
def sampledFiltration {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    [Preorder ι] [Preorder κ] (ℱ : Filtration ι mΩ) (τ : κ → ι)
    (hτ : Monotone τ) : Filtration κ mΩ :=
  ⟨fun k => ℱ (τ k), fun _ _ h => ℱ.mono (hτ h), fun k => ℱ.le (τ k)⟩

lemma martingale_sample {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    [Preorder ι] [Preorder κ] {P : Measure Ω}
    (ℱ : Filtration ι mΩ) (τ : κ → ι) (hτ : Monotone τ)
    {X : ι → Ω → ℝ} (hX : Martingale X ℱ P) :
    Martingale (fun k => X (τ k)) (sampledFiltration ℱ τ hτ) P :=
  ⟨fun k => hX.1 (τ k), fun i j hij => hX.2 (τ i) (τ j) (hτ hij)⟩

lemma dyadicTime_monotone (n : ℕ) : Monotone (dyadicTime n) := by
  intro i j hij
  exact min_le_min (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)) le_rfl

/-- Exact adapter from true continuous-time exponential martingales to the
previously checked dyadic input. No stochastic calculus is assumed here. -/
theorem hasDyadicExponentialInput_of_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M Q : ℝ → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (hM0 : M 0 =ᵐ[P] fun _ => 0) (hQ0 : Q 0 =ᵐ[P] fun _ => 0)
    (hExp : ∀ lam : ℝ, Martingale
      (fun (t : ℝ≥0) ω => Real.exp (lam * M t ω - lam ^ 2 * Q t ω / 2)) ℱ P) :
    HasDyadicExponentialInput P M Q := by
  intro n lam _hlam
  let τ : ℕ → ℝ≥0 := fun k => (dyadicTime n k).toNNReal
  have hτ : Monotone τ := Real.toNNReal_monotone.comp (dyadicTime_monotone n)
  have ht k : ((τ k : ℝ≥0) : ℝ) = dyadicTime n k :=
    Real.coe_toNNReal _ (dyadicTime_mem n k).1
  have hp := (martingale_sample ℱ τ hτ (hExp lam)).submartingale
  have hn := (martingale_sample ℱ τ hτ (hExp (-lam))).submartingale
  refine ⟨sampledFiltration ℱ τ hτ, sampledFiltration ℱ τ hτ, ?_, ?_, ?_, ?_⟩
  · change Submartingale (fun k ω => Real.exp
      (lam * M (dyadicTime n k) ω - lam ^ 2 * Q (dyadicTime n k) ω / 2)) _ P
    simpa only [ht] using hp
  · change Submartingale (fun k ω => Real.exp
      (lam * (-M (dyadicTime n k) ω) - lam ^ 2 * Q (dyadicTime n k) ω / 2)) _ P
    simpa only [ht, neg_mul, neg_sq, mul_neg] using hn
  · have heq := integral_congr_ae ((hExp lam).2 0 1 bot_le)
    rw [integral_condExp (ℱ.le 0)] at heq
    have hz : (fun ω => Real.exp (lam * M 0 ω - lam ^ 2 * Q 0 ω / 2)) =ᵐ[P] fun _ => 1 := by
      filter_upwards [hM0, hQ0] with ω hm hq
      simp [hm, hq]
    simp only [NNReal.coe_zero, NNReal.coe_one] at heq
    rw [integral_congr_ae hz] at heq
    simpa only [exponentialProcess, dyadicTime_terminal, NNReal.coe_one, integral_const,
      probReal_univ, smul_eq_mul, one_mul] using le_of_eq heq
  · have heq := integral_congr_ae ((hExp (-lam)).2 0 1 bot_le)
    rw [integral_condExp (ℱ.le 0)] at heq
    have hz : (fun ω => Real.exp ((-lam) * M 0 ω - (-lam) ^ 2 * Q 0 ω / 2)) =ᵐ[P] fun _ => 1 := by
      filter_upwards [hM0, hQ0] with ω hm hq
      simp [hm, hq]
    simp only [NNReal.coe_zero, NNReal.coe_one] at heq
    rw [integral_congr_ae hz] at heq
    simpa only [exponentialProcess, dyadicTime_terminal, NNReal.coe_one, integral_const,
      probReal_univ, smul_eq_mul, one_mul, neg_mul, neg_sq, mul_neg] using le_of_eq heq

/-- Scalar linearity of the actual canonical continuous integral. -/
lemma continuousLocalIto_const_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBa hind (fun t ω => c * K t ω)
        (fun t => (hKa t).const_mul c) (hKc.mono fun _ hc => hc.const_mul c) t ω =
      c * continuousLocalIto hB ℱ hBa hind K hKa hKc t ω := by
  have h := MatrixBougerol.ContinuousLocalItoLinearity.continuousLocalIto_finite_linear
      hB ℱ hBa hind (fun _ : Unit => c) (fun _ : Unit => K)
      (fun _ => hKa) (fun _ => hKc)
  have he : MatrixBougerol.FiniteLinearItoAssembly.finiteLinearProcess
      (fun _ : Unit => c) (fun _ : Unit => K) = fun t ω => c * K t ω := by
    funext t ω
    simp only [MatrixBougerol.FiniteLinearItoAssembly.finiteLinearProcess,
      Finset.univ_unique, Finset.sum_singleton]
  simpa only [he, Finset.univ_unique, Finset.sum_singleton] using h

/-- A canonical scalar Itô martingale and its actual bracket integral produce
the compensated exponential martingales. The only extra analytic input is
finite expected energy of the exponential-weighted diffusion. -/
theorem compensatedExponential_martingale_of_canonical_ito_of_memLp
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (M Q : ℝ → Ω → ℝ)
    (hMa : StronglyAdapted ℱ (fun t => M t))
    (hQa : StronglyAdapted ℱ (fun t => Q t))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => M t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => Q t ω))
    (hM0 : M 0 =ᵐ[P] fun _ => 0) (hQ0 : Q 0 =ᵐ[P] fun _ => 0)
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hMI : ∀ T : ℝ≥0, (fun ω => M T ω - M 0 ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω)
    (hQI : ∀ T : ℝ≥0, (fun ω => Q T ω - Q 0 ω) =ᵐ[P] fun ω =>
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ j, K j r.toNNReal ω ^ 2)
    (hEnergy : ∀ (lam : ℝ) j T, MemLp (horizonIntegrand
      (fun t ω => Real.exp (lam * M t ω - lam ^ 2 * Q t ω / 2) *
        (lam * K j t ω)) T) 2 (volume.prod P)) :
    ∀ lam : ℝ, Martingale (fun t : ℝ≥0 => fun ω =>
      Real.exp (lam * M t ω - lam ^ 2 * Q t ω / 2)) ℱ P := by
  classical
  intro lam
  let U : ℝ≥0 → Ω → ℝ := fun t ω => lam * M t ω - lam ^ 2 * Q t ω / 2
  let L : α → ℝ≥0 → Ω → ℝ := fun j t ω => lam * K j t ω
  have hLa j : StronglyAdapted ℱ (L j) := fun t => (hKa j t).const_mul lam
  have hLc j : ∀ᵐ ω ∂P, Continuous (fun t => L j t ω) :=
    (hKc j).mono fun _ hc => hc.const_mul lam
  have hUa : StronglyAdapted ℱ U := by
    intro t
    convert ((hMa t).const_mul lam).sub
      (((hQa t).const_mul (lam ^ 2)).mul_const (2 : ℝ)⁻¹) using 1
    funext ω
    simp only [U, Pi.sub_apply, div_eq_mul_inv]
  refine exp_martingale_of_compensated_ito_of_memLp B hB ℱ hBa hind hcross hjoint U
    hUa
    ((hMc.and hQc).mono fun _ h => (h.1.const_mul lam).sub ((h.2.const_mul (lam ^ 2)).div_const 2))
    L hLa hLc ?_ (hEnergy lam) ?_
  · have hz : (fun ω => Real.exp (U 0 ω)) =ᵐ[P] fun _ => 1 := by
      filter_upwards [hM0, hQ0] with ω hm hq
      simp [U, hm, hq]
    exact (integrable_const (1 : ℝ)).congr hz.symm
  · intro T
    have hlin j := continuousLocalIto_const_mul (hB j) ℱ (hBa j) (hind j)
      (K j) (hKa j) (hKc j) lam
    filter_upwards [hMI T, hQI T, ae_all_iff.mpr hlin] with ω hm hq hi
    have hs : (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (L j) (hLa j) (hLc j) T ω) =
        lam * (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (K j) (hKa j) (hKc j) T ω) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hi j T
    rw [hs]
    have hint : (∫ r in Ioc (0 : ℝ) (T : ℝ), -(1 / 2 : ℝ) * ∑ j, L j r.toNNReal ω ^ 2) =
        -(lam ^ 2 / 2) * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ j, K j r.toNNReal ω ^ 2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro r
      simp only [L, mul_pow, ← Finset.mul_sum]
      ring
    rw [hint, ← hq, ← hm]
    dsimp only [U]
    simp only [NNReal.coe_zero]
    ring

/-- The continuous compensated exponential martingales give the source dyadic input. -/
theorem hasDyadicExponentialInput_of_canonical_ito_of_memLp
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (M Q : ℝ → Ω → ℝ)
    (hMa : StronglyAdapted ℱ (fun t => M t))
    (hQa : StronglyAdapted ℱ (fun t => Q t))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => M t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => Q t ω))
    (hM0 : M 0 =ᵐ[P] fun _ => 0) (hQ0 : Q 0 =ᵐ[P] fun _ => 0)
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hMI : ∀ T : ℝ≥0, (fun ω => M T ω - M 0 ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω)
    (hQI : ∀ T : ℝ≥0, (fun ω => Q T ω - Q 0 ω) =ᵐ[P] fun ω =>
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ j, K j r.toNNReal ω ^ 2)
    (hEnergy : ∀ (lam : ℝ) j T, MemLp (horizonIntegrand
      (fun t ω => Real.exp (lam * M t ω - lam ^ 2 * Q t ω / 2) *
        (lam * K j t ω)) T) 2 (volume.prod P)) :
    HasDyadicExponentialInput P M Q :=
  hasDyadicExponentialInput_of_martingale M Q ℱ hM0 hQ0
    (compensatedExponential_martingale_of_canonical_ito_of_memLp B hB ℱ hBa hind hcross hjoint
      M Q hMa hQa hMc hQc hM0 hQ0 K hKa hKc hMI hQI hEnergy)

/-- Uniform fixed-time second moments on a finite horizon give the joint
horizon L² input for a genuine continuous adapted integrand. -/
theorem horizonIntegrand_memLp_two_of_second_moments
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (h2 : ∀ t, MemLp (K t) 2 P)
    (T : ℝ≥0) (B : ℝ)
    (hMoment : ∀ t ≤ T, (∫ ω, K t ω ^ 2 ∂P) ≤ B) :
    MemLp (horizonIntegrand K T) 2 (volume.prod P) := by
  have hm := horizonIntegrand_aestronglyMeasurable ℱ K hKa h2 hKc T
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (integrable_prod_iff (hm.pow 2)).mpr
  constructor
  · apply Eventually.of_forall
    intro r
    change Integrable (fun ω => horizonIntegrand K T (r, ω) ^ 2) P
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · simpa [horizonIntegrand, itoTimeWindow, hr] using (h2 r.toNNReal).integrable_sq
    · have hz : (fun ω => horizonIntegrand K T (r, ω) ^ 2) = fun _ => (0 : ℝ) := by
        funext ω
        simp [horizonIntegrand, itoTimeWindow, hr]
      rw [hz]
      exact integrable_zero _ _ _
  · have hi : Integrable ((Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => B)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (by simp))
    apply hi.mono' (hm.pow 2).norm.integral_prod_right'
    apply Eventually.of_forall
    intro r
    change ‖∫ ω, ‖horizonIntegrand K T (r, ω) ^ 2‖ ∂P‖ ≤ _
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · have he : (fun ω => ‖horizonIntegrand K T (r, ω) ^ 2‖) =
          fun ω => K r.toNNReal ω ^ 2 := by
        funext ω
        simp [horizonIntegrand, itoTimeWindow, hr, Real.norm_of_nonneg (sq_nonneg _)]
      rw [he, indicator_of_mem hr]
      rw [Real.norm_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
      exact hMoment r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    · have he : (fun ω => ‖horizonIntegrand K T (r, ω) ^ 2‖) = fun _ => (0 : ℝ) := by
        funext ω
        simp [horizonIntegrand, itoTimeWindow, hr]
      simp only [he, integral_zero, norm_zero, indicator_of_notMem hr]
      exact le_rfl

/-- Bounded diffusion and nonnegative bracket reduce the exponential-integrand
horizon L² premise to uniform fixed-time exponential moments of `M` alone. -/
theorem exponential_horizon_memLp_of_moments
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M Q K : ℝ≥0 → Ω → ℝ)
    (hMa : StronglyAdapted ℱ M) (hQa : StronglyAdapted ℱ Q) (hKa : StronglyAdapted ℱ K)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hQ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (C : ℝ≥0) (hK : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (lam : ℝ)
    (hExp : ∀ t, Integrable (fun ω => Real.exp (2 * lam * M t ω)) P)
    (T : ℝ≥0) (D : ℝ)
    (hBound : ∀ t ≤ T, (∫ ω, Real.exp (2 * lam * M t ω) ∂P) ≤ D) :
    MemLp (horizonIntegrand (fun t ω =>
      Real.exp (lam * M t ω - lam ^ 2 * Q t ω / 2) * (lam * K t ω)) T)
      2 (volume.prod P) := by
  let H : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (lam * M t ω - lam ^ 2 * Q t ω / 2) * (lam * K t ω)
  have hHa : StronglyAdapted ℱ H := by
    intro t
    have hu : StronglyMeasurable[ℱ t] (fun ω => lam * M t ω - lam ^ 2 * Q t ω / 2) := by
      convert ((hMa t).const_mul lam).sub
        (((hQa t).const_mul (lam ^ 2)).mul_const (2 : ℝ)⁻¹) using 1
      funext ω
      simp only [Pi.sub_apply, div_eq_mul_inv]
    exact (Real.continuous_exp.comp_stronglyMeasurable hu).mul ((hKa t).const_mul lam)
  have hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) := by
    filter_upwards [hMc, hQc, hKc] with ω hm hq hk
    exact (Real.continuous_exp.comp ((hm.const_mul lam).sub ((hq.const_mul (lam ^ 2)).div_const 2))).mul
      (hk.const_mul lam)
  have hdom : ∀ᵐ ω ∂P, ∀ t,
      H t ω ^ 2 ≤ (lam ^ 2 * (C : ℝ) ^ 2) * Real.exp (2 * lam * M t ω) := by
    filter_upwards [hQ, hK] with ω hq hk
    intro t
    have hsq : K t ω ^ 2 ≤ (C : ℝ) ^ 2 := by
      have hab : |K t ω| ≤ (C : ℝ) := hk t
      nlinarith [sq_abs (K t ω), abs_nonneg (K t ω), C.coe_nonneg]
    have he : Real.exp (lam * M t ω - lam ^ 2 * Q t ω / 2) ^ 2 ≤
        Real.exp (2 * lam * M t ω) := by
      rw [pow_two, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sq_nonneg lam) (hq t)]
    dsimp only [H]
    rw [mul_pow, mul_pow]
    calc
      _ ≤ Real.exp (2 * lam * M t ω) * (lam ^ 2 * (C : ℝ) ^ 2) :=
        mul_le_mul he (mul_le_mul_of_nonneg_left hsq (sq_nonneg lam))
          (mul_nonneg (sq_nonneg lam) (sq_nonneg _)) (Real.exp_nonneg _)
      _ = _ := mul_comm _ _
  have h2 t : MemLp (H t) 2 P := by
    apply (memLp_two_iff_integrable_sq ((hHa t).mono (ℱ.le t)).aestronglyMeasurable).mpr
    apply ((hExp t).const_mul (lam ^ 2 * (C : ℝ) ^ 2)).mono'
      ((((hHa t).mono (ℱ.le t)).aestronglyMeasurable).pow 2)
    filter_upwards [hdom] with ω hω
    change ‖H t ω ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω t
  apply horizonIntegrand_memLp_two_of_second_moments ℱ H hHa hHc h2 T
    (lam ^ 2 * (C : ℝ) ^ 2 * D)
  intro t ht
  calc
    _ ≤ ∫ ω, (lam ^ 2 * (C : ℝ) ^ 2) * Real.exp (2 * lam * M t ω) ∂P :=
      integral_mono_ae (h2 t).integrable_sq ((hExp t).const_mul _)
        (hdom.mono fun _ h => h t)
    _ = (lam ^ 2 * (C : ℝ) ^ 2) * ∫ ω, Real.exp (2 * lam * M t ω) ∂P := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hBound t ht) (by positivity)

/-- For two bounded canonical Brownian drivers, the dyadic exponential input
is a theorem of genuine stochastic calculus and Gaussian moment estimates.
The bracket identity and its nonnegativity remain explicit standard inputs. -/
theorem compensatedExponential_martingale_of_two_canonical_ito
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (M Q : ℝ → Ω → ℝ)
    (hMa : StronglyAdapted ℱ (fun t => M t))
    (hQa : StronglyAdapted ℱ (fun t => Q t))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => M t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => Q t ω))
    (hM0 : M 0 =ᵐ[P] fun _ => 0) (hQ0 : Q 0 =ᵐ[P] fun _ => 0)
    (hQ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Q t ω)
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (C : ℝ≥0) (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C : ℝ))
    (hMI : ∀ T : ℝ≥0, (fun ω => M T ω - M 0 ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω)
    (hQI : ∀ T : ℝ≥0, (fun ω => Q T ω - Q 0 ω) =ᵐ[P] fun ω =>
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ j, K j r.toNNReal ω ^ 2) :
    ∀ lam : ℝ, Martingale (fun t : ℝ≥0 => fun ω =>
      Real.exp (lam * M t ω - lam ^ 2 * Q t ω / 2)) ℱ P := by
  classical
  have hMom (c : ℝ) (t : ℝ≥0) :
      Integrable (fun ω => Real.exp (c * M t ω)) P ∧
      (∫ ω, Real.exp (c * M t ω) ∂P) ≤ Real.exp (2 * c ^ 2 * (C : ℝ) ^ 2 * (t : ℝ)) := by
    let J := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
    have hi j := continuousLocalIto_exponential_moment (hB j) ℱ (hBa j) (hind j)
      (K j) (hKa j) (hKc j) C (hKb j) (2 * c) t
    have hm j : AEStronglyMeasurable (J j t) P :=
      (((continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)).1 t).mono
        (ℱ.le t)).aestronglyMeasurable
    have hsum := exponential_moment_add (J 0 t) (J 1 t) (hm 0) (hm 1) c _ _
      (hi 0).1 (hi 1).1 (hi 0).2 (hi 1).2
    have he : (fun ω => Real.exp (c * M t ω)) =ᵐ[P]
        fun ω => Real.exp (c * (J 0 t ω + J 1 t ω)) := by
      filter_upwards [hMI t, hM0] with ω hmi hm0
      simp only [Fin.sum_univ_two, hm0, sub_zero] at hmi
      rw [hmi]
    refine ⟨hsum.1.congr he.symm, ?_⟩
    rw [integral_congr_ae he]
    convert hsum.2 using 1
    have h : (2 * c) ^ 2 * (C : ℝ) ^ 2 * (t : ℝ) / 2 =
        2 * c ^ 2 * (C : ℝ) ^ 2 * (t : ℝ) := by ring
    rw [h]
    ring
  apply compensatedExponential_martingale_of_canonical_ito_of_memLp B hB ℱ hBa hind hcross hjoint
    M Q hMa hQa hMc hQc hM0 hQ0 K hKa hKc hMI hQI
  intro lam j T
  apply exponential_horizon_memLp_of_moments ℱ (fun t => M t) (fun t => Q t) (K j)
    hMa hQa (hKa j) hMc hQc (hKc j) hQ C (hKb j) lam
    (fun t => (hMom (2 * lam) t).1) T (Real.exp (2 * (2 * lam) ^ 2 * (C : ℝ) ^ 2 * (T : ℝ)))
  intro t ht
  exact (hMom (2 * lam) t).2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)))

/-- Two bounded canonical diffusion coefficients give the source dyadic input. -/
theorem hasDyadicExponentialInput_of_two_canonical_ito
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (M Q : ℝ → Ω → ℝ)
    (hMa : StronglyAdapted ℱ (fun t => M t))
    (hQa : StronglyAdapted ℱ (fun t => Q t))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => M t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => Q t ω))
    (hM0 : M 0 =ᵐ[P] fun _ => 0) (hQ0 : Q 0 =ᵐ[P] fun _ => 0)
    (hQ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Q t ω)
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (C : ℝ≥0) (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C : ℝ))
    (hMI : ∀ T : ℝ≥0, (fun ω => M T ω - M 0 ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω)
    (hQI : ∀ T : ℝ≥0, (fun ω => Q T ω - Q 0 ω) =ᵐ[P] fun ω =>
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ j, K j r.toNNReal ω ^ 2) :
    HasDyadicExponentialInput P M Q :=
  hasDyadicExponentialInput_of_martingale M Q ℱ hM0 hQ0
    (compensatedExponential_martingale_of_two_canonical_ito B hB ℱ hBa hind hcross hjoint
      M Q hMa hQa hMc hQc hM0 hQ0 hQ K hKa hKc C hKb hMI hQI)

end SineBetaBKT.ExponentialIto
