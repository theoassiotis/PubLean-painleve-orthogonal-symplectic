module

public import SineBetaBKT.PhaseFinite
public import SineBetaBKT.ItoDirectionShift

/-! Finite-horizon covariance of the actual source phase integral equation
under a supplied nonsingular Cameron–Martin translation. Driver `0` is the
first real driver, whose phase coefficient is `cos θ - 1`. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaBKT.ItoDirectionShift

namespace SineBetaPhaseFinite

lemma drift_add_direction (a x ell lambda : ℝ) (z : State) (i : Fin 2) :
    drift a x (ell + lambda) z i = drift a x ell z i + lambda * diffusion z i 0 := by
  by_cases hi : i = 0
  · simp only [drift, diffusion, hi, ↓reduceIte]
    ring
  · simp [drift, diffusion, hi]

lemma integral_drift_add_direction (a x ell lambda : ℝ)
    (z : ℝ≥0 → State) (hz : Continuous z) (T : ℝ≥0) (i : Fin 2) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x (ell + lambda) (z r.toNNReal) i) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (z r.toNNReal) i) +
      lambda * ∫ r in Ioc (0 : ℝ) (T : ℝ), diffusion (z r.toNNReal) i 0 := by
  have hb : IntegrableOn (fun r : ℝ => drift a x ell (z r.toNNReal) i)
      (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((((lipschitz_drift a x ell i).continuous.comp hz).comp
        continuous_real_toNNReal).intervalIntegrable 0 T)
  have hs : IntegrableOn (fun r : ℝ => lambda * diffusion (z r.toNNReal) i 0)
      (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((((lipschitz_diffusion i 0).continuous.comp hz).comp
        continuous_real_toNNReal).const_mul lambda).intervalIntegrable 0 T)
  simp only [drift_add_direction]
  rw [integral_add hb hs, integral_const_mul]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Translation of only the first real Brownian driver by `lambda*t` changes
`ell` to `ell+lambda` on `0 ≤ t ≤ 1`. This is a theorem about the actual
canonical local Itô equation. The same-space shift, its nonsingularity and
preservation of adaptedness are stated explicitly; no physical path-space
transport or identification with a separately chosen solution is asserted. -/
theorem finite_phase_direction_covariance (a x ell lambda theta : ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (tau : Ω → Ω) (htau : QuasiMeasurePreserving tau P P)
    (hshift0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 →
      B 0 t (tau ω) = B 0 t ω + lambda * (t : ℝ))
    (hshift1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → B 1 t (tau ω) = B 1 t ω)
    (X : ℝ≥0 → Ω → State) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX0 : X 0 =ᵐ[P] fun _ => initial theta)
    (hXeq : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 → ∀ i,
      X T ω i - X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (X r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind X hXa hXc i u T ω)
    (hXta : StronglyAdapted ℱ (fun t ω => X t (tau ω))) :
    ((fun ω => X 0 (tau ω)) =ᵐ[P] fun _ => initial theta) ∧
    (∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 → ∀ i,
      X T (tau ω) i - X 0 (tau ω) i -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          drift a x (ell + lambda) (X r.toNNReal (tau ω)) i) =
        ∑ u, phaseIto B hB ℱ hBa hind (fun t ω => X t (tau ω))
          hXta (htau.ae hXc) i u T ω) := by
  constructor
  · exact htau.ae hX0
  let Y := fun t ω => X t (tau ω)
  have hnoise (i u : Fin 2) : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
      phaseIto B hB ℱ hBa hind X hXa hXc i u T (tau ω) =
        phaseIto B hB ℱ hBa hind Y hXta (htau.ae hXc) i u T ω +
          (if u = 0 then lambda else 0) *
            ∫ r in Ioc (0 : ℝ) (T : ℝ), diffusion (Y r.toNNReal ω) i u := by
    have hshift : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 →
        B u t (tau ω) = B u t ω + (if u = 0 then lambda else 0) * (t : ℝ) := by
      fin_cases u
      · exact hshift0
      · simpa using hshift1
    exact continuousLocalIto_comp_directionShift (hB u) ℱ (hBa u) (hind u)
      1 tau htau _ hshift (fun t ω => diffusion (X t ω) i u)
      (fun t => (lipschitz_diffusion i u).continuous.comp_stronglyMeasurable (hXa t))
      (hXc.mono fun _ h => (lipschitz_diffusion i u).continuous.comp h)
      (fun t => (lipschitz_diffusion i u).continuous.comp_stronglyMeasurable (hXta t))
  filter_upwards [htau.ae hXeq, htau.ae hXc,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hnoise i)] with ω he hc hn
  intro T hT i
  have h := he T hT i
  have hint := integral_drift_add_direction a x ell lambda (fun t => Y t ω) hc T i
  rw [Fin.sum_univ_two, hn i 0 T hT, hn i 1 T hT] at h
  norm_num only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero] at h
  rw [Fin.sum_univ_two]
  change X T (tau ω) i - X 0 (tau ω) i - _ = _
  change (∫ r in Ioc (0 : ℝ) (T : ℝ),
    drift a x (ell + lambda) (X r.toNNReal (tau ω)) i) = _ at hint
  rw [hint]
  dsimp only [Y] at h ⊢
  linarith only [h]

end SineBetaPhaseFinite
