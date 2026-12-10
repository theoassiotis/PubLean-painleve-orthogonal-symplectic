module

public import SineBetaBKT.PhaseRestartLawTransfer

/-! Scalar uniqueness estimates for differences of random-initial-angle
solutions. Only the difference starts in L2; no moment of the common initial
angle is assumed. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.VariationalMomentEstimate SineBetaBKT.VariationalFourthMoment
open SineBetaBKT.ExponentialIto

namespace SineBetaBKT.PhaseRestartScalarUniqueness
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A zero-initial scalar residual with bounded coefficients and homogeneous
linear growth vanishes on the horizon. The moment cap is produced internally
from the bounded drift and noises. -/
theorem zero_residual_of_bounded_linear_growth
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w - B j s w) (borel ℝ)) (ℱ s) P)
    (Z D : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z) (hDa : StronglyAdapted ℱ D)
    (hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w))
    (hDc : ∀ᵐ w ∂P, Continuous (fun t => D t w))
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ w ∂P, Continuous (fun t => K j t w))
    (hZ0 : Z 0 =ᵐ[P] 0)
    (heq : ∀ᵐ w ∂P, ∀ t, Z t w-Z 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal w) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t w)
    (Cd Ck : ℝ≥0) (hDb : ∀ᵐ w ∂P, ∀ t, ‖D t w‖ ≤ Cd)
    (hKb : ∀ j, ∀ᵐ w ∂P, ∀ t, ‖K j t w‖ ≤ Ck)
    (T : ℝ≥0) (L : ℝ) (_hL : 0 ≤ L)
    (hDL : ∀ᵐ w ∂P, ∀ t, t ≤ T → ‖D t w‖ ≤ L*‖Z t w‖)
    (hKL : ∀ j, ∀ᵐ w ∂P, ∀ t, t ≤ T → ‖K j t w‖ ≤ L*‖Z t w‖) :
    ∀ᵐ w ∂P, ∀ t, t ≤ T → Z t w = 0 := by
  have hDh t := bounded_horizon_energy ℱ D hDa hDc Cd t hDb
  have hKh j t := bounded_horizon_energy ℱ (K j) (hKa j) (hKc j) Ck t (hKb j)
  have hZ02 : MemLp (Z 0) 2 P := MemLp.zero.ae_eq hZ0.symm
  have hz0 : (∫ w, Z 0 w^2 ∂P) = 0 := by
    have he : (fun w => Z 0 w^2) =ᵐ[P] (fun _ => (0 : ℝ)) := hZ0.mono fun w hw => by
      change Z 0 w = 0 at hw
      change Z 0 w^2 = 0
      rw [hw]
      norm_num
    rw [integral_congr_ae he, integral_zero]
  have hm t := scalar_residual_second_moment B hB ℱ hBa hind Z D hDa hDc
    K hKa hKc (fun s => (hDh s).1) (fun j s => (hKh j s).1) hZ02 heq t
  let A : ℝ := 4*(Cd : ℝ)^2*(T : ℝ)^2+8*(Ck : ℝ)^2*T
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcap t (ht : t ≤ T) : (∫ w, Z t w^2 ∂P) ≤ A := by
    have h := (hm t).2
    rw [hz0, Fin.sum_univ_two] at h
    have hd := (hDh t).2
    have hk0 := (hKh 0 t).2
    have hk1 := (hKh 1 t).2
    change (∫ z, horizonIntegrand D t z^2 ∂volume.prod P) ≤ _ at hd
    have hdt : horizonEnergy (P := P) D t ≤ (Cd : ℝ)^2*t := hd
    have hkt0 : horizonEnergy (P := P) (K 0) t ≤ (Ck : ℝ)^2*t := hk0
    have hkt1 : horizonEnergy (P := P) (K 1) t ≤ (Ck : ℝ)^2*t := hk1
    calc
      _ ≤ 4*(t : ℝ)*((Cd : ℝ)^2*t)+8*(Ck : ℝ)^2*t := by
        nlinarith only [h, hdt, hkt0, hkt1, t.coe_nonneg]
      _ = 4*(Cd : ℝ)^2*(t : ℝ)^2+8*(Ck : ℝ)^2*t := by ring
      _ ≤ A := by dsimp [A]; gcongr
  have hZh s (hs : s ≤ T) : MemLp (horizonIntegrand Z s) 2 (volume.prod P) :=
    horizonIntegrand_memLp_two_of_second_moments ℱ Z hZa hZc (fun t => (hm t).1) s A
      (fun t ht => hcap t (ht.trans hs))
  have hsec (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, MemLp (H t) 2 P)
      (hHL : ∀ᵐ w ∂P, ∀ t, t ≤ T → ‖H t w‖ ≤ L*‖Z t w‖) (t : ℝ≥0) (ht : t ≤ T) :
      (∫ w, H t w^2 ∂P) ≤ L^2*(∫ w, Z t w^2 ∂P) := by
    have hs : ∀ᵐ w ∂P, H t w^2 ≤ L^2*Z t w^2 := hHL.mono fun w hw => by
      simpa only [Real.norm_eq_abs, mul_pow, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (hw t ht) 2
    have hi := integral_mono_ae (hH t).integrable_sq ((hm t).1.integrable_sq.const_mul (L^2)) hs
    rwa [integral_const_mul] at hi
  have hED s (hs : s ≤ T) : horizonEnergy (P := P) D s ≤
      (2*L^2)*horizonEnergy (P := P) Z s+0 := by
    have hh := horizonEnergy_le_of_section_bound D Z s (hDh s).1 (hZh s hs) (L^2) 0
      (fun t ht => by
        have hu := hsec D (boundedAdapted_memLp_two ℱ D hDa Cd hDb) hDL t (ht.trans hs)
        simpa using hu)
    have hp := mul_nonneg (sq_nonneg L) (horizonEnergy_nonneg (P := P) Z s)
    nlinarith only [hh, hp]
  have hEK s (hs : s ≤ T) : (∑ j, horizonEnergy (P := P) (K j) s) ≤
      (2*L^2)*horizonEnergy (P := P) Z s+0 := by
    have hh j := horizonEnergy_le_of_section_bound (K j) Z s (hKh j s).1 (hZh s hs) (L^2) 0
      (fun t ht => by
        have hu := hsec (K j) (boundedAdapted_memLp_two ℱ (K j) (hKa j) Ck (hKb j)) (hKL j) t (ht.trans hs)
        simpa using hu)
    rw [Fin.sum_univ_two]
    nlinarith only [hh 0, hh 1]
  obtain ⟨S, _, _, hSi, hSE, hmax⟩ := scalar_linear_energy_maximum_L2 B hB ℱ hBa hind
    Z D hZa hDa hDc K hKa hKc (fun s => (hDh s).1) (fun j s => (hKh j s).1) hZ02 heq
    hZc T (2*L^2) 0 0 A (by positivity) le_rfl le_rfl hA hcap hED hEK
  rw [hz0] at hSE
  have hzero : (∫ w, S w^2 ∂P) = 0 := le_antisymm (by simpa using hSE)
    (integral_nonneg fun _ => sq_nonneg _)
  have hSzero := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg (S w)) hSi).1 hzero
  filter_upwards [hmax, hSzero] with w hw hS
  intro t ht
  apply norm_eq_zero.1
  apply le_antisymm _ (norm_nonneg _)
  simpa only [sq_eq_zero_iff.1 hS] using hw t ht

/-- The same zero-difference conclusion needs the supplied residual equation
only on the finite horizon. Its canonical residual supplies a global extension
internally, so no moments of the supplied process are assumed. -/
theorem zero_residual_on_horizon_of_bounded_linear_growth
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w - B j s w) (borel ℝ)) (ℱ s) P)
    (U D : ℝ≥0 → Ω → ℝ) (hDa : StronglyAdapted ℱ D)
    (hDc : ∀ᵐ w ∂P, Continuous (fun t => D t w))
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ w ∂P, Continuous (fun t => K j t w))
    (hU0 : U 0 =ᵐ[P] 0) (T : ℝ≥0)
    (heq : ∀ᵐ w ∂P, ∀ t, t ≤ T → U t w-U 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal w) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t w)
    (Cd Ck : ℝ≥0) (hDb : ∀ᵐ w ∂P, ∀ t, ‖D t w‖ ≤ Cd)
    (hKb : ∀ j, ∀ᵐ w ∂P, ∀ t, ‖K j t w‖ ≤ Ck)
    (L : ℝ) (hL : 0 ≤ L)
    (hDL : ∀ᵐ w ∂P, ∀ t, t ≤ T → ‖D t w‖ ≤ L*‖U t w‖)
    (hKL : ∀ j, ∀ᵐ w ∂P, ∀ t, t ≤ T → ‖K j t w‖ ≤ L*‖U t w‖) :
    ∀ᵐ w ∂P, ∀ t, t ≤ T → U t w = 0 := by
  let I := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hIa j : StronglyAdapted ℱ (I j) := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) _ (hKa j) (hKc j)).1
  have hIc j : ∀ᵐ w ∂P, Continuous (fun t => I j t w) :=
    (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) _ (hKa j) (hKc j)).2.1
  let V : ℝ≥0 → Ω → ℝ := fun t w => adaptedTimePrimitive D t w+I 0 t w+I 1 t w
  have hVa : StronglyAdapted ℱ V := fun t =>
    (((adaptedTimePrimitive_stronglyAdapted ℱ D hDa) t).add (hIa 0 t)).add (hIa 1 t)
  have hVc : ∀ᵐ w ∂P, Continuous (fun t => V t w) := by
    filter_upwards [(adaptedTimePrimitive_spec P D hDc).2, hIc 0, hIc 1] with w ha h0 h1
    exact (ha.add h0).add h1
  have hV0 : V 0 =ᵐ[P] 0 := by
    filter_upwards [continuousLocalIto_zero_time (hB 0) ℱ (hBa 0) (hind 0) _ (hKa 0) (hKc 0),
      continuousLocalIto_zero_time (hB 1) ℱ (hBa 1) (hind 1) _ (hKa 1) (hKc 1)] with w h0 h1
    change adaptedTimePrimitive D 0 w + I 0 0 w + I 1 0 w = 0
    change I 0 0 w = 0 at h0
    change I 1 0 w = 0 at h1
    rw [congrFun (adaptedTimePrimitive_zero D) w]
    change 0 + I 0 0 w + I 1 0 w = 0
    rw [h0, h1]
    norm_num
  have heqV : ∀ᵐ w ∂P, ∀ t, V t w-V 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal w) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t w := by
    filter_upwards [(adaptedTimePrimitive_spec P D hDc).1, hV0] with w ha h0
    intro t
    change V 0 w = 0 at h0
    rw [h0, Fin.sum_univ_two]
    change adaptedTimePrimitive D t w+I 0 t w+I 1 t w-0-_ = I 0 t w+I 1 t w
    rw [ha t]
    ring
  have hVU : ∀ᵐ w ∂P, ∀ t, t ≤ T → V t w = U t w := by
    filter_upwards [heq, hU0, (adaptedTimePrimitive_spec P D hDc).1] with w hu h0 ha
    intro t ht
    change U 0 w = 0 at h0
    have hh := hu t ht
    rw [h0, Fin.sum_univ_two] at hh
    change adaptedTimePrimitive D t w+I 0 t w+I 1 t w = U t w
    rw [ha t]
    linarith
  have hDVL : ∀ᵐ w ∂P, ∀ t, t ≤ T → ‖D t w‖ ≤ L*‖V t w‖ := by
    filter_upwards [hDL, hVU] with w hd hv
    intro t ht
    rw [hv t ht]
    exact hd t ht
  have hKVL j : ∀ᵐ w ∂P, ∀ t, t ≤ T → ‖K j t w‖ ≤ L*‖V t w‖ := by
    filter_upwards [hKL j, hVU] with w hk hv
    intro t ht
    rw [hv t ht]
    exact hk t ht
  have hzero := zero_residual_of_bounded_linear_growth B hB ℱ hBa hind V D hVa hDa hVc hDc
    K hKa hKc hV0 heqV Cd Ck hDb hKb T L hL hDVL hKVL
  filter_upwards [hzero, hVU] with w hz hv
  intro t ht
  rw [← hv t ht]
  exact hz t ht

open SineBetaBKT.CanonicalPhaseFamily

def scalarPhaseDrift (a ell : ℝ) (f : ℝ≥0 → ℝ) (t : ℝ≥0) (y : ℝ) : ℝ :=
  f t-a*Real.sin y+ell*(Real.cos y-1)

def scalarSourceIto
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w-B j s w) (borel ℝ)) (ℱ s) P)
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w)) (j : Fin 2) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (fun t w => restartPhaseNoise j (X t w))
    (fun t => (continuous_restartPhaseNoise j).comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hc => (continuous_restartPhaseNoise j).comp hc)

lemma restartPhaseNoise_norm_le (j : Fin 2) (y : ℝ) : ‖restartPhaseNoise j y‖ ≤ 2 := by
  unfold restartPhaseNoise
  split_ifs
  · exact (norm_sub_le _ _).trans (by
      rw [norm_one, Real.norm_eq_abs]
      linarith [Real.abs_cos_le_one y])
  · rw [Real.norm_eq_abs]
    linarith [Real.abs_sin_le_one y]

lemma restartPhaseNoise_sub_norm_le (j : Fin 2) (u v : ℝ) :
    ‖restartPhaseNoise j u-restartPhaseNoise j v‖ ≤ ‖u-v‖ := by
  unfold restartPhaseNoise
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    rw [show (Real.cos u-1)-(Real.cos v-1) = Real.cos u-Real.cos v by ring]
    exact_mod_cast Real.abs_cos_sub_cos_le u v
  · simp only [hj, ↓reduceIte]
    exact_mod_cast Real.abs_sin_sub_sin_le u v

/-- Pathwise uniqueness for scalar finite-window source solutions with the
same arbitrary random initial value. No initial-value or solution moment is
assumed; the bounded difference residual supplies all needed L2 inputs. -/
theorem scalar_source_pathwise_unique
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w-B j s w) (borel ℝ)) (ℱ s) P)
    (a ell : ℝ) (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (X Y : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (hinit : X 0 =ᵐ[P] Y 0) (T : ℝ≥0)
    (hXeq : ∀ᵐ w ∂P, ∀ t, t ≤ T → X t w-X 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarPhaseDrift a ell f r.toNNReal (X r.toNNReal w)) =
      ∑ j, scalarSourceIto B hB ℱ hBa hind X hXa hXc j t w)
    (hYeq : ∀ᵐ w ∂P, ∀ t, t ≤ T → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarPhaseDrift a ell f r.toNNReal (Y r.toNNReal w)) =
      ∑ j, scalarSourceIto B hB ℱ hBa hind Y hYa hYc j t w) :
    ∀ᵐ w ∂P, ∀ t, t ≤ T → X t w = Y t w := by
  let U := fun t w => X t w-Y t w
  let D := fun t w => (-a)*(Real.sin (X t w)-Real.sin (Y t w))+
    ell*(Real.cos (X t w)-Real.cos (Y t w))
  let K := fun j t w => restartPhaseNoise j (X t w)-restartPhaseNoise j (Y t w)
  have hDa : StronglyAdapted ℱ D := fun t =>
    (((Real.continuous_sin.comp_stronglyMeasurable (hXa t)).sub
      (Real.continuous_sin.comp_stronglyMeasurable (hYa t))).const_mul (-a)).add
      (((Real.continuous_cos.comp_stronglyMeasurable (hXa t)).sub
        (Real.continuous_cos.comp_stronglyMeasurable (hYa t))).const_mul ell)
  have hDc : ∀ᵐ w ∂P, Continuous (fun t => D t w) := by
    filter_upwards [hXc, hYc] with w hx hy
    exact (((Real.continuous_sin.comp hx).sub (Real.continuous_sin.comp hy)).const_mul (-a)).add
      (((Real.continuous_cos.comp hx).sub (Real.continuous_cos.comp hy)).const_mul ell)
  have hKa j : StronglyAdapted ℱ (K j) := fun t =>
    ((continuous_restartPhaseNoise j).comp_stronglyMeasurable (hXa t)).sub
      ((continuous_restartPhaseNoise j).comp_stronglyMeasurable (hYa t))
  have hKc j : ∀ᵐ w ∂P, Continuous (fun t => K j t w) :=
    (hXc.and hYc).mono fun _ h => ((continuous_restartPhaseNoise j).comp h.1).sub
      ((continuous_restartPhaseNoise j).comp h.2)
  have hU0 : U 0 =ᵐ[P] 0 := hinit.mono fun w hw => sub_eq_zero.2 hw
  have hsub j := MatrixBougerol.FiniteDriverDifferenceEnergy.continuousLocalIto_sub (hB j) ℱ (hBa j) (hind j)
    (fun t w => restartPhaseNoise j (X t w)) (fun t w => restartPhaseNoise j (Y t w))
    (fun t => (continuous_restartPhaseNoise j).comp_stronglyMeasurable (hXa t))
    (fun t => (continuous_restartPhaseNoise j).comp_stronglyMeasurable (hYa t))
    (hXc.mono fun _ h => (continuous_restartPhaseNoise j).comp h)
    (hYc.mono fun _ h => (continuous_restartPhaseNoise j).comp h)
  have heq : ∀ᵐ w ∂P, ∀ t, t ≤ T → U t w-U 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal w) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t w := by
    filter_upwards [hXeq, hYeq, hXc, hYc, ae_all_iff.2 hsub] with w hx hy hxc hyc hs
    intro t ht
    have hiX : IntegrableOn (fun r : ℝ => scalarPhaseDrift a ell f r.toNNReal (X r.toNNReal w)) (Ioc 0 (t : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1
        (((hf.sub ((Real.continuous_sin.comp hxc).const_mul a)).add
          (((Real.continuous_cos.comp hxc).sub continuous_const).const_mul ell)).comp
          continuous_real_toNNReal |>.intervalIntegrable 0 t)
    have hiY : IntegrableOn (fun r : ℝ => scalarPhaseDrift a ell f r.toNNReal (Y r.toNNReal w)) (Ioc 0 (t : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1
        (((hf.sub ((Real.continuous_sin.comp hyc).const_mul a)).add
          (((Real.continuous_cos.comp hyc).sub continuous_const).const_mul ell)).comp
          continuous_real_toNNReal |>.intervalIntegrable 0 t)
    have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal w) =
        (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarPhaseDrift a ell f r.toNNReal (X r.toNNReal w))-
        (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarPhaseDrift a ell f r.toNNReal (Y r.toNNReal w)) := by
      rw [← integral_sub hiX hiY]
      apply integral_congr_ae
      apply ae_of_all
      intro r
      dsimp [D, scalarPhaseDrift]
      ring
    have hsum : (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t w) =
        (∑ j, scalarSourceIto B hB ℱ hBa hind X hXa hXc j t w)-
        (∑ j, scalarSourceIto B hB ℱ hBa hind Y hYa hYc j t w) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => hs j t
    rw [hd, hsum]
    have hx' := hx t ht
    have hy' := hy t ht
    dsimp only [U]
    linarith
  let Cd : ℝ≥0 := ⟨2*(|a|+|ell|), by positivity⟩
  have hDb : ∀ᵐ w ∂P, ∀ t, ‖D t w‖ ≤ (Cd : ℝ) := by
    apply ae_of_all
    intro w t
    have hs : ‖Real.sin (X t w)-Real.sin (Y t w)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        simp only [Real.norm_eq_abs]
        linarith [Real.abs_sin_le_one (X t w), Real.abs_sin_le_one (Y t w)])
    have hc : ‖Real.cos (X t w)-Real.cos (Y t w)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        simp only [Real.norm_eq_abs]
        linarith [Real.abs_cos_le_one (X t w), Real.abs_cos_le_one (Y t w)])
    change ‖(-a)*(Real.sin (X t w)-Real.sin (Y t w))+ell*(Real.cos (X t w)-Real.cos (Y t w))‖ ≤ 2*(|a|+|ell|)
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_neg, Real.norm_eq_abs a, Real.norm_eq_abs ell]
    nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg a), mul_le_mul_of_nonneg_left hc (abs_nonneg ell)]
  have hKb j : ∀ᵐ w ∂P, ∀ t, ‖K j t w‖ ≤ ((4 : ℝ≥0) : ℝ) := by
    apply ae_of_all
    intro w t
    change ‖restartPhaseNoise j (X t w)-restartPhaseNoise j (Y t w)‖ ≤ (4 : ℝ)
    exact (norm_sub_le _ _).trans (by linarith [restartPhaseNoise_norm_le j (X t w), restartPhaseNoise_norm_le j (Y t w)])
  let L := |a|+|ell|+1
  have hDL : ∀ᵐ w ∂P, ∀ t, t ≤ T → ‖D t w‖ ≤ L*‖U t w‖ := by
    apply ae_of_all
    intro w t _
    have hs : ‖Real.sin (X t w)-Real.sin (Y t w)‖ ≤ ‖U t w‖ := Real.abs_sin_sub_sin_le _ _
    have hc : ‖Real.cos (X t w)-Real.cos (Y t w)‖ ≤ ‖U t w‖ := Real.abs_cos_sub_cos_le _ _
    change ‖(-a)*(Real.sin (X t w)-Real.sin (Y t w))+ell*(Real.cos (X t w)-Real.cos (Y t w))‖ ≤ (|a|+|ell|+1)*‖U t w‖
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_neg, Real.norm_eq_abs a, Real.norm_eq_abs ell]
    nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg a), mul_le_mul_of_nonneg_left hc (abs_nonneg ell), norm_nonneg (U t w)]
  have hKL j : ∀ᵐ w ∂P, ∀ t, t ≤ T → ‖K j t w‖ ≤ L*‖U t w‖ := by
    apply ae_of_all
    intro w t _
    change ‖restartPhaseNoise j (X t w)-restartPhaseNoise j (Y t w)‖ ≤ (|a|+|ell|+1)*‖X t w-Y t w‖
    exact (restartPhaseNoise_sub_norm_le j (X t w) (Y t w)).trans (by
      nlinarith [abs_nonneg a, abs_nonneg ell, norm_nonneg (X t w-Y t w)])
  have hz := zero_residual_on_horizon_of_bounded_linear_growth B hB ℱ hBa hind U D hDa hDc
    K hKa hKc hU0 T heq Cd 4 hDb hKb L (by dsimp [L]; positivity) hDL hKL
  filter_upwards [hz] with w hw
  intro t ht
  exact sub_eq_zero.1 (hw t ht)

end SineBetaBKT.PhaseRestartScalarUniqueness

namespace SineBetaBKT.CanonicalPhaseFamily
open PhaseRestartProductEquation PhaseRestartLawTransfer PhaseRestartScalarUniqueness
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (η : Measure ℝ) [IsProbabilityMeasure η]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
variable (φ : Ω → ℝ × ContinuousPairPath) (hφ : MeasurePreserving φ Q (η.prod P))
variable (𝒢 : Filtration ℝ≥0 mΩ)
variable (hprefix : PrefixMeasurable (productPrefixFiltration (A := ℝ) continuousPathFiltration) 𝒢 φ)
variable (hind : ∀ (j : Fin 2) s t, s ≤ t → Indep
  (MeasurableSpace.comap (fun w => continuousDrivers j t (φ w).2 - continuousDrivers j s (φ w).2) (borel ℝ)) (𝒢 s) Q)

def futureRestartDrivers (j : Fin 2) (t : ℝ≥0) (w : Ω) : ℝ := continuousDrivers j t (φ w).2

include hφ hB hC in
omit [IsProbabilityMeasure Q] in
theorem futureRestartDrivers_isBrownian (j : Fin 2) : IsBrownianReal (futureRestartDrivers φ j) Q :=
  brownian_comp_measurePreserving _
    (secondDriver_isBrownian (η := η) _ (continuousDrivers_isBrownian P hB hC j)) hφ

include hprefix in
theorem futureRestartDrivers_stronglyAdapted (j : Fin 2) : StronglyAdapted 𝒢 (futureRestartDrivers φ j) :=
  stronglyAdapted_comp_prefixMeasurable _ 𝒢 hprefix _
    (secondDriver_stronglyAdapted _ _ (continuousDrivers_stronglyAdapted j))

def futureRestartCappedPhase (ell : ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  restartProductPhase families ell t (φ w)

include hprefix in
theorem futureRestartCappedPhase_stronglyAdapted (ell : ℝ) :
    StronglyAdapted 𝒢 (futureRestartCappedPhase families φ ell) :=
  stronglyAdapted_comp_prefixMeasurable _ 𝒢 hprefix _ (restartProductPhase_stronglyAdapted families ell)

include hφ in
omit [IsProbabilityMeasure Q] in
theorem futureRestartCappedPhase_continuous (ell : ℝ) :
    ∀ᵐ w ∂Q, Continuous (fun t => futureRestartCappedPhase families φ ell t w) :=
  hφ.quasiMeasurePreserving.ae (restartProductPhase_continuous families η ell)

def restartScalarForcing (a x : ℝ) (t : ℝ≥0) : ℝ := a*x/2*Real.exp (a*((t : ℝ)-1)/2)

theorem continuous_restartScalarForcing (a x : ℝ) : Continuous (restartScalarForcing a x) := by
  unfold restartScalarForcing
  fun_prop

local notation "b" => futureRestartDrivers_isBrownian (hB := hB) (hC := hC) η φ hφ
local notation "ba" => futureRestartDrivers_stronglyAdapted φ 𝒢 hprefix
local notation "X" => futureRestartCappedPhase families φ
local notation "Xa" => futureRestartCappedPhase_stronglyAdapted families φ 𝒢 hprefix
local notation "Xc" => futureRestartCappedPhase_continuous families η φ hφ

include hφ hprefix hind in
theorem futureRestartCappedPhase_source_equation (ell : ℝ) :
    ∀ᵐ w ∂Q, ∀ t : ℝ≥0, t ≤ 1 → X ell t w-X ell 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarPhaseDrift a ell (restartScalarForcing a x) r.toNNReal (X ell r.toNNReal w)) =
      ∑ j, scalarSourceIto (futureRestartDrivers φ) b 𝒢 ba hind (X ell) (Xa ell) (Xc ell) j t w := by
  filter_upwards [futureRestartPhase_source_equation_all_times families η φ hφ 𝒢 hprefix hind ell,
    futureRestartPhase_initial families η φ hφ ell] with w he h0
  intro t ht
  have hx (s : ℝ≥0) (hs : s ≤ 1) : X ell s w = futureRestartPhase families φ ell s w := by
    unfold futureRestartCappedPhase restartProductPhase futureRestartPhase
    rw [min_eq_left hs]
  have hi : (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarPhaseDrift a ell (restartScalarForcing a x) r.toNNReal (X ell r.toNNReal w)) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ),
        (a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (futureRestartPhase families φ ell r.toNNReal w)+
          ell*(Real.cos (futureRestartPhase families φ ell r.toNNReal w)-1)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hr1 : r.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
    dsimp only
    unfold scalarPhaseDrift restartScalarForcing
    rw [hx r.toNNReal hr1, Real.coe_toNNReal _ hr.1.le]
  rw [hx t ht, hx 0 zero_le_one, h0, hi]
  have hj (j : Fin 2) : scalarSourceIto (futureRestartDrivers φ) b 𝒢 ba hind (X ell) (Xa ell) (Xc ell) j t w =
      futureRestartIto families η φ hφ 𝒢 hprefix hind ell j t w := rfl
  simpa only [hj] using he t ht

include hφ hprefix hind in
/-- Any supplied adapted continuous scalar solution of the actual finite
source equation with the same random initial angle agrees with the restart.
No moment assumption on that angle or either solution is required. -/
theorem futureRestartPhase_eq_supplied_solution (ell : ℝ)
    (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted 𝒢 Y)
    (hYc : ∀ᵐ w ∂Q, Continuous (fun t => Y t w))
    (hY0 : Y 0 =ᵐ[Q] (fun w => (φ w).1))
    (hYeq : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, t ≤ 1 → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ),
        (a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)+ell*(Real.cos (Y r.toNNReal w)-1))) =
      ∑ j, scalarSourceIto (futureRestartDrivers φ) b 𝒢 ba hind Y hYa hYc j t w) :
    ∀ᵐ w ∂Q, ∀ t : ℝ≥0, t ≤ 1 → futureRestartPhase families φ ell t w = Y t w := by
  have hX0 : X ell 0 =ᵐ[Q] (fun w => (φ w).1) := by
    have he : X ell 0 = futureRestartPhase families φ ell 0 := by
      funext w
      unfold futureRestartCappedPhase restartProductPhase futureRestartPhase
      rw [min_eq_left zero_le_one]
    rw [he]
    exact futureRestartPhase_initial families η φ hφ ell
  have hYeq' : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, t ≤ 1 → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarPhaseDrift a ell (restartScalarForcing a x) r.toNNReal (Y r.toNNReal w)) =
      ∑ j, scalarSourceIto (futureRestartDrivers φ) b 𝒢 ba hind Y hYa hYc j t w := by
    filter_upwards [hYeq] with w hw
    intro t ht
    have hi : (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarPhaseDrift a ell (restartScalarForcing a x) r.toNNReal (Y r.toNNReal w)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ),
          (a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)+ell*(Real.cos (Y r.toNNReal w)-1)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      unfold scalarPhaseDrift restartScalarForcing
      rw [Real.coe_toNNReal _ hr.1.le]
    rw [hi]
    exact hw t ht
  have hu := scalar_source_pathwise_unique (futureRestartDrivers φ) b 𝒢 ba hind a ell
    (restartScalarForcing a x) (continuous_restartScalarForcing a x) (X ell) Y (Xa ell) hYa (Xc ell) hYc
    (hX0.trans hY0.symm) 1 (futureRestartCappedPhase_source_equation families η φ hφ 𝒢 hprefix hind ell) hYeq'
  filter_upwards [hu] with w hw
  intro t ht
  have he := hw t ht
  change restartAdaptedPhase families ell (min t 1) (φ w) = Y t w at he
  rw [min_eq_left ht] at he
  exact he

omit [IsProbabilityMeasure Q]
include hφ in
/-- Terminal identification transfers the tested Fourier restart formula to
any supplied terminal random variable, including a solution identified by
`futureRestartPhase_eq_supplied_solution`. -/
theorem supplied_terminal_fourier_test_of_ae_eq (ell : ℝ) (n : ℤ) (Z : Ω → ℝ)
    (hZ : Z =ᵐ[Q] futureRestartPhase families φ ell 1)
    (h : ℝ → ℂ) (hh : Measurable h) (C : ℝ) (hcap : ∀ θ, ‖h θ‖ ≤ C) :
    (∫ w, h (φ w).1*phaseFourierCharacter n (Z w) ∂Q) =
      ∫ θ, h θ*terminalFourierKernel families ell n θ ∂η := by
  calc
    _ = ∫ w, h (φ w).1*phaseFourierCharacter n (futureRestartPhase families φ ell 1 w) ∂Q :=
      integral_congr_ae (hZ.mono fun w hw => by rw [hw])
    _ = _ := futureRestartPhase_fourier_test families η φ hφ ell n h hh C hcap

end SineBetaBKT.CanonicalPhaseFamily
