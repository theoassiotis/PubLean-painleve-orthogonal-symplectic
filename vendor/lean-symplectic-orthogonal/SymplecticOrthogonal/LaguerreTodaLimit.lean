module

public import SymplecticOrthogonal.LaguerreTodaAssembly

/-! The large-rank passage in the finite Laguerre Toda identity. The two
adjacent transforms require the Laplace limit at moving positive times. -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem tendsto_rank_ratio_add {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (a : ℝ) :
    Tendsto (fun n => (x n + a) / x n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n => (x n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  have h : Tendsto (fun n => 1 + a * (x n)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv.const_mul a)
  refine h.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  field_simp [hn.ne']

private theorem continuousWithinAt_besselLaplace_nonneg
    (ν : ProbabilityMeasure InverseWishart.Omega) (t : ℝ) :
    ContinuousWithinAt (besselLaplace ν) (Ici 0) t := by
  unfold besselLaplace
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun u =>
      ((measurable_besselPowerSum 1).const_mul (-u)).exp.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) ENNReal.toReal_nonneg
  · exact integrable_const 1
  · exact ae_of_all _ fun ω => by
      have h : Continuous (fun u : ℝ => Real.exp (-u * besselPowerSum 1 ω)) := by fun_prop
      exact h.continuousWithinAt.tendsto

private theorem iteratedDerivWithin_Ici_two_of_pos (F : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDerivWithin 2 F (Ici 0) t = iteratedDeriv 2 F t := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, iteratedDeriv_succ, iteratedDeriv_one,
    derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  have he : (fun u => derivWithin F (Ici 0) u) =ᶠ[𝓝 t] deriv F := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact derivWithin_of_mem_nhds (Ici_mem_nhds hu)
  exact he.deriv_eq

/-- A positive-time Toda identity extends to the closed half-line by the
first two right Laplace derivatives. -/
private theorem proposition4_2_of_pos
    (h : ∀ (a : ℝ) (νMinus ν νPlus : ProbabilityMeasure InverseWishart.Omega),
      1 < a → IsBesselLaw (a - 2) νMinus → IsBesselLaw a ν → IsBesselLaw (a + 2) νPlus →
      ∀ t : ℝ, 0 < t →
        let F := besselLaplace ν
        besselLaplace νMinus t * besselLaplace νPlus t =
          a ^ 2 * (a ^ 2 - 1) * (iteratedDeriv 2 F t * F t - (deriv F t) ^ 2)) :
    Proposition4_2 := by
  intro a νMinus ν νPlus ha hMinus hν hPlus t ht
  let F := besselLaplace ν
  let L (u : ℝ) := besselLaplace νMinus u * besselLaplace νPlus u
  let R (u : ℝ) := a ^ 2 * (a ^ 2 - 1) *
    (iteratedDerivWithin 2 F (Ici 0) u * F u - (derivWithin F (Ici 0) u) ^ 2)
  change L t = R t
  have hEq (u : ℝ) (hu : 0 < u) : L u = R u := by
    unfold L R
    rw [iteratedDerivWithin_Ici_two_of_pos F hu, derivWithin_of_mem_nhds (Ici_mem_nhds hu)]
    exact h a νMinus ν νPlus ha hMinus hν hPlus u hu
  rcases ht.eq_or_lt with rfl | ht
  · have ha₀ : 0 < a := by linarith
    have hm₁ : ((1 : ℕ) : ℝ) < a + 1 := by norm_num; linarith
    have hm₂ : ((2 : ℕ) : ℝ) < a + 1 := by norm_num; linarith
    have hD₁ : ContinuousWithinAt (fun u => derivWithin F (Ici 0) u) (Ici 0) 0 := by
      simpa only [F, iteratedDerivWithin_one] using
        continuousWithinAt_iteratedDerivWithin_besselLaplace ha₀ hν 1 hm₁
    have hD₂ := continuousWithinAt_iteratedDerivWithin_besselLaplace ha₀ hν 2 hm₂
    have hL : ContinuousWithinAt L (Ici 0) 0 :=
      (continuousWithinAt_besselLaplace_nonneg νMinus 0).mul
        (continuousWithinAt_besselLaplace_nonneg νPlus 0)
    have hR : ContinuousWithinAt R (Ici 0) 0 :=
      continuousWithinAt_const.mul
        ((hD₂.mul (continuousWithinAt_besselLaplace_nonneg ν 0)).sub (hD₁.pow 2))
    have hL' := hL.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    have hR' := hR.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    have hEq' : L =ᶠ[𝓝[>] (0 : ℝ)] R := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hEq u hu
    exact tendsto_nhds_unique (hL'.congr' hEq') hR'
  · exact hEq t ht

/-- The finite determinant identity gives Proposition 4.2 once the
Laguerre-to-Bessel Laplace convergence is supplied in the stated scale. -/
theorem proposition4_2_of_laguerre_laplace_limits
    (hMoving : ∀ {a : ℝ} {ν : ProbabilityMeasure InverseWishart.Omega},
      -1 < a → IsBesselLaw a ν →
      ∀ {t : ℝ}, 0 < t → ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) →
        Tendsto (fun n => laguerreTodaLaplace (n + 1) a (u n)) atTop (𝓝 (besselLaplace ν t)))
    (hJets : ∀ {a : ℝ} {ν : ProbabilityMeasure InverseWishart.Omega},
      -1 < a → IsBesselLaw a ν →
      ∀ (m : ℕ) {t : ℝ}, 0 < t →
        Tendsto (fun n => iteratedDeriv m (laguerreTodaLaplace (n + 1) a) t)
          atTop (𝓝 (iteratedDeriv m (besselLaplace ν) t))) :
    Proposition4_2 := by
  apply proposition4_2_of_pos
  intro a νMinus ν νPlus ha hMinus hν hPlus t ht
  dsimp only
  let m (n : ℕ) : ℝ := ((n + 1 + 1 : ℕ) : ℝ)
  let uMinus (n : ℕ) : ℝ := t * ((n + 1 : ℕ) : ℝ) / (n : ℝ)
  let uPlus (n : ℕ) : ℝ := t * ((n + 1 : ℕ) : ℝ) / m n
  have hShift (k : ℕ) : Tendsto (fun n : ℕ => n + k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
  have hm : Tendsto m atTop atTop := tendsto_natCast_atTop_atTop.comp (hShift 2)
  have huMinus : Tendsto uMinus atTop (𝓝 t) := by
    have h := (tendsto_rank_ratio_add
      (x := fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop 1).const_mul t
    simpa only [uMinus, Nat.cast_add, Nat.cast_one, mul_one, mul_div_assoc] using h
  have huPlus : Tendsto uPlus atTop (𝓝 t) := by
    have h := (tendsto_rank_ratio_add hm (-1)).const_mul t
    have hnum (n : ℕ) : m n + -1 = ((n + 1 : ℕ) : ℝ) := by dsimp [m]; push_cast; ring
    simpa only [uPlus, hnum, mul_one, mul_div_assoc] using h
  have hRatio : Tendsto (fun n => m n / (m n + a)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using (tendsto_rank_ratio_add hm a).inv₀ one_ne_zero
  have htMinus := (hMoving (by linarith) hMinus ht uMinus huMinus).comp (hShift 2)
  have htPlus := hMoving (by linarith) hPlus ht uPlus huPlus
  have hCenter (j : ℕ) :=
    (hJets (by linarith) hν j ht).comp (hShift 1)
  have hL := htMinus.mul htPlus
  have hR := (hRatio.const_mul (a ^ 2 * (a ^ 2 - 1))).mul
    (((hCenter 2).mul (hCenter 0)).sub ((hCenter 1).pow 2))
  simp only [iteratedDeriv_zero, iteratedDeriv_one, mul_one] at hR
  refine tendsto_nhds_unique (hL.congr' ?_) hR
  exact Eventually.of_forall fun n => by
    simpa only [Function.comp_def, m, uMinus, uPlus] using
      laguerreTodaLaplace_identity (n + 1) (Nat.succ_pos n) ha ht

end SymplecticOrthogonal
