module

public import SineBetaBKT.EndpointLaguerreMoments

/-! The rescaled beta weight converges to the Laguerre endpoint weight in
finite rank. The same estimate accommodates fixed shifts of the beta exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Corners

/-- The rescaled beta factor, cut off before it becomes negative. -/
def betaCutoff (N : ℕ) (d t : ℝ) : ℝ :=
  if t < (N : ℝ) then (1-t/N)^N * (1-t/N)^d else 0

theorem measurable_betaCutoff (N : ℕ) (d : ℝ) : Measurable (betaCutoff N d) := by
  unfold betaCutoff
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) measurable_const

theorem betaCutoff_bounds {N : ℕ} {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    0 ≤ betaCutoff N d t ∧ betaCutoff N d t ≤ Real.exp (-t) := by
  unfold betaCutoff
  split_ifs with htN
  · have hb : 0 ≤ 1-t/(N : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ htN.le (by positivity))
    have hb1 : 1-t/(N : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    exact ⟨mul_nonneg (pow_nonneg hb _) (Real.rpow_nonneg hb _),
      (mul_le_of_le_one_right (pow_nonneg hb _) (Real.rpow_le_one hb hb1 hd)).trans
        (Real.one_sub_div_pow_le_exp_neg htN.le)⟩
  · exact ⟨le_rfl, (Real.exp_pos _).le⟩

theorem betaCutoff_tendsto (d t : ℝ) :
    Tendsto (fun N : ℕ => betaCutoff N d t) atTop (𝓝 (Real.exp (-t))) := by
  have hdiv : Tendsto (fun N : ℕ => t/(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun N : ℕ => 1-t/(N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  have hshift := (Real.continuousAt_rpow_const 1 d (Or.inl one_ne_zero)).tendsto.comp hbase
  have hpow : Tendsto (fun N : ℕ => (1-t/(N:ℝ))^N) atTop (𝓝 (Real.exp (-t))) := by
    simpa only [neg_div, ← sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-t)
  apply Tendsto.congr' (f₁ := fun N : ℕ => (1-t/(N:ℝ))^N * (1-t/(N:ℝ))^d)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop t)] with N hN
    exact (ite_eq_left hN).symm
  · simpa only [Real.one_rpow, mul_one, Function.comp_def] using hpow.mul hshift

/-- The rescaled Selberg integrand on the orthant, allowing a separate fixed
shift on each endpoint factor for the one-dimensional Gamma-ratio step. -/
def scaledBetaWeight {n : ℕ} (α γ : ℝ) (d : Fin n → ℝ) (N : ℕ) (u : Fin n → ℝ) : ℝ :=
  (∏ i, betaCutoff N (d i) (u i) * (u i)^(α-1)) *
    (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), |u i-u j|^γ)

/-- Dominated convergence reduces the Laguerre evaluation to the rescaled
classical Selberg integral. This is the full finite-rank integrand limit. -/
theorem integral_scaledBetaWeight_tendsto {n : ℕ} {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hγ2 : γ ≤ 2) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    Tendsto (fun N : ℕ => ∫ u in positiveOrthant n, scaledBetaWeight α γ d N u ∂laguerreProductVolume n)
      atTop (𝓝 (∫ u in positiveOrthant n, laguerreWeight α γ u ∂laguerreProductVolume n)) := by
  have hW : IntegrableOn (laguerreWeight (n := n) α γ) (positiveOrthant n) (laguerreProductVolume n) := by
    simpa only [pow_zero, one_mul] using integrableOn_laguerreNormWeight (n := n) hα hγ hγ2 0
  have hOrth : MeasurableSet (positiveOrthant n) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  have hp (u : Fin n → ℝ) (hu : u ∈ positiveOrthant n) : ∀ i, 0 < u i := by
    simpa [positiveOrthant] using hu
  have hMeas (N : ℕ) : Measurable (scaledBetaWeight α γ d N) := by
    unfold scaledBetaWeight
    apply Measurable.mul
    · exact Finset.measurable_prod _ (fun i _ => ((measurable_betaCutoff N (d i)).comp (measurable_pi_apply i)).mul (by fun_prop))
    · fun_prop
  apply tendsto_integral_of_dominated_convergence (laguerreWeight α γ)
    (fun N => (hMeas N).aestronglyMeasurable) hW
  · intro N
    filter_upwards [ae_restrict_mem hOrth] with u hu
    have hP (i : Fin n) : 0 ≤ (u i)^(α-1) := Real.rpow_nonneg (hp u hu i).le _
    have hV : 0 ≤ ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), |u i-u j|^γ :=
      Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
    unfold scaledBetaWeight laguerreWeight
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ =>
      mul_nonneg (betaCutoff_bounds (hd i) (hp u hu i).le).1 (hP i)) hV)]
    apply mul_le_mul_of_nonneg_right _ hV
    exact Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (betaCutoff_bounds (hd i) (hp u hu i).le).1 (hP i))
      (fun i _ => mul_le_mul_of_nonneg_right (betaCutoff_bounds (hd i) (hp u hu i).le).2 (hP i))
  · refine ae_of_all _ fun u => ?_
    unfold scaledBetaWeight laguerreWeight
    exact (tendsto_finsetProd Finset.univ (fun i _ =>
      (betaCutoff_tendsto (d i) (u i)).mul_const _)).mul_const _

end SineBetaBKT.Selberg.Corners
