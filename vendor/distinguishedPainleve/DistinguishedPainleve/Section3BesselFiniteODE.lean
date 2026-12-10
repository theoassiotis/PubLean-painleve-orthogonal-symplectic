import DistinguishedPainleve.Section3BesselAnalytic
import DistinguishedPainleve.Section3BesselHankel
import DistinguishedPainleve.Section2LaguerreCompatibility
import DistinguishedPainleve.PainleveAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The singular Laguerre input to (91) in Proposition 3.2.
The singular weight is obtained by confluence from the checked deformed
Laguerre equation (49). -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

private def confluentFactor (k : ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  ((1 + z / (s : ℂ) / ((k + 1 : ℕ) : ℂ)) ^ (k + 1))⁻¹

private def confluentFactorReal (k : ℕ) (s t : ℝ) : ℝ :=
  ((1 + t / s / ((k + 1 : ℕ) : ℝ)) ^ (k + 1))⁻¹

private theorem re_div_ofReal (z : ℂ) (a : ℝ) : (z / (a : ℂ)).re = z.re / a := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

private theorem confluentBase_re (k : ℕ) (s : ℝ) (z : ℂ) :
    (1 + z / (s : ℂ) / ((k + 1 : ℕ) : ℂ)).re = 1 + z.re / s / ((k + 1 : ℕ) : ℝ) := by
  rw [Complex.add_re, Complex.one_re, ← Complex.ofReal_natCast, re_div_ofReal, re_div_ofReal]

private theorem norm_confluentFactor_le_one (k : ℕ) {s : ℝ} (hs : 0 < s)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖confluentFactor k s z‖ ≤ 1 := by
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hbase : 1 ≤ ‖(1 + z / (s : ℂ) / ((k + 1 : ℕ) : ℂ))‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [confluentBase_re]
    linarith [div_nonneg (div_nonneg hz hs.le) hk.le]
  rw [confluentFactor, norm_inv, norm_pow]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hbase)

private def confluentFactorDeriv (k : ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  -((k + 1 : ℕ) : ℂ) * confluentFactor k s z / (((k + 1 : ℕ) : ℂ) * (s : ℂ) + z)

private theorem hasDerivAt_confluentFactor (k : ℕ) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (confluentFactor k s) (confluentFactorDeriv k s z) z := by
  let K : ℂ := ((k + 1 : ℕ) : ℂ)
  have hk : K ≠ 0 := by dsimp [K]; exact_mod_cast (Nat.succ_ne_zero k)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let B (w : ℂ) := 1 + w / (s : ℂ) / K
  have hb : B z ≠ 0 := by
    intro he
    have hd := confluentBase_re k s z
    change (B z).re = _ at hd
    rw [he, Complex.zero_re] at hd
    have hkR : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    linarith [div_nonneg (div_nonneg hz.le hs.le) hkR.le]
  have hB : HasDerivAt B (1 / (s : ℂ) / K) z :=
    (((hasDerivAt_id z).div_const (s : ℂ)).div_const K).const_add 1
  have h := (hB.pow (k + 1)).inv (pow_ne_zero _ hb)
  have he : confluentFactorDeriv k s z =
      -(K * B z ^ (k + 1 - 1) * (1 / (s : ℂ) / K)) / (B z ^ (k + 1)) ^ 2 := by
    change -K * (B z ^ (k + 1))⁻¹ / (K * (s : ℂ) + z) = _
    have hden : K * (s : ℂ) + z = B z * K * (s : ℂ) := by
      dsimp only [B]
      field_simp
    rw [hden, Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [he]
  exact h

private theorem norm_confluentFactorDeriv_le (k : ℕ) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {z : ℂ} (hz : δ ≤ z.re) : ‖confluentFactorDeriv k s z‖ ≤ ((k + 1 : ℕ) : ℝ) / δ := by
  have hK : 0 ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  have hden : δ ≤ ‖((k + 1 : ℕ) : ℂ) * (s : ℂ) + z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith [mul_nonneg hK hs.le]
  rw [confluentFactorDeriv, norm_div, norm_mul, norm_neg, Complex.norm_natCast]
  calc
    _ ≤ (((k + 1 : ℕ) : ℝ) * 1) / ‖((k + 1 : ℕ) : ℂ) * (s : ℂ) + z‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_confluentFactor_le_one k hs (hδ.le.trans hz)) hK) (norm_nonneg _)
    _ = ((k + 1 : ℕ) : ℝ) / ‖((k + 1 : ℕ) : ℂ) * (s : ℂ) + z‖ := by rw [mul_one]
    _ ≤ _ := div_le_div_of_nonneg_left hK hδ hden

private def confluentIntegrand (N k : ℕ) (z : ℂ) (x : Fin N → ℝ) : ℂ :=
  ∏ i, confluentFactor k ((N : ℝ) * x i) z

private def confluentIntegrandReal (N k : ℕ) (t : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∏ i, confluentFactorReal k ((N : ℝ) * x i) t

private def confluentIntegrandDeriv (N k : ℕ) (z : ℂ) (x : Fin N → ℝ) : ℂ :=
  ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i, confluentFactor k ((N : ℝ) * x j) z) *
    confluentFactorDeriv k ((N : ℝ) * x i) z

private theorem measurable_confluentIntegrand (N k : ℕ) (z : ℂ) :
    Measurable (confluentIntegrand N k z) := by
  unfold confluentIntegrand confluentFactor
  fun_prop

private theorem measurable_confluentIntegrandReal (N k : ℕ) (t : ℝ) :
    Measurable (confluentIntegrandReal N k t) := by
  unfold confluentIntegrandReal confluentFactorReal
  fun_prop

private theorem measurable_confluentIntegrandDeriv (N k : ℕ) (z : ℂ) :
    Measurable (confluentIntegrandDeriv N k z) := by
  unfold confluentIntegrandDeriv confluentFactorDeriv confluentFactor
  fun_prop

private theorem norm_confluentIntegrand_le_one {N : ℕ} (hN : 0 < N) (k : ℕ)
    {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖confluentIntegrand N k z x‖ ≤ 1 := by
  rw [confluentIntegrand, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
    norm_confluentFactor_le_one k (mul_pos (Nat.cast_pos.mpr hN) (hx i)) hz

private theorem hasDerivAt_confluentIntegrand {N : ℕ} (hN : 0 < N) (k : ℕ)
    {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w => confluentIntegrand N k w x) (confluentIntegrandDeriv N k z x) z := by
  simpa only [confluentIntegrand, confluentIntegrandDeriv, smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hasDerivAt_confluentFactor k
      (mul_pos (Nat.cast_pos.mpr hN) (hx i)) hz)

private theorem norm_confluentIntegrandDeriv_le {N : ℕ} (hN : 0 < N) (k : ℕ)
    {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) :
    ‖confluentIntegrandDeriv N k z x‖ ≤ (N : ℝ) * (((k + 1 : ℕ) : ℝ) / δ) := by
  unfold confluentIntegrandDeriv
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin N, (((k + 1 : ℕ) : ℝ) / δ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_prod]
      have hprod : (∏ j ∈ Finset.univ.erase i, ‖confluentFactor k ((N : ℝ) * x j) z‖) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ =>
          norm_confluentFactor_le_one k (mul_pos (Nat.cast_pos.mpr hN) (hx j)) (hδ.le.trans hz)
      simpa only [one_mul] using
        mul_le_mul hprod (norm_confluentFactorDeriv_le k (mul_pos (Nat.cast_pos.mpr hN) (hx i)) hδ hz)
          (norm_nonneg _) zero_le_one
    _ = _ := by simp [nsmul_eq_mul]

private def confluentLaguerreLaplaceComplex (N : ℕ) (ν : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ x, confluentIntegrand N k z x ∂InverseWishart.laguerreEigenvalueLaw ν N

private def confluentLaguerreLaplace (N : ℕ) (ν : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x, confluentIntegrandReal N k t x ∂InverseWishart.laguerreEigenvalueLaw ν N

private theorem confluentLaguerreLaplaceComplex_ofReal (N : ℕ) (ν : ℝ) (k : ℕ) (t : ℝ) :
    confluentLaguerreLaplaceComplex N ν k (t : ℂ) = (confluentLaguerreLaplace N ν k t : ℂ) := by
  unfold confluentLaguerreLaplaceComplex confluentLaguerreLaplace
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  simp only [confluentIntegrand, confluentIntegrandReal, confluentFactor, confluentFactorReal,
    Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast]

private theorem norm_confluentLaguerreLaplaceComplex_le_one {N : ℕ} (hN : 0 < N) {ν : ℝ}
    (hν : -1 < ν) (k : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖confluentLaguerreLaplaceComplex N ν k z‖ ≤ 1 := by
  let _ := isProbabilityMeasure_laguerreEigenvalueLaw ν hν hN
  unfold confluentLaguerreLaplaceComplex
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  exact (ae_laguerreEigenvalueLaw_pos ν N).mono fun _ hx => norm_confluentIntegrand_le_one hN k hx hz

private theorem analyticOnNhd_confluentLaguerreLaplaceComplex {N : ℕ} (hN : 0 < N) {ν : ℝ}
    (hν : -1 < ν) (k : ℕ) :
    AnalyticOnNhd ℂ (confluentLaguerreLaplaceComplex N ν k) rightHalfPlane := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_rightHalfPlane
  intro z hz
  let δ := z.re / 2
  have hz₀ : 0 < z.re := hz
  have hδ : 0 < δ := half_pos hz₀
  let W : Set ℂ := {w | δ < w.re}
  have hW : W ∈ 𝓝 z := Complex.continuous_re.continuousAt (lt_mem_nhds (half_lt_self hz₀))
  let μ := InverseWishart.laguerreEigenvalueLaw ν N
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_laguerreEigenvalueLaw ν hν hN
  have hpos : ∀ᵐ x ∂μ, ∀ i, 0 < x i := ae_laguerreEigenvalueLaw_pos ν N
  have hInt : Integrable (confluentIntegrand N k z) μ := (integrable_const (1 : ℝ)).mono'
    (measurable_confluentIntegrand N k z).aestronglyMeasurable
    (hpos.mono fun _ hx => norm_confluentIntegrand_le_one hN k hx hz₀.le)
  have hD : ∀ᵐ x ∂μ, ∀ w ∈ W, HasDerivAt (fun v => confluentIntegrand N k v x)
      (confluentIntegrandDeriv N k w x) w := by
    filter_upwards [hpos] with x hx w hw
    exact hasDerivAt_confluentIntegrand hN k hx (hδ.trans hw)
  have hBound : ∀ᵐ x ∂μ, ∀ w ∈ W, ‖confluentIntegrandDeriv N k w x‖ ≤
      (N : ℝ) * (((k + 1 : ℕ) : ℝ) / δ) := by
    filter_upwards [hpos] with x hx w hw
    exact norm_confluentIntegrandDeriv_le hN k hx hδ (show δ < w.re from hw).le
  obtain ⟨_, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hW
    (Eventually.of_forall fun w => (measurable_confluentIntegrand N k w).aestronglyMeasurable)
    hInt (measurable_confluentIntegrandDeriv N k z).aestronglyMeasurable hBound (integrable_const _) hD
  exact h.differentiableAt.differentiableWithinAt

private theorem tendsto_confluentFactor (s : ℝ) (z : ℂ) :
    Tendsto (fun k : ℕ => confluentFactor k s z) atTop (𝓝 (Complex.exp (-(z / (s : ℂ))))) := by
  have h := (Filter.tendsto_add_atTop_iff_nat (k := 1)).mpr
    (Complex.tendsto_one_add_div_pow_exp (z / (s : ℂ)))
  simpa only [confluentFactor, Complex.exp_neg, Function.comp_def] using
    (tendsto_inv₀ (Complex.exp_ne_zero (z / (s : ℂ)))).comp h

private theorem tendsto_confluentLaguerreLaplaceComplex {N : ℕ} (hN : 0 < N) {ν : ℝ} (hν : -1 < ν)
    {z : ℂ} (hz : 0 ≤ z.re) :
    Tendsto (fun k : ℕ => confluentLaguerreLaplaceComplex N ν k z) atTop
      (𝓝 (finiteBesselLaplaceComplex N ν z)) := by
  let _ := isProbabilityMeasure_laguerreEigenvalueLaw ν hν hN
  unfold confluentLaguerreLaplaceComplex finiteBesselLaplaceComplex
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => (measurable_confluentIntegrand N k z).aestronglyMeasurable) (integrable_const _)
  · intro k
    exact (ae_laguerreEigenvalueLaw_pos ν N).mono fun _ hx => norm_confluentIntegrand_le_one hN k hx hz
  · apply Eventually.of_forall
    intro x
    have h := tendsto_finsetProd (Finset.univ : Finset (Fin N)) fun i _ =>
      tendsto_confluentFactor ((N : ℝ) * x i) z
    have he : (∏ i : Fin N, Complex.exp (-(z / (((N : ℝ) * x i : ℝ) : ℂ)))) =
        Complex.exp (-z * (finiteLaguerreInverseMean x : ℂ)) := by
      rw [← Complex.exp_sum]
      congr 1
      unfold finiteLaguerreInverseMean
      rw [Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.ofReal_div, Complex.ofReal_one]
      ring
    simpa only [confluentIntegrand, he] using h

private theorem tendstoLocallyUniformlyOn_confluentLaguerreLaplaceComplex {N : ℕ} (hN : 0 < N)
    {ν : ℝ} (hν : -1 < ν) :
    TendstoLocallyUniformlyOn (confluentLaguerreLaplaceComplex N ν) (finiteBesselLaplaceComplex N ν)
      atTop rightHalfPlane := by
  have hBound (K : Set ℂ) (_ : IsCompact K) (hK : K ⊆ rightHalfPlane) :
      ∃ M : ℝ, ∀ k z, z ∈ K → ‖confluentLaguerreLaplaceComplex N ν k z‖ ≤ M :=
    ⟨1, fun k z hz => norm_confluentLaguerreLaplaceComplex_le_one hN hν k (show 0 < z.re from hK hz).le⟩
  have hReal (t : ℝ) (ht : 0 < t) :
      Tendsto (fun k : ℕ => confluentLaguerreLaplaceComplex N ν k (t : ℂ)) atTop
        (𝓝 (finiteBesselLaplace N ν t : ℂ)) := by
    rw [← finiteBesselLaplaceComplex_ofReal]
    exact tendsto_confluentLaguerreLaplaceComplex hN hν (by simpa using ht.le)
  obtain ⟨A, _, _, hA⟩ := rightHalfPlane_normalFamily
    (analyticOnNhd_confluentLaguerreLaplaceComplex hN hν) hBound hReal
  exact hA.congr_right fun z hz => tendsto_nhds_unique (hA.tendsto_at hz)
    (tendsto_confluentLaguerreLaplaceComplex hN hν (show 0 < z.re from hz).le)

private theorem confluentLaguerreLaplace_pos {N : ℕ} (hN : 0 < N) {ν : ℝ} (hν : -1 < ν)
    (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < confluentLaguerreLaplace N ν k t := by
  let _ := isProbabilityMeasure_laguerreEigenvalueLaw ν hν hN
  have hP : ∀ᵐ x ∂InverseWishart.laguerreEigenvalueLaw ν N, 0 < confluentIntegrandReal N k t x :=
    (ae_laguerreEigenvalueLaw_pos ν N).mono fun x hx => Finset.prod_pos fun i _ => by
      unfold confluentFactorReal
      have hs : 0 < (N : ℝ) * x i := mul_pos (Nat.cast_pos.mpr hN) (hx i)
      positivity
  have hI : Integrable (confluentIntegrandReal N k t) (InverseWishart.laguerreEigenvalueLaw ν N) :=
    (integrable_const (1 : ℝ)).mono' (measurable_confluentIntegrandReal N k t).aestronglyMeasurable
      ((ae_laguerreEigenvalueLaw_pos ν N).mono fun x hx => by
        have hc : confluentIntegrand N k (t : ℂ) x = (confluentIntegrandReal N k t x : ℂ) := by
          simp only [confluentIntegrand, confluentIntegrandReal, confluentFactor, confluentFactorReal,
            Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_add,
            Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
        rw [← Complex.norm_real, ← hc]
        exact norm_confluentIntegrand_le_one hN k hx (by simpa using ht.le))
  apply (integral_pos_iff_support_of_nonneg_ae (hP.mono fun _ hh => hh.le) hI).mpr
  have hmeas : MeasurableSet (Function.support (confluentIntegrandReal N k t)) := by
    exact (measurableSet_eq_fun (measurable_confluentIntegrandReal N k t) measurable_const).compl
  have hs := (mem_ae_iff_prob_eq_one hmeas).mp
    (hP.mono fun x hx => show x ∈ Function.support _ from hx.ne')
  rw [hs]
  exact zero_lt_one

/-- The singular Laguerre Hankel determinant entering Chen–Its' equation. -/
def singularLaguerreHankel (N : ℕ) (ν u : ℝ) : ℝ :=
  weightedLaguerreHankel N ν (fun x => Real.exp (-u / x))

/-- The exact determinant ratio underlying Proposition 3.2. The unscaled
deformation parameter is (u=t/N). -/
theorem finiteBesselLaplace_eq_singularLaguerreHankel {N : ℕ} (hN : 0 < N) {ν : ℝ}
    (hν : -1 < ν) {t : ℝ} (ht : 0 ≤ t) :
    finiteBesselLaplace N ν t =
      singularLaguerreHankel N ν (t / (N : ℝ)) / deformedLaguerreHankel N ν 0 0 := by
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold finiteBesselLaplace singularLaguerreHankel
  rw [← integral_laguerreEigenvalueLaw_prod_eq_hankel N ν hν _ (by fun_prop) (by
    intro x hx
    exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg ht hNR.le)) hx.le)⟩)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change Real.exp (-t * finiteLaguerreInverseMean x) =
    ∏ i : Fin N, Real.exp (-(t / (N : ℝ)) / x i)
  rw [← Real.exp_sum]
  congr 1
  unfold finiteLaguerreInverseMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_div, div_div]
  simp [div_eq_mul_inv]

private theorem confluentFactorReal_spec (k : ℕ) {N : ℕ} (hN : 0 < N) (ν : ℝ)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    confluentFactorReal k ((N : ℝ) * x) t * InverseWishart.laguerreWeight ν x =
      (x + t / ((N : ℝ) * ((k + 1 : ℕ) : ℝ))) ^ (-((k + 1 : ℕ) : ℝ)) *
        x ^ (ν + ((k + 1 : ℕ) : ℝ)) * Real.exp (-x) := by
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk₀ : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hshift : 0 < x + t / ((N : ℝ) * ((k + 1 : ℕ) : ℝ)) := by positivity
  have hbase : 1 + t / ((N : ℝ) * x) / ((k + 1 : ℕ) : ℝ) =
      (x + t / ((N : ℝ) * ((k + 1 : ℕ) : ℝ))) / x := by
    field_simp
  rw [confluentFactorReal, InverseWishart.laguerreWeight, hbase, div_pow, inv_div,
    Real.rpow_neg hshift.le, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_natCast]
  simp only [Real.rpow_eq_pow]
  ring

private theorem confluentLaguerreLaplace_eq_hankel {N : ℕ} (hN : 0 < N) {ν : ℝ}
    (hν : -1 < ν) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    confluentLaguerreLaplace N ν k t =
      deformedLaguerreHankel N (ν + ((k + 1 : ℕ) : ℝ)) (-((k + 1 : ℕ) : ℝ))
        (t / ((N : ℝ) * ((k + 1 : ℕ) : ℝ))) / deformedLaguerreHankel N ν 0 0 := by
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk₀ : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  unfold confluentLaguerreLaplace confluentIntegrandReal
  rw [integral_laguerreEigenvalueLaw_prod_eq_hankel N ν hν
    (fun x => confluentFactorReal k ((N : ℝ) * x) t) (by unfold confluentFactorReal; fun_prop) (by
    intro x hx
    have hb : 1 ≤ 1 + t / ((N : ℝ) * x) / ((k + 1 : ℕ) : ℝ) := by
      linarith [div_nonneg (div_nonneg ht.le (mul_nonneg hN₀.le hx.le)) hk₀.le]
    exact ⟨by unfold confluentFactorReal; positivity,
      inv_le_one_of_one_le₀ (one_le_pow₀ hb)⟩)]
  congr 1
  unfold weightedLaguerreHankel deformedLaguerreHankel
  congr 1
  ext i j
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  have h := confluentFactorReal_spec k hN ν ht (show 0 < x from hx)
  linear_combination x ^ (i.val + j.val) * h

private def confluentLaguerreXi (N : ℕ) (ν : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t * deriv (fun v => Real.log (confluentLaguerreLaplace N ν k v)) t

private theorem deriv_comp_div_const (g : ℝ → ℝ) (a t : ℝ) :
    deriv (fun x => g (x / a)) t = deriv g (t / a) / a := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using deriv_comp_mul_left a⁻¹ g t

private theorem confluentLaguerreXi_eq_sigma {N : ℕ} (hN : 0 < N) {ν : ℝ} (hν : -1 < ν)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    confluentLaguerreXi N ν k t =
      deformedLaguerreSigma N (ν + ((k + 1 : ℕ) : ℝ)) (-((k + 1 : ℕ) : ℝ))
        (t / ((N : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
  let K := ((k + 1 : ℕ) : ℝ)
  let c := (N : ℝ) * K
  let D := deformedLaguerreHankel N (ν + K) (-K)
  let D0 := deformedLaguerreHankel N ν 0 0
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hK : 0 < K := by dsimp [K]; positivity
  have hc : 0 < c := mul_pos hN₀ hK
  have hνK : -1 < ν + K := by linarith
  have hD0 : 0 < D0 := by
    change 0 < deformedLaguerreHankel N ν 0 0
    rw [deformedLaguerreHankel_zero_tilt_eq_normProduct ν hν N]
    exact InverseWishart.laguerreNormProduct_pos hν N
  have he : (fun v => Real.log (confluentLaguerreLaplace N ν k v)) =ᶠ[𝓝 t]
      (fun v => Real.log (D (v / c)) - Real.log D0) := by
    filter_upwards [Ioi_mem_nhds ht] with v hv
    rw [confluentLaguerreLaplace_eq_hankel hN hν k (show 0 < v from hv)]
    change Real.log (D (v / c) / D0) = _
    exact Real.log_div (deformedLaguerreHankel_pos N hνK (div_pos hv hc)).ne' hD0.ne'
  have h := he.deriv_eq
  rw [deriv_sub_const] at h
  change deriv _ t = deriv (fun v => (Real.log ∘ D) (v / c)) t at h
  rw [deriv_comp_div_const] at h
  change t * deriv (fun v => Real.log (confluentLaguerreLaplace N ν k v)) t =
    t / c * deriv (Real.log ∘ D) (t / c)
  rw [h]
  ring

private theorem confluentLaguerreXi_equation {N : ℕ} (hN : 0 < N) {ν : ℝ}
    (hν : -1 < ν) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    let q := confluentLaguerreXi N ν k t
    let p := deriv (confluentLaguerreXi N ν k) t
    let u := t * p - q
    (t * deriv (deriv (confluentLaguerreXi N ν k)) t) ^ 2 =
      ((u / ((k + 1 : ℕ) : ℝ) + (N : ℝ) * p * (2 * (N : ℝ) + ν) - N) ^ 2 -
        4 * ((N : ℝ) * p) * (u + (N : ℝ) * ((N : ℝ) + ν)) * ((N : ℝ) * p - 1)) / (N : ℝ) ^ 2 := by
  let K := ((k + 1 : ℕ) : ℝ)
  let c := (N : ℝ) * K
  let H := deformedLaguerreSigma N (ν + K) (-K)
  let Q := confluentLaguerreXi N ν k
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hK : 0 < K := by dsimp [K]; positivity
  have hc : 0 < c := mul_pos hN₀ hK
  have hνK : -1 < ν + K := by linarith
  have hValue (v : ℝ) (hv : 0 < v) : H (v / c) = Q v :=
    (confluentLaguerreXi_eq_sigma hN hν k hv).symm
  have hFirst (v : ℝ) (hv : 0 < v) : deriv H (v / c) = c * deriv Q v := by
    have he : (fun u => H (u / c)) =ᶠ[𝓝 v] Q := by
      filter_upwards [Ioi_mem_nhds hv] with u hu
      exact hValue u hu
    have h := he.deriv_eq
    rw [deriv_comp_div_const] at h
    exact ((div_eq_iff hc.ne').mp h).trans (mul_comm _ _)
  have hSecond : deriv (deriv H) (t / c) = c ^ 2 * deriv (deriv Q) t := by
    have he : (fun u => deriv H (u / c)) =ᶠ[𝓝 t] fun u => c * deriv Q u := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hFirst u hu
    have h := he.deriv_eq
    rw [deriv_comp_div_const, deriv_const_mul_field] at h
    calc
      _ = (c * deriv (deriv Q) t) * c := (div_eq_iff hc.ne').mp h
      _ = _ := by ring
  have h := proposition2_3 N (ν + K) (-K) (t / c) hN hνK (div_pos ht hc)
  dsimp only at h
  change (t / c * deriv (deriv H) (t / c)) ^ 2 =
    (t / c * deriv H (t / c) - H (t / c) + deriv H (t / c) *
      (2 * (N : ℝ) + (ν + K) + -K) + (N : ℝ) * -K) ^ 2 -
    4 * deriv H (t / c) * (t / c * deriv H (t / c) - H (t / c) +
      (N : ℝ) * ((N : ℝ) + (ν + K) + -K)) * (deriv H (t / c) + -K) at h
  rw [hValue t ht, hFirst t ht, hSecond] at h
  change (t * deriv (deriv Q) t) ^ 2 =
    (((t * deriv Q t - Q t) / K + (N : ℝ) * deriv Q t * (2 * (N : ℝ) + ν) - N) ^ 2 -
      4 * ((N : ℝ) * deriv Q t) * (t * deriv Q t - Q t + (N : ℝ) * ((N : ℝ) + ν)) *
        ((N : ℝ) * deriv Q t - 1)) / (N : ℝ) ^ 2
  have hc1 (v : ℝ) : t / c * (c * v) = t * v := by field_simp
  have hc2 (v : ℝ) : t / c * (c ^ 2 * v) = c * (t * v) := by field_simp
  rw [hc1, hc2, add_assoc (2 * (N : ℝ)), add_assoc (N : ℝ),
    add_neg_cancel_right] at h
  convert congrArg (fun u : ℝ => u / c ^ 2) h using 1
  all_goals
    dsimp only [c]
    field_simp [hN₀.ne', hK.ne']
  all_goals ring

/-- Proposition 3.2. The singular Laguerre equation is the confluence of
the finite deformed Laguerre equations, with the logarithmic jets controlled
by the locally uniform convergence of the normalized determinant ratios. -/
theorem proposition3_2 : Proposition3_2 := by
  intro N ν t hN hν ht
  let n : ℝ := (N : ℝ)
  let Q := confluentLaguerreXi N ν
  let ξ := finiteBesselXi N ν
  have hn : n ≠ 0 := by dsimp only [n]; exact_mod_cast hN.ne'
  have hE : (fun x => x * deriv (fun y => Real.log (finiteBesselLaplace N ν y)) x) =ᶠ[𝓝 t] ξ := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    change _ = x * derivWithin (fun y => Real.log (finiteBesselLaplace N ν y)) (Ici 0) x
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds (show 0 < x from hx))]
  have hJet (j : ℕ) : Tendsto (fun k => iteratedDeriv j (Q k) t) atTop
      (𝓝 (iteratedDeriv j ξ t)) := by
    rw [← hE.iteratedDeriv_eq j]
    exact tendsto_iteratedDeriv_scaledLogDerivative
      (analyticOnNhd_confluentLaguerreLaplaceComplex hN hν)
      (analyticOnNhd_finiteBesselLaplaceComplex ν hν hN)
      (tendstoLocallyUniformlyOn_confluentLaguerreLaplaceComplex hN hν)
      (fun k x _ => confluentLaguerreLaplaceComplex_ofReal N ν k x)
      (fun x _ => finiteBesselLaplaceComplex_ofReal N ν x)
      (fun k _ hx => confluentLaguerreLaplace_pos hN hν k hx)
      (fun _ hx => finiteBesselLaplace_pos ν hν hN hx.le) j ht
  have hQ : Tendsto (fun k => Q k t) atTop (𝓝 (ξ t)) := by
    simpa only [iteratedDeriv_zero] using hJet 0
  have hP : Tendsto (fun k => deriv (Q k) t) atTop (𝓝 (deriv ξ t)) := by
    simpa only [iteratedDeriv_one] using hJet 1
  have hD : Tendsto (fun k => deriv (deriv (Q k)) t) atTop (𝓝 (deriv (deriv ξ) t)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hJet 2
  have hK : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu := (hP.const_mul t).sub hQ
  have hc := hP.const_mul n
  have hSquare := (((hu.mul hK).add (hc.mul_const (2 * n + ν))).sub_const n).pow 2
  have hTerm := ((hc.const_mul 4).mul (hu.add_const (n * (n + ν)))).mul (hc.sub_const 1)
  have hR := (hSquare.sub hTerm).div_const (n ^ 2)
  have hL := (hD.const_mul t).pow 2
  have hEq := tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun k => by
    simpa only [n, Q, div_eq_mul_inv] using (confluentLaguerreXi_equation hN hν k ht).symm))
  simp only [mul_zero, zero_add] at hEq
  change (t * deriv (deriv ξ) t) ^ 2 =
    -4 * t * deriv ξ t ^ 3 + (ν ^ 2 + 4 * ξ t + 4 * t / n) * deriv ξ t ^ 2 +
      (2 * ν - 4 / n * ξ t) * deriv ξ t + 1
  calc
    _ = ((n - (2 * n + ν) * (n * deriv ξ t)) ^ 2 -
        4 * (n * (n + ν) + t * deriv ξ t - ξ t) * (n * deriv ξ t) * (n * deriv ξ t - 1)) /
          n ^ 2 := by rw [hEq]; ring
    _ = _ := finiteBessel_rescale_polynomial n ν t (ξ t) (deriv ξ t) hn

end

end DistinguishedPainleve
