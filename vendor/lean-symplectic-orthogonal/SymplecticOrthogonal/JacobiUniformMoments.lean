module

public import SymplecticOrthogonal.JacobiPowerSumAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The Jacobi moment bound in Proposition 2.5, from integration by parts. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The integral term produced by differentiating the power of the first sum. -/
def jacobiInverseMomentCorrection {N : ℕ} (r : ℝ) (x : Fin N → ℝ) : ℝ :=
  (finitePowerSum 1 x) ^ (r - 2) * (finitePowerSum 2 x - finitePowerSum 1 x)

/-- The positive-rank integration-by-parts identity before hard-edge scaling. -/
def JacobiInverseMeanRecurrence : Prop :=
  ∀ (N : ℕ) (a b r : ℝ), 0 < N → 0 < a → -1 < b → 1 ≤ r → r < a + 1 →
    Integrable (fun x => (finitePowerSum 1 x) ^ r) (jacobiLaw N a b) ∧
    Integrable (fun x => (finitePowerSum 1 x) ^ (r - 1)) (jacobiLaw N a b) ∧
    Integrable (jacobiInverseMomentCorrection r) (jacobiLaw N a b) ∧
    a * (∫ x, (finitePowerSum 1 x) ^ r ∂jacobiLaw N a b) =
      (N : ℝ) * (N + a + b) * (∫ x, (finitePowerSum 1 x) ^ (r - 1) ∂jacobiLaw N a b) +
        (r - 1) * (∫ x, jacobiInverseMomentCorrection r x ∂jacobiLaw N a b)

/-- A product beta envelope with the first coordinate's exponent decreased by `r`.
This estimate also applies to the terms in which the squared Vandermonde is differentiated. -/
theorem integrableOn_jacobiWeight_prod_firstPower_rpow {N : ℕ} (hN : 0 < N)
    {a b r : ℝ} (hr : 0 ≤ r) (ha : r < a + 1) (hb : -1 < b) :
    IntegrableOn (fun x : Fin N → ℝ => (∏ j, jacobiWeight a b (x j)) * (finitePowerSum 1 x) ^ r)
      (jacobiChamber N) := by
  let e : Fin N := ⟨0, hN⟩
  let a' (j : Fin N) := if j = e then a - r else a
  have hA (j : Fin N) : -1 < a' j := by
    dsimp [a']
    split_ifs <;> linarith only [hr, ha]
  have henv := integrableOn_prod_jacobiWeight a' (fun _ => b) hA (fun _ => hb)
  have hsub : jacobiChamber N ⊆ univ.pi fun _ => Ioo (0 : ℝ) 1 :=
    fun _ hx j _ => hx.2 j
  have hmeas : Measurable (fun x : Fin N → ℝ =>
      (∏ j, jacobiWeight a b (x j)) * (finitePowerSum 1 x) ^ r) := by
    unfold jacobiWeight
    exact (Finset.measurable_prod _ fun j _ => ((measurable_pi_apply j).pow_const a).mul
      ((measurable_const.sub (measurable_pi_apply j)).pow_const b)).mul
      ((measurable_finitePowerSum N 1).pow_const r)
  apply ((henv.mono_set hsub).const_mul ((N : ℝ) ^ r)).mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)] with x hx
  have hw : 0 ≤ ∏ j, jacobiWeight a b (x j) :=
    Finset.prod_nonneg fun j _ => (jacobiWeight_pos (hx.2 j)).le
  have hp : 0 ≤ finitePowerSum 1 x := nonneg_finitePowerSum 1 x fun j => (hx.2 j).1.le
  have hsum : finitePowerSum 1 x ≤ (N : ℝ) * (x e)⁻¹ := by
    simp only [finitePowerSum, pow_one]
    calc
      _ ≤ ∑ _j : Fin N, (x e)⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        have hej : e ≤ j := Nat.zero_le j.val
        exact inv_anti₀ (hx.2 e).1 (hx.1 hej)
      _ = _ := by simp
  have hshift :
      (∏ j, jacobiWeight a b (x j)) * ((x e)⁻¹) ^ r =
        ∏ j, jacobiWeight (a' j) b (x j) := by
    have he : e ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [← Finset.prod_erase_mul _ _ he, ← Finset.prod_erase_mul _ _ he, mul_assoc]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [a', (Finset.mem_erase.mp hj).1]
    · have hx₀ := (hx.2 e).1
      simp only [a', ite_eq_left rfl, jacobiWeight]
      change (x e) ^ a * (1 - x e) ^ b * ((x e)⁻¹) ^ r =
        (x e) ^ (a - r) * (1 - x e) ^ b
      rw [Real.inv_rpow hx₀.le, Real.rpow_sub hx₀]
      ring
  rw [Real.norm_of_nonneg (mul_nonneg hw (Real.rpow_nonneg hp _))]
  calc
    _ ≤ (∏ j, jacobiWeight a b (x j)) * ((N : ℝ) * (x e)⁻¹) ^ r :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp hsum hr) hw
    _ = _ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (inv_nonneg.mpr (hx.2 e).1.le), ← hshift]
      ring

/-- Each individual Jacobi row has the full strict range of inverse first-sum moments. -/
theorem integrable_jacobi_firstPower_rpow (N : ℕ) {a b r : ℝ}
    (hr : 0 ≤ r) (ha : r < a + 1) (hb : -1 < b) :
    Integrable (fun x => (finitePowerSum 1 x) ^ r) (jacobiLaw N a b) := by
  by_cases hN : 0 < N
  · let f (x : Fin N → ℝ) := ENNReal.ofReal (realJacobiDensity N a b x)
    let μ : Measure (Fin N → ℝ) := volume.restrict (jacobiChamber N)
    have hf : Measurable f := (measurable_realJacobiDensity N a b).ennreal_ofReal
    have hfinite : ∀ᵐ x ∂μ, f x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have hraw : Integrable (fun x => (finitePowerSum 1 x) ^ r) (μ.withDensity f) := by
      rw [integrable_withDensity_iff_integrable_smul' hf hfinite]
      apply (integrableOn_jacobiWeight_prod_firstPower_rpow hN hr ha hb).mono'
        (hf.ennreal_toReal.mul ((measurable_finitePowerSum N 1).pow_const r)).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)] with x hx
      have hw : 0 ≤ ∏ j, jacobiWeight a b (x j) :=
        Finset.prod_nonneg fun j _ => (jacobiWeight_pos (hx.2 j)).le
      have hp : 0 ≤ (finitePowerSum 1 x) ^ r :=
        Real.rpow_nonneg (nonneg_finitePowerSum _ x fun j => (hx.2 j).1.le) _
      change ‖(f x).toReal * (finitePowerSum 1 x) ^ r‖ ≤ _
      rw [show (f x).toReal = realJacobiDensity N a b x from
        ENNReal.toReal_ofReal (realJacobiDensity_nonneg_of_mem hx)]
      rw [realJacobiDensity, mul_assoc, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hw hp))]
      exact mul_le_of_le_one_left (mul_nonneg hw hp)
        (vandermonde_sq_le_one_of_mem_jacobiBox hx.2)
    have hprob := jacobi_isProbability N a b (by linarith) hb
    have hpos : (μ.withDensity f) univ ≠ 0 := by
      intro hzero
      have h := hprob.measure_univ
      change InverseWishart.normalize (μ.withDensity f) univ = 1 at h
      simp [InverseWishart.normalize, Measure.smul_apply, hzero] at h
    exact hraw.smul_measure (ENNReal.inv_ne_top.mpr hpos)
  · have hzero := Nat.eq_zero_of_not_pos hN
    subst N
    have := jacobi_isProbability 0 a b (by linarith) hb
    simp [finitePowerSum]

private theorem positive_finitePowerSum_one {N : ℕ} (hN : 0 < N)
    {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) : 0 < finitePowerSum 1 x := by
  simp only [finitePowerSum, pow_one]
  exact Finset.sum_pos (fun j _ => inv_pos.mpr (hx j)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

private theorem jacobiInverseMomentCorrection_le {N : ℕ} (hN : 0 < N) {r : ℝ}
    {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    jacobiInverseMomentCorrection r x ≤ (finitePowerSum 1 x) ^ r := by
  have hp := positive_finitePowerSum_one hN hx
  have hp₂ : finitePowerSum 2 x ≤ (finitePowerSum 1 x) ^ (2 : ℕ) :=
    finitePowerSum_le_first_pow x hx 1
  calc
    jacobiInverseMomentCorrection r x ≤ (finitePowerSum 1 x) ^ (r - 2) *
        (finitePowerSum 1 x) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hp, hp₂]) (Real.rpow_nonneg hp.le _)
    _ = (finitePowerSum 1 x) ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp]
      congr 1
      norm_num

/-- The mixed term in the real-exponent recurrence has a finite absolute integral. -/
theorem integrable_jacobiInverseMomentCorrection {N : ℕ} (hN : 0 < N) {a b r : ℝ}
    (hr : 0 ≤ r) (ha : r < a + 1) (hb : -1 < b) :
    Integrable (jacobiInverseMomentCorrection r) (jacobiLaw N a b) := by
  have hs : ∀ᵐ x ∂jacobiLaw N a b, x ∈ jacobiChamber N := by
    let f (x : Fin N → ℝ) := ENNReal.ofReal (realJacobiDensity N a b x)
    change ∀ᵐ x ∂InverseWishart.normalize ((volume.restrict (jacobiChamber N)).withDensity f),
      x ∈ jacobiChamber N
    unfold InverseWishart.normalize
    apply Measure.ae_smul_measure
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (measurableSet_jacobiChamber N))
  have hm : Measurable (jacobiInverseMomentCorrection (N := N) r) := by
    unfold jacobiInverseMomentCorrection
    exact ((measurable_finitePowerSum N 1).pow_const _).mul
      ((measurable_finitePowerSum N 2).sub (measurable_finitePowerSum N 1))
  apply (integrable_jacobi_firstPower_rpow N hr ha hb).mono' hm.aestronglyMeasurable
  filter_upwards [hs] with x hx
  have hsub : 0 ≤ finitePowerSum 2 x - finitePowerSum 1 x := by
    apply sub_nonneg.mpr
    apply Finset.sum_le_sum
    intro j _
    rw [pow_one]
    have h : 1 ≤ (x j)⁻¹ := one_le_inv₀ (hx.2 j).1 |>.mpr (hx.2 j).2.le
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]
  have hxpos (j : Fin N) := (hx.2 j).1
  have hn : 0 ≤ jacobiInverseMomentCorrection r x := mul_nonneg
    (Real.rpow_nonneg (positive_finitePowerSum_one hN hxpos).le _) hsub
  rw [Real.norm_of_nonneg hn]
  exact jacobiInverseMomentCorrection_le hN hxpos

private theorem scaledJacobi_first_rpow {N : ℕ} {r : ℝ} (x : Fin N → ℝ)
    (hx : ∀ j, 0 < x j) :
    (scaledJacobiPowerSum 1 x) ^ r =
      (finitePowerSum 1 x) ^ r / (((N : ℝ) ^ 2) ^ r) := by
  rw [scaledJacobiPowerSum_eq]
  exact Real.div_rpow (nonneg_finitePowerSum _ _ fun j => (hx j).le) (sq_nonneg _) r

private theorem scaledJacobi_first_rpow_integrable {N : ℕ} {a b r : ℝ}
    (h : Integrable (fun x => (finitePowerSum 1 x) ^ r) (jacobiLaw N a b)) :
    Integrable (fun x => (scaledJacobiPowerSum 1 x) ^ r) (jacobiLaw N a b) := by
  refine (h.div_const (((N : ℝ) ^ 2) ^ r)).congr ?_
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  exact (scaledJacobi_first_rpow x hx.2).symm

private theorem integral_scaledJacobi_first_rpow {N : ℕ} (a b r : ℝ) :
    (∫ x, (scaledJacobiPowerSum 1 x) ^ r ∂jacobiLaw N a b) =
      (∫ x, (finitePowerSum 1 x) ^ r ∂jacobiLaw N a b) / (((N : ℝ) ^ 2) ^ r) := by
  rw [← integral_div]
  apply integral_congr_ae
  exact (ae_jacobiLaw_strictMono_pos N a b).mono fun x hx => scaledJacobi_first_rpow x hx.2

private theorem scaledJacobiMoment_step (hrec : JacobiInverseMeanRecurrence) {N : ℕ}
    {a b r : ℝ} (hN : 0 < N) (ha : 0 < a) (hb : -1 < b) (hr : 1 ≤ r) (hra : r < a + 1) :
    (a + 1 - r) * (∫ x, (scaledJacobiPowerSum 1 x) ^ r ∂jacobiLaw N a b) ≤
      (1 + (a + b) / (N : ℝ)) *
        (∫ x, (scaledJacobiPowerSum 1 x) ^ (r - 1) ∂jacobiLaw N a b) := by
  obtain ⟨hhigh, _, hc, heq⟩ := hrec N a b r hN ha hb hr hra
  have hcor := integral_mono_ae hc hhigh <|
    (ae_jacobiLaw_strictMono_pos N a b).mono fun _ hx => jacobiInverseMomentCorrection_le hN hx.2
  have hineq := mul_le_mul_of_nonneg_left hcor (sub_nonneg.mpr hr)
  rw [integral_scaledJacobi_first_rpow, integral_scaledJacobi_first_rpow]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 < ((N : ℝ) ^ 2) ^ (r - 1) := Real.rpow_pos_of_pos (sq_pos_of_pos hN') _
  rw [show ((N : ℝ) ^ 2) ^ r = ((N : ℝ) ^ 2) ^ (r - 1) * (N : ℝ) ^ 2 by
    rw [← Real.rpow_add_one (sq_pos_of_pos hN').ne', sub_add_cancel]]
  apply le_of_mul_le_mul_right _ (show 0 < ((N : ℝ) ^ 2) ^ (r - 1) * (N : ℝ) ^ 2 by positivity)
  calc
    _ = (a + 1 - r) * (∫ x, (finitePowerSum 1 x) ^ r ∂jacobiLaw N a b) := by
      field_simp
    _ ≤ (N : ℝ) * (N + a + b) *
        (∫ x, (finitePowerSum 1 x) ^ (r - 1) ∂jacobiLaw N a b) := by
      linarith only [heq, hineq]
    _ = _ := by
      field_simp
      ring

private theorem ae_scaledJacobi_first_nonneg (N : ℕ) (a b : ℝ) :
    ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ scaledJacobiPowerSum 1 x :=
  (ae_jacobiLaw_strictMono_pos N a b).mono fun x hx => by
    rw [scaledJacobiPowerSum_eq]
    exact div_nonneg (nonneg_finitePowerSum _ x fun j => (hx.2 j).le) (by positivity)

private theorem rpow_le_add_one_of_le_one {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    x ^ s ≤ 1 + x := by
  by_cases h : x ≤ 1
  · exact (Real.rpow_le_one hx h hs).trans (le_add_of_nonneg_right hx)
  · have hpow : x ^ s ≤ x := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hs₁)
    linarith only [hpow]

private theorem jacobiScaledMoment_le_of_le_one {N : ℕ} {a b s : ℝ} (ha : 0 < a)
    (hb : -1 < b) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (h : Integrable (scaledJacobiPowerSum (N := N) 1) (jacobiLaw N a b)) :
    Integrable (fun x => (scaledJacobiPowerSum 1 x) ^ s) (jacobiLaw N a b) ∧
      (∫ x, (scaledJacobiPowerSum 1 x) ^ s ∂jacobiLaw N a b) ≤
        1 + (∫ x, scaledJacobiPowerSum 1 x ∂jacobiLaw N a b) := by
  have := jacobi_isProbability N a b (by linarith) hb
  have hsum := (integrable_const (1 : ℝ)).add h
  have hbound := (ae_scaledJacobi_first_nonneg N a b).mono fun _ hx =>
    rpow_le_add_one_of_le_one hx hs hs₁
  have hmeas : Measurable (fun x : Fin N → ℝ => (scaledJacobiPowerSum 1 x) ^ s) := by
    simp_rw [scaledJacobiPowerSum_eq]
    exact ((measurable_finitePowerSum N 1).div_const _).pow_const _
  have hi := hsum.mono' hmeas.aestronglyMeasurable <|
    (ae_scaledJacobi_first_nonneg N a b).mono fun _ hx => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
      exact rpow_le_add_one_of_le_one hx hs hs₁
  refine ⟨hi, ?_⟩
  simpa only [Pi.add_apply, integral_add (integrable_const (1 : ℝ)) h,
    integral_const, probReal_univ, one_smul] using integral_mono_ae hi hsum hbound

private theorem jacobi_scaledMoment_step_bound (hrec : JacobiInverseMeanRecurrence)
    {N : ℕ} {a b r s : ℝ} (hN : 0 < N) (ha : 0 < a) (hb : -1 < b)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hra : r < a + 1) :
    (∫ x, (scaledJacobiPowerSum 1 x) ^ s ∂jacobiLaw N a b) ≤
      ((1 + |a + b|) / (a + 1 - r)) *
        (∫ x, (scaledJacobiPowerSum 1 x) ^ (s - 1) ∂jacobiLaw N a b) := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcoeff : 1 + (a + b) / (N : ℝ) ≤ 1 + |a + b| := by
    gcongr
    calc
      (a + b) / (N : ℝ) ≤ |a + b| / (N : ℝ) := by gcongr; exact le_abs_self _
      _ ≤ |a + b| := div_le_self (abs_nonneg _) hN₁
  have hnn (t : ℝ) : 0 ≤ ∫ x, (scaledJacobiPowerSum 1 x) ^ t ∂jacobiLaw N a b := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_scaledJacobi_first_nonneg N a b] with x hx
    exact Real.rpow_nonneg hx t
  have hδ : 0 < a + 1 - r := sub_pos.mpr hra
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm _ (a + 1 - r)]
  calc
    _ ≤ (a + 1 - s) * (∫ x, (scaledJacobiPowerSum 1 x) ^ s ∂jacobiLaw N a b) :=
      mul_le_mul_of_nonneg_right (by linarith only [hsr]) (hnn _)
    _ ≤ _ := (scaledJacobiMoment_step hrec hN ha hb hs (hsr.trans_lt hra)).trans <|
      mul_le_mul_of_nonneg_right hcoeff (hnn _)

/-- The integration-by-parts recurrence gives the uniform scaled bound also at real exponents. -/
theorem jacobi_uniformInverseMean_of_recurrence (hrec : JacobiInverseMeanRecurrence) :
    JacobiUniformInverseMean := by
  intro a b r ha hb hr hra
  let D : ℝ := (1 + |a + b|) / (a + 1 - r)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨n, hn⟩ := exists_nat_ge r
  let C : NNReal := ⟨(1 + D) ^ (n + 1), by positivity⟩
  refine ⟨C, fun N => ?_⟩
  by_cases hN : 0 < N
  · have hfirst := (hrec N a b 1 hN ha hb le_rfl (hr.trans_lt hra)).1
    have hI₁ : Integrable (scaledJacobiPowerSum 1) (jacobiLaw N a b) := by
      simpa only [Real.rpow_one] using scaledJacobi_first_rpow_integrable hfirst
    have := jacobi_isProbability N a b (by linarith) hb
    have h₁ : (∫ x, scaledJacobiPowerSum 1 x ∂jacobiLaw N a b) ≤ D := by
      simpa only [Real.rpow_one, sub_self, Real.rpow_zero, integral_const,
        probReal_univ, one_smul, mul_one, D] using
          jacobi_scaledMoment_step_bound hrec hN ha hb (s := 1) le_rfl hr hra
    have hbound (m : ℕ) (s : ℝ) (hs₀ : 0 ≤ s) (hsr : s ≤ r) (hsm : s ≤ m) :
        Integrable (fun x => (scaledJacobiPowerSum 1 x) ^ s) (jacobiLaw N a b) ∧
          (∫ x, (scaledJacobiPowerSum 1 x) ^ s ∂jacobiLaw N a b) ≤ (1 + D) ^ (m + 1) := by
      induction m generalizing s with
      | zero =>
        have : s = 0 := le_antisymm (by simpa only [Nat.cast_zero] using hsm) hs₀
        subst s
        simpa only [Real.rpow_zero, integral_const, probReal_univ, one_smul,
          Nat.zero_add, pow_one] using
          And.intro (integrable_const (1 : ℝ)) (le_add_of_nonneg_right hD)
      | succ m ih =>
        by_cases hs : s ≤ 1
        · obtain ⟨hIs, hsM⟩ := jacobiScaledMoment_le_of_le_one ha hb hs₀ hs hI₁
          exact ⟨hIs, hsM.trans <| (add_le_add_right h₁ 1).trans <| by
            nth_rewrite 1 [← pow_one (1 + D)]
            exact pow_le_pow_right₀ (by linarith only [hD]) (by omega)⟩
        · have hs₁ : 1 ≤ s := (le_of_not_ge hs)
          have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
          have hs' : s - 1 ≤ (m : ℝ) := by linarith only [hsm, hcast]
          obtain ⟨_, hpr⟩ := ih (s - 1) (sub_nonneg.mpr hs₁) (by linarith only [hsr]) hs'
          refine ⟨scaledJacobi_first_rpow_integrable
            (hrec N a b s hN ha hb hs₁ (hsr.trans_lt hra)).1, ?_⟩
          calc
            _ ≤ D * (∫ x, (scaledJacobiPowerSum 1 x) ^ (s - 1) ∂jacobiLaw N a b) :=
              jacobi_scaledMoment_step_bound hrec hN ha hb hs₁ hsr hra
            _ ≤ D * (1 + D) ^ (m + 1) := mul_le_mul_of_nonneg_left hpr hD
            _ ≤ (1 + D) ^ (m + 1 + 1) := by
              rw [pow_succ' (1 + D) (m + 1)]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    obtain ⟨hIr, hrbound⟩ := hbound n r (by linarith only [hr]) le_rfl hn
    change (∫⁻ x, ENNReal.ofReal ((scaledJacobiPowerSum 1 x) ^ r) ∂jacobiLaw N a b) ≤
      (C : ℝ≥0∞)
    rw [← ofReal_integral_eq_lintegral_ofReal hIr
      ((ae_scaledJacobi_first_nonneg N a b).mono fun _ hx => Real.rpow_nonneg hx _)]
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_le_ofReal (q := (C : ℝ)) hrbound)
  · have hzero : N = 0 := Nat.eq_zero_of_not_pos hN
    subst N
    simp [scaledJacobiPowerSum, finitePowerSum, Real.zero_rpow (by linarith only [hr] : r ≠ 0)]

end SymplecticOrthogonal
