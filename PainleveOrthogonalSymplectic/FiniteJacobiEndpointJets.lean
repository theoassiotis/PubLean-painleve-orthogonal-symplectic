module

public import PainleveOrthogonalSymplectic.MomentMajorants
public import PainleveOrthogonalSymplectic.RHOriginParameter
public import PainleveOrthogonalSymplectic.RHModelSigmaEndpointIntegrable
public import PainleveOrthogonalSymplectic.SigmaReconstruction
import all PainleveOrthogonalSymplectic.MomentMajorants
import all PainleveOrthogonalSymplectic.SigmaReconstruction
import SymplecticOrthogonal.JacobiFirstMean
import SymplecticOrthogonal.JacobiLaplaceAnalytic
import SymplecticOrthogonal.JacobiProjectionLaw
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Fixed-rank Jacobi Laplace jets at the hard edge. The ordered chamber
reduces the bound to a single tilted Jacobi weight at its first coordinate.
The other coordinates integrate against ordinary beta weights. -/

open Filter MeasureTheory Set SymplecticOrthogonal
open scoped BigOperators ContDiff ENNReal Topology

open private rhoLogFactor rhoLogFactor_mul_le rpow_le_rho_mul from
  PainleveOrthogonalSymplectic.MomentMajorants
open private continuousOn_laplace_nonneg from PainleveOrthogonalSymplectic.SigmaReconstruction

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private theorem exists_rho_rescaling_bound (a : ℝ) (k : ℕ) {scale : ℝ} (hScalePos : 0 < scale) :
    ∃ D > (0 : ℝ), ∀ x > (0 : ℝ), rho a k (x * scale) ≤ D * rho a k x := by
  let s : ℝ := a + 1 - (k : ℝ)
  let A : ℝ := scale ^ s
  let M : ℝ := 1 + Real.exp |s|
  let D : ℝ := 1 + A * (1 + M * |Real.log scale|)
  have hA : 0 ≤ A := Real.rpow_nonneg hScalePos.le _
  refine ⟨D, by dsimp [D, M]; positivity, fun x hx => ?_⟩
  have hxpow : x ^ s ≤ M * rho a k x := rpow_le_rho_mul a k hx
  have hρ : 1 ≤ rho a k x := rho_one_le a k hx.le
  calc
    rho a k (x * scale) = 1 + (x ^ s * A) * rhoLogFactor a (x * scale) := by
      change 1 + (x * scale) ^ s * rhoLogFactor a (x * scale) = _
      rw [Real.mul_rpow hx.le hScalePos.le]
    _ ≤ 1 + (x ^ s * A) * (rhoLogFactor a x + |Real.log scale|) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (rhoLogFactor_mul_le a hx hScalePos)
        (mul_nonneg (Real.rpow_nonneg hx.le _) hA)) 1
    _ = 1 + A * (x ^ s * rhoLogFactor a x + x ^ s * |Real.log scale|) := by ring
    _ ≤ rho a k x + A * (rho a k x + (M * rho a k x) * |Real.log scale|) := by
      apply add_le_add hρ (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA)
      · change x ^ s * rhoLogFactor a x ≤ 1 + x ^ s * rhoLogFactor a x
        exact le_add_of_nonneg_left zero_le_one
      · exact mul_le_mul_of_nonneg_right hxpow (abs_nonneg _)
    _ = D * rho a k x := by dsimp only [D]; ring

private def tiltedEndpointWeight (a b : ℝ) (k : ℕ) (t v : ℝ) : ℝ :=
  jacobiWeight (a - k) b v * Real.exp (-(t / v))

private theorem tiltedEndpointWeight_nonneg (a b : ℝ) (k : ℕ) (t : ℝ) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) : 0 ≤ tiltedEndpointWeight a b k t v :=
  mul_nonneg (jacobiWeight_pos hv).le (Real.exp_nonneg _)

private theorem exists_tiltedEndpointWeight_integral_le_rho {a b c : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hc : 0 < c) (hc₂ : c / 2 ≤ 1) (k : ℕ) :
    ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 (Real.exp (-1)),
      Integrable (tiltedEndpointWeight a b k (x * c)) jacobiBaseMeasure ∧
        (∫ v, tiltedEndpointWeight a b k (x * c) v ∂jacobiBaseMeasure) ≤ K * rho a k x := by
  let s : ℝ := a - k
  let scale : ℝ := c / 2
  have hScalePos : 0 < scale := half_pos hc
  let J : Set ℝ := Icc (1 / 2) 1
  have hcont (p : ℝ) : ContinuousOn (fun v : ℝ => v ^ p) J := by
    intro v hv
    have hv₀ : 0 < v := (half_pos zero_lt_one).trans_le hv.1
    exact (Real.continuousAt_rpow_const v p (Or.inl hv₀.ne')).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hcont b)
  obtain ⟨S, hS⟩ := isCompact_Icc.bddAbove_image (hcont s)
  let B₀ : ℝ := max B 0
  let S₀ : ℝ := max S 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hS₀ : 0 ≤ S₀ := le_max_right _ _
  obtain ⟨F, hF, hFin⟩ := exists_integral_rhOriginPositiveDensity_le_rho ha k
  obtain ⟨D, hD, hScale⟩ := exists_rho_rescaling_bound a k hScalePos
  let H : ℝ := ∫ v, jacobiWeight 0 b v ∂jacobiBaseMeasure
  have hH : 0 ≤ H := integral_nonneg_of_ae <| (ae_restrict_mem measurableSet_Ioo).mono
    fun v hv => (jacobiWeight_pos hv).le
  let K : ℝ := B₀ * Real.exp 1 * F * D + S₀ * H + 1
  refine ⟨K, by dsimp only [K]; positivity, fun x hx => ?_⟩
  have hxl : 0 < x * scale := mul_pos hx.1 hScalePos
  have hxl' : x * scale ∈ Ioc 0 (Real.exp (-1)) :=
    ⟨hxl, (mul_le_of_le_one_right hx.1.le hc₂).trans hx.2⟩
  let W (v : ℝ) := rhOriginPositiveDensity s (x * scale) v
  let G (v : ℝ) := B₀ * Real.exp 1 * W v + S₀ * jacobiWeight 0 b v
  have hG (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      tiltedEndpointWeight a b k (x * c) v ≤ G v := by
    have hW : 0 ≤ W v := mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.exp_nonneg _)
    by_cases hv' : v ≤ 1 / 2
    · have hq : (1 - v) ^ b ≤ B₀ :=
        (hB ⟨1 - v, ⟨by linarith, by linarith [hv.1]⟩, rfl⟩).trans (le_max_left _ _)
      have hex : Real.exp v ≤ Real.exp 1 := Real.exp_le_exp.mpr hv.2.le
      have heq : tiltedEndpointWeight a b k (x * c) v = ((1 - v) ^ b * Real.exp v) * W v := by
        unfold tiltedEndpointWeight jacobiWeight W rhOriginPositiveDensity
        have ht : v + (-v - 2 * (x * scale) / v) = -(x * c / v) := by
          dsimp only [scale]
          ring
        change v ^ s * (1 - v) ^ b * Real.exp (-(x * c / v)) = _
        rw [← ht, Real.exp_add]
        ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hq hex (Real.exp_nonneg _) hB₀) hW).trans
        (le_add_of_nonneg_right (mul_nonneg hS₀ (jacobiWeight_pos hv).le))
    · have hs : v ^ s ≤ S₀ := (hS ⟨v, ⟨le_of_not_ge hv', hv.2.le⟩, rfl⟩).trans (le_max_left _ _)
      have he : Real.exp (-(x * c / v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg hx.1.le hc.le) hv.1.le))
      have hq : 0 ≤ (1 - v) ^ b := Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _
      calc
        tiltedEndpointWeight a b k (x * c) v ≤ v ^ s * (1 - v) ^ b :=
          mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hv.1.le _) hq) he
        _ ≤ S₀ * (1 - v) ^ b := mul_le_mul_of_nonneg_right hs hq
        _ ≤ G v := by
          have hp : 0 ≤ B₀ * Real.exp 1 * W v := mul_nonneg (mul_nonneg hB₀ (Real.exp_nonneg _)) hW
          change S₀ * (1 - v) ^ b ≤ B₀ * Real.exp 1 * W v + S₀ * (v ^ (0 : ℝ) * (1 - v) ^ b)
          rw [Real.rpow_zero, one_mul]
          exact le_add_of_nonneg_left hp
  have hWbox : Integrable W jacobiBaseMeasure :=
    (integrableOn_rhOriginPositiveDensity_of_pos s hxl).mono_set Ioo_subset_Ioi_self
  have hBeta : Integrable (jacobiWeight 0 b) jacobiBaseMeasure := integrableOn_jacobiWeight (by norm_num) hb
  have hIG : Integrable G jacobiBaseMeasure := (hWbox.const_mul _).add (hBeta.const_mul _)
  have hM : Measurable (tiltedEndpointWeight a b k (x * c)) := by
    change Measurable (fun v : ℝ => v ^ s * (1 - v) ^ b * Real.exp (-(x * c / v)))
    exact ((measurable_id.pow_const s).mul
      ((measurable_const (a := (1 : ℝ))).sub measurable_id |>.pow_const b)).mul
      (Real.continuous_exp.measurable.comp (((measurable_const (a := x * c)).div measurable_id).neg))
  have hI : Integrable (tiltedEndpointWeight a b k (x * c)) jacobiBaseMeasure := by
    apply hIG.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
    simpa only [Real.norm_of_nonneg (tiltedEndpointWeight_nonneg a b k _ hv)] using hG v hv
  refine ⟨hI, ?_⟩
  have hWbound : (∫ v, W v ∂jacobiBaseMeasure) ≤ (F * D) * rho a k x := by
    calc
      _ ≤ ∫ v in Ioi 0, W v := setIntegral_mono_set
        (integrableOn_rhOriginPositiveDensity_of_pos s hxl)
        ((ae_restrict_mem measurableSet_Ioi).mono fun v hv =>
          mul_nonneg (Real.rpow_nonneg (le_of_lt hv) _) (Real.exp_nonneg _))
        (ae_of_all _ fun _ hv => hv.1)
      _ ≤ F * rho a k (x * scale) := hFin _ hxl'
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hScale x hx.1) hF.le
  calc
    _ ≤ ∫ v, G v ∂jacobiBaseMeasure := integral_mono_ae hI hIG
      ((ae_restrict_mem measurableSet_Ioo).mono hG)
    _ = B₀ * Real.exp 1 * (∫ v, W v ∂jacobiBaseMeasure) + S₀ * H := by
      change (∫ v, B₀ * Real.exp 1 * W v + S₀ * jacobiWeight 0 b v ∂jacobiBaseMeasure) = _
      rw [integral_add (hWbox.const_mul _) (hBeta.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      have hρ := rho_one_le a k hx.1.le
      dsimp only [K]
      have hleft := mul_le_mul_of_nonneg_left hWbound (mul_nonneg hB₀ (Real.exp_nonneg 1))
      have hright := mul_le_mul_of_nonneg_left hρ (mul_nonneg hS₀ hH)
      nlinarith [rho_nonneg a k hx.1.le]

/-- For each fixed positive rank, the Jacobi half-time transform has the
same endpoint-jet majorants as in the large-rank representation. The bound
may depend on the rank, and no large-rank hypothesis is required. -/
theorem exists_norm_iteratedDeriv_jacobiLaplaceAtHalf_le_rho (N k : ℕ) (hN : 0 < N)
    {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 (Real.exp (-1)),
      ‖iteratedDeriv k (jacobiLaplaceAtHalf N a b) x‖ ≤ K * rho a k x := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  let first : Fin N := ⟨0, hN⟩
  let c : ℝ := ((N : ℝ) ^ 2 * 2)⁻¹
  have hNreal : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc₂ : c / 2 ≤ 1 := by
    have hd : 1 ≤ (N : ℝ) ^ 2 * 2 := by nlinarith
    dsimp only [c]
    linarith [(inv_le_one₀ (by positivity : 0 < (N : ℝ) ^ 2 * 2)).mpr hd]
  let Y (w : Fin N → ℝ) := c * finitePowerSum 1 w
  have hY : Measurable Y := (measurable_finitePowerSum N 1).const_mul c
  have hY0 : 0 ≤ᵐ[jacobiLaw N a b] Y := (ae_jacobiLaw_strictMono_pos N a b).mono fun w hw =>
    mul_nonneg hc.le (nonneg_finitePowerSum _ _ fun i => (hw.2 i).le)
  have hYexact (w : Fin N → ℝ) : jacobiInverseSum w / 2 = Y w := by
    simp only [jacobiInverseSum, Y, scaledJacobiPowerSum_eq, Nat.mul_one, c, div_eq_mul_inv, mul_inv_rev]
    ring
  obtain ⟨L, hL, hTilt⟩ := exists_tiltedEndpointWeight_integral_le_rho ha hb hc hc₂ k
  let Z : ℝ := (jacobiRawMeasure N a b univ).toReal⁻¹
  let B : ℝ := ∫ v, jacobiWeight a b v ∂jacobiBaseMeasure
  let W : ℝ := ∏ i ∈ (Finset.univ : Finset (Fin N)).erase first, B
  let A : ℝ := (c * (N : ℝ)) ^ k
  have hZ : 0 ≤ Z := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hB : 0 ≤ B := integral_nonneg_of_ae <|
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hv => (jacobiWeight_pos hv).le
  have hW : 0 ≤ W := Finset.prod_nonneg fun _ _ => hB
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨Z * (A * (W * L)) + 1, by positivity, fun x hx => ?_⟩
  let f (i : Fin N) : ℝ → ℝ := if i = first then tiltedEndpointWeight a b k (x * c) else jacobiWeight a b
  let G (w : Fin N → ℝ) := ∏ i, f i (w i)
  let F (w : Fin N → ℝ) := Y w ^ k * Real.exp (-x * Y w)
  obtain ⟨hI, hBound⟩ := hTilt x hx
  have hBeta : Integrable (jacobiWeight a b) jacobiBaseMeasure := integrableOn_jacobiWeight ha hb
  have hfI (i : Fin N) : Integrable (f i) jacobiBaseMeasure := by
    by_cases he : i = first
    · simpa only [f, ite_eq_left he] using hI
    · simpa only [f, ite_eq_right he] using hBeta
  have hGI : Integrable G (jacobiBoxMeasure N) := Integrable.fintype_prod hfI
  have hf₀ (i : Fin N) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : 0 ≤ f i v := by
    by_cases he : i = first
    · simpa only [f, ite_eq_left he] using tiltedEndpointWeight_nonneg a b k (x * c) hv
    · simpa only [f, ite_eq_right he] using (jacobiWeight_pos (a := a) (b := b) hv).le
  have hG₀ : 0 ≤ᵐ[jacobiBoxMeasure N] G := by
    show ∀ᵐ w ∂Measure.pi (fun _ : Fin N => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)), _
    rw [← Measure.restrict_pi_pi, ← volume_pi]
    have hSet : MeasurableSet (univ.pi (fun _ : Fin N => Ioo (0 : ℝ) 1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    filter_upwards [ae_restrict_mem (μ := volume) hSet] with w hw
    exact Finset.prod_nonneg fun i _ => hf₀ i (hw i (Set.mem_univ i))
  have hGexact : (∫ w, G w ∂jacobiBoxMeasure N) = W * ∫ v,
      tiltedEndpointWeight a b k (x * c) v ∂jacobiBaseMeasure := by
    rw [show (∫ w, G w ∂jacobiBoxMeasure N) = ∏ i, ∫ v, f i v ∂jacobiBaseMeasure from
      integral_fintype_prod_eq_prod f, ← Finset.prod_erase_mul _ _ (Finset.mem_univ first)]
    simp only [f, ite_eq_left rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp only [ite_eq_right (Finset.mem_erase.mp hi).1, B]
  have hF₀ : 0 ≤ᵐ[jacobiLaw N a b] F := hY0.mono fun _ hw =>
    mul_nonneg (pow_nonneg hw k) (Real.exp_nonneg _)
  have hPoint (w : Fin N → ℝ) (hw : w ∈ jacobiChamber N) :
      realJacobiDensity N a b w * F w ≤ A * G w := by
    let P := ∏ i, jacobiWeight a b (w i)
    let U := finitePowerSum 1 w
    let v := w first
    have hv := hw.2 first
    have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => (jacobiWeight_pos (hw.2 i)).le
    have hU : 0 ≤ U := nonneg_finitePowerSum 1 w fun i => (hw.2 i).1.le
    have hSummand : v⁻¹ ≤ U := by
      simp only [U, finitePowerSum, pow_one]
      exact Finset.single_le_sum (fun i _ => inv_nonneg.mpr (hw.2 i).1.le) (Finset.mem_univ first)
    have hSum : U ≤ (N : ℝ) * v⁻¹ := by
      simp only [U, finitePowerSum, pow_one]
      calc
        _ ≤ ∑ _i : Fin N, v⁻¹ := Finset.sum_le_sum fun i _ =>
          inv_anti₀ hv.1 (hw.1 (show first ≤ i from Nat.zero_le i.val))
        _ = _ := by simp
    have hExp : Real.exp (-x * (c * U)) ≤ Real.exp (-(x * c / v)) := by
      rw [Real.exp_le_exp, div_eq_mul_inv, neg_mul, neg_le_neg_iff, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hSummand (mul_nonneg hx.1.le hc.le)
    have hGpoint : G w = P * (v⁻¹ ^ k * Real.exp (-(x * c / v))) := by
      have he : first ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      dsimp only [G, P]
      rw [← Finset.prod_erase_mul _ _ he, ← Finset.prod_erase_mul _ _ he, mul_assoc]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        simp only [f, ite_eq_right (Finset.mem_erase.mp hi).1]
      · rw [show f first (w first) = tiltedEndpointWeight a b k (x * c) v by simp [f, v]]
        simp only [tiltedEndpointWeight, jacobiWeight]
        change v ^ (a - (k : ℝ)) * (1 - v) ^ b * Real.exp (-(x * c / v)) =
          v ^ a * (1 - v) ^ b * (v⁻¹ ^ k * Real.exp (-(x * c / v)))
        rw [← Real.rpow_natCast v⁻¹ k, Real.inv_rpow hv.1.le, Real.rpow_sub hv.1, div_eq_mul_inv]
        ring
    have hYw : Y w = c * U := rfl
    calc
      _ ≤ P * F w := by
        rw [realJacobiDensity, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg hP
          (mul_nonneg (pow_nonneg (mul_nonneg hc.le hU) _) (Real.exp_nonneg _)))
          (vandermonde_sq_le_one_of_mem_jacobiBox hw.2)
      _ ≤ P * ((c * ((N : ℝ) * v⁻¹)) ^ k * Real.exp (-(x * c / v))) := by
        dsimp only [F]
        rw [hYw]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (mul_nonneg hc.le hU) (mul_le_mul_of_nonneg_left hSum hc.le) k)
            hExp (Real.exp_nonneg _) (pow_nonneg (mul_nonneg hc.le
              (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hv.1.le))) _)) hP
      _ = A * G w := by rw [hGpoint, ← mul_assoc c, mul_pow]; dsimp only [A]; ring
  have hRaw : IntegrableOn (fun w => realJacobiDensity N a b w * F w) (jacobiChamber N) := by
    have hGRestrict : IntegrableOn G (jacobiChamber N) := by
      rw [IntegrableOn, ← jacobiBoxMeasure_restrict_monotone]
      exact hGI.integrableOn
    have hMeas : Measurable (fun w => realJacobiDensity N a b w * F w) :=
      (measurable_realJacobiDensity N a b).mul
        ((hY.pow_const k).mul (Real.continuous_exp.measurable.comp (hY.const_mul (-x))))
    apply (hGRestrict.const_mul A).mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (realJacobiDensity_nonneg_of_mem hw)
      (mul_nonneg (pow_nonneg (mul_nonneg hc.le (nonneg_finitePowerSum _ _ fun i => (hw.2 i).1.le)) _)
        (Real.exp_nonneg _)))]
    exact hPoint w hw
  have hRawBound : (∫ w in jacobiChamber N, realJacobiDensity N a b w * F w) ≤
      (A * (W * L)) * rho a k x := by
    calc
      _ ≤ ∫ w in jacobiChamber N, A * G w := by
        have hGRestrict : IntegrableOn G (jacobiChamber N) := by
          rw [IntegrableOn, ← jacobiBoxMeasure_restrict_monotone]
          exact hGI.integrableOn
        exact setIntegral_mono_on hRaw (hGRestrict.const_mul A) (measurableSet_jacobiChamber N) hPoint
      _ ≤ A * ∫ w, G w ∂jacobiBoxMeasure N := by
        rw [← jacobiBoxMeasure_restrict_monotone, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hGI hG₀) hA
      _ = A * (W * ∫ v, tiltedEndpointWeight a b k (x * c) v ∂jacobiBaseMeasure) := by rw [hGexact]
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound hW) hA
  have hLExact : jacobiLaplaceAtHalf N a b = laplace (jacobiLaw N a b) Y := by
    simp only [jacobiLaplaceAtHalf, hYexact]
  rw [hLExact, iteratedDeriv_laplace hY hY0 k hx.1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  change ‖∫ w, F w ∂jacobiLaw N a b‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg_of_ae hF₀), integral_jacobiLaw_eq_raw]
  exact (mul_le_mul_of_nonneg_left hRawBound hZ).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (rho_nonneg a k hx.1.le))

private theorem time_mul_rho_succ_le (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    x * rho a (k + 1) x ≤ rho a k x := by
  have hp : x * x ^ (a + 1 - ((k + 1 : ℕ) : ℝ)) = x ^ (a + 1 - (k : ℝ)) := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  change x * (1 + x ^ (a + 1 - ((k + 1 : ℕ) : ℝ)) * rhoLogFactor a x) ≤
    1 + x ^ (a + 1 - (k : ℝ)) * rhoLogFactor a x
  rw [mul_add, mul_one, ← mul_assoc, hp]
  exact add_le_add_left hx₁ _

private theorem iteratedDeriv_time_mul_succ {F : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (hF : ContDiffAt ℝ (k + 1 : ℕ) F x) :
    iteratedDeriv (k + 1) (fun y => y * F y) x =
      x * iteratedDeriv (k + 1) F x + (k + 1 : ℝ) * iteratedDeriv k F x := by
  change iteratedDeriv (k + 1) (fun y => (id : ℝ → ℝ) y * F y) x = _
  rw [iteratedDeriv_fun_mul contDiffAt_id hF, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [iteratedDeriv_id, Nat.choose_one_right, add_comm]

private theorem exists_iteratedDeriv_time_mul_deriv_le_rho {a : ℝ} {s : Set ℝ} {L : ℝ → ℝ}
    (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1) (hL : ∀ x ∈ s, AnalyticAt ℝ L x)
    (hB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k L x‖ ≤ K * rho a k x) :
    ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => y * deriv L y) x‖ ≤ K * rho a k x := by
  rintro (_ | k)
  · obtain ⟨K, hK, hKbound⟩ := hB 1
    refine ⟨K, hK, fun x hx => ?_⟩
    rw [iteratedDeriv_zero, norm_mul, Real.norm_of_nonneg (hs x hx).1.le]
    have h := hKbound x hx
    rw [iteratedDeriv_one] at h
    calc
      _ ≤ x * (K * rho a 1 x) := mul_le_mul_of_nonneg_left h (hs x hx).1.le
      _ = K * (x * rho a (0 + 1) x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (time_mul_rho_succ_le a 0 (hs x hx).1 (hs x hx).2) hK.le
  · obtain ⟨P, hP, hPbound⟩ := hB (k + 1 + 1)
    obtain ⟨Q, hQ, hQbound⟩ := hB (k + 1)
    refine ⟨P + (k + 1 : ℝ) * Q, by positivity, fun x hx => ?_⟩
    rw [iteratedDeriv_time_mul_succ (hL x hx).deriv.contDiffAt, ← iteratedDeriv_succ',
      ← iteratedDeriv_succ']
    have hxc : 0 ≤ x := (hs x hx).1.le
    have hj : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    calc
      _ ≤ ‖x * iteratedDeriv (k + 1 + 1) L x‖ + ‖(k + 1 : ℝ) * iteratedDeriv (k + 1) L x‖ :=
        norm_add_le _ _
      _ ≤ x * (P * rho a (k + 1 + 1) x) + (k + 1 : ℝ) * (Q * rho a (k + 1) x) := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hxc, Real.norm_of_nonneg hj]
        exact add_le_add (mul_le_mul_of_nonneg_left (hPbound x hx) hxc)
          (mul_le_mul_of_nonneg_left (hQbound x hx) hj)
      _ ≤ _ := by
        have ht := mul_le_mul_of_nonneg_left (time_mul_rho_succ_le a (k + 1) (hs x hx).1 (hs x hx).2) hP.le
        linarith only [ht]

private theorem exists_iteratedDeriv_laplaceLogSigma_le_rho {a d : ℝ} {L : ℝ → ℝ}
    (ha : -1 < a) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hL : ∀ x > (0 : ℝ), AnalyticAt ℝ L x ∧ 0 < L x)
    (hZero : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hLB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 d, ‖iteratedDeriv k L x‖ ≤ K * rho a k x) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      ‖iteratedDeriv k (laplaceLogSigma L) x‖ ≤ K * rho a k x := by
  have hSmallEvent : {x : ℝ | L x ∈ Ioo (1 / 2) (3 / 2)} ∈ 𝓝[>] (0 : ℝ) :=
    hZero.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨ε, hε, hSub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hSmallEvent
  let δ := min d (ε / 2)
  have hδ : 0 < δ := lt_min hd (half_pos hε)
  have hδd : δ ≤ d := min_le_left _ _
  have hδε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let s : Set ℝ := Ioc 0 δ
  have hs (x : ℝ) (hx : x ∈ s) : 0 < x ∧ x ≤ 1 := ⟨hx.1, hx.2.trans (hδd.trans hd₁)⟩
  let b (x : ℝ) := x * deriv L x
  let M : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let P (x : ℝ) := 1 - L x
  let Q (x : ℝ) := M (P x)
  have hS (x : ℝ) (hx : x ∈ s) : AnalyticAt ℝ L x := (hL x hx.1).1
  have hP (x : ℝ) (hx : x ∈ s) : AnalyticAt ℝ P x := analyticAt_const.sub (hS x hx)
  have hQ (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ Q x := ((M.analyticAt (P x)).comp (hP x hx)).contDiffAt
  have hb (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ b x :=
    (analyticAt_id.mul (hS x hx).deriv).contDiffAt
  have hLB' (k : ℕ) : ∃ K > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k L x‖ ≤ K * rho a k x := by
    obtain ⟨K, hK, hBound⟩ := hLB k
    exact ⟨K, hK, fun x hx => hBound x ⟨hx.1, hx.2.trans hδd⟩⟩
  have hNeg (k : ℕ) : ∃ K > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k (fun y => -L y) x‖ ≤ K * rho a k x := by
    obtain ⟨K, hK, hBound⟩ := hLB' k
    exact ⟨K, hK, fun x hx => by simpa only [iteratedDeriv_fun_neg, norm_neg] using hBound x hx⟩
  have hPB (k : ℕ) : ∃ K > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k P x‖ ≤ K * rho a k x := by
    simpa only [P, sub_eq_add_neg] using
      exists_iteratedDeriv_const_add_rho_bound (1 : ℝ) (fun x hx => (hs x hx).1.le) hNeg k
  have hQB := exists_iteratedDeriv_clm_comp_rho_bound M (fun x hx => (hs x hx).1.le)
    (fun x hx => (hP x hx).contDiffAt) hPB
  have hbB := exists_iteratedDeriv_time_mul_deriv_le_rho hs hS hLB'
  have hsmall' (x : ℝ) (hx : x ∈ Ioc 0 ε) : ‖Q x‖ ≤ 1 / 2 := by
    have hl := hSub hx
    change L x ∈ Ioo (1 / 2) (3 / 2) at hl
    apply (ContinuousLinearMap.opNorm_lsmul_apply_le (𝕜 := ℝ) (E := ℝ) (P x)).trans
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp only [P]; linarith [hl.2], by dsimp only [P]; linarith [hl.1]⟩
  have hsmall (x : ℝ) (hx : x ∈ s) : ‖Q x‖ ≤ 1 / 2 := hsmall' x ⟨hx.1, hx.2.trans hδε.le⟩
  have hSol (x : ℝ) (hx : x ∈ Ioc 0 ε) : laplaceLogSigma L x = smallNormSolution (Q x) (b x) := by
    obtain ⟨hA, hPos⟩ := hL x hx.1
    apply smallNormSolution_unique (Q x) ((hsmall' x hx).trans_lt (by norm_num))
    have hSig : laplaceLogSigma L x = b x / L x := by
      unfold laplaceLogSigma
      rw [deriv.log hA.differentiableAt hPos.ne']
      simp only [b, mul_div_assoc]
    rw [hSig]
    change b x / L x = b x + (1 - L x) * (b x / L x)
    field_simp [hPos.ne']
    ring
  have h := exists_iteratedDeriv_smallNormSolution_rho_bound ha hs hQ hb hsmall hQB hbB
  refine ⟨δ, hδ, hδd, fun k => ?_⟩
  obtain ⟨K, hK, hBound⟩ := h k
  refine ⟨K, hK, fun x hx => ?_⟩
  have hEq : laplaceLogSigma L =ᶠ[𝓝 x] fun y => smallNormSolution (Q y) (b y) := by
    filter_upwards [Ioo_mem_nhds hx.1 (hx.2.trans_lt hδε)] with y hy
    exact hSol y ⟨hy.1, hy.2.le⟩
  rw [hEq.iteratedDeriv_eq k]
  exact hBound x hx

private theorem jacobiHalfTransform_regular {N : ℕ} {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    (∀ x > (0 : ℝ), AnalyticAt ℝ (jacobiLaplaceAtHalf N a b) x ∧ 0 < jacobiLaplaceAtHalf N a b x) ∧
    Tendsto (jacobiLaplaceAtHalf N a b) (𝓝[>] 0) (𝓝 1) := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  let c : ℝ := ((N : ℝ) ^ 2 * 2)⁻¹
  let Y (w : Fin N → ℝ) := c * finitePowerSum 1 w
  have hY : Measurable Y := (measurable_finitePowerSum N 1).const_mul c
  have hY0 : 0 ≤ᵐ[jacobiLaw N a b] Y := (ae_jacobiLaw_strictMono_pos N a b).mono fun w hw =>
    mul_nonneg (by positivity) (nonneg_finitePowerSum _ _ fun i => (hw.2 i).le)
  have hYexact (w : Fin N → ℝ) : jacobiInverseSum w / 2 = Y w := by
    simp only [jacobiInverseSum, Y, scaledJacobiPowerSum_eq, Nat.mul_one, c, div_eq_mul_inv, mul_inv_rev]
    ring
  have hLExact : jacobiLaplaceAtHalf N a b = laplace (jacobiLaw N a b) Y := by
    simp only [jacobiLaplaceAtHalf, hYexact]
  rw [hLExact]
  refine ⟨fun x hx => analyticAt_positiveLaplace hY hY0 hx, ?_⟩
  have h := (continuousOn_laplace_nonneg hY hY0 0 (le_refl 0)).mono Ioi_subset_Ici_self
  have h0 : laplace (jacobiLaw N a b) Y 0 = 1 := by simp [laplace, measureReal_def]
  rw [← h0]
  exact h

/-- Small-time bounds for the actual finite-rank logarithmic derivative on a
common time interval for every derivative order of a fixed rank. -/
theorem exists_iteratedDeriv_jacobiLaplaceLogSigma_le_rho {N : ℕ} {a b : ℝ}
    (hN : 0 < N) (ha : -1 < a) (hb : -1 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.exp (-1) ∧ ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      ‖iteratedDeriv k (laplaceLogSigma (jacobiLaplaceAtHalf N a b)) x‖ ≤ K * rho a k x := by
  obtain ⟨hL, hZero⟩ := jacobiHalfTransform_regular (N := N) ha hb
  exact exists_iteratedDeriv_laplaceLogSigma_le_rho ha (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by norm_num)) hL hZero
    (fun k => exists_norm_iteratedDeriv_jacobiLaplaceAtHalf_le_rho N k hN ha hb)

/-- The exact Section 6 correction has its endpoint majorant at a fixed
positive rank. Any prescribed finite upper time is allowed, by continuity
on the compact interval left over after proving the endpoint estimate. -/
theorem exists_iteratedDeriv_fixedJacobiCorrection_le_rho {N : ℕ} {a b r : ℝ}
    {σ : ℝ → ℝ} (hN : 0 < N) (ha : -1 < a) (hb : -1 < b)
    (hσ : IsModelSigma a σ) (j : ℕ) :
    ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 r,
      |iteratedDeriv j
          (fun y => deriv (laplaceLogSigma (jacobiLaplaceAtHalf N a b)) y -
            deriv (fun u => σ u + u) y) x| ≤ K * rho a (j + 1) x := by
  let G := laplaceLogSigma (jacobiLaplaceAtHalf N a b)
  let S (x : ℝ) := σ x + x
  let f (x : ℝ) := deriv G x - deriv S x
  have hG (x : ℝ) (hx : 0 < x) : AnalyticAt ℝ G x := by
    obtain ⟨hL, _⟩ := jacobiHalfTransform_regular (N := N) ha hb
    exact analyticAt_laplaceLogSigma (hL x hx).1 (hL x hx).2
  have hS (x : ℝ) (hx : 0 < x) : AnalyticAt ℝ S x :=
    (hσ.analyticOnNhd ha x hx).add analyticAt_id
  have hf : AnalyticOnNhd ℝ f (Ioi 0) := fun x hx => (hG x hx).deriv.sub (hS x hx).deriv
  obtain ⟨δ₁, hδ₁, _, hGB⟩ := exists_iteratedDeriv_jacobiLaplaceLogSigma_le_rho hN ha hb
  obtain ⟨δ₂, hδ₂, _, hSB⟩ := hσ.exists_centered_iteratedDeriv_rho_bound ha
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨A, hA, hAB⟩ := hGB (j + 1)
  obtain ⟨B, hB, hBB⟩ := hSB (j + 1)
  have hSmall (x : ℝ) (hx : x ∈ Ioc 0 δ) : |iteratedDeriv j f x| ≤ (A + B) * rho a (j + 1) x := by
    change |iteratedDeriv j (fun y => deriv G y - deriv S y) x| ≤ _
    rw [iteratedDeriv_fun_sub (hG x hx.1).deriv.contDiffAt (hS x hx.1).deriv.contDiffAt,
      ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add
      (by simpa only [G, Real.norm_eq_abs] using hAB x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩)
      (hBB x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩))
  have hCont : ContinuousOn (fun x => |iteratedDeriv j f x|) (Icc δ r) := by
    rw [iteratedDeriv_eq_iterate]
    exact ((hf.iterated_deriv j).continuousOn.mono (fun _ hx => hδ.trans_le hx.1)).abs
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hCont
  let K := A + B + max M 0
  refine ⟨K, by dsimp only [K]; positivity, fun x hx => ?_⟩
  change |iteratedDeriv j f x| ≤ _
  by_cases hxd : x ≤ δ
  · exact (hSmall x ⟨hx.1, hxd⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_max_right M 0))
        (rho_nonneg a (j + 1) hx.1.le))
  · have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
    have hMK : M ≤ K := (le_max_left _ _).trans (le_add_of_nonneg_left (add_nonneg hA.le hB.le))
    exact (hM ⟨x, ⟨le_of_not_ge hxd, hx.2⟩, rfl⟩).trans
      (hMK.trans (le_mul_of_one_le_right hK₀ (rho_one_le a (j + 1) hx.1.le)))

/-- Finitely many positive ranks can be absorbed into a large-rank correction
bound without changing the time interval or the prescribed positive threshold. -/
theorem extend_fixedJacobiCorrection_bound_to_ranks {a b r : ℝ} {σ : ℝ → ℝ}
    (ha : -1 < a) (hb : -1 < b) (hσ : IsModelSigma a σ) (j : ℕ) {N₀ M : ℕ}
    (hN₀ : 0 < N₀) :
    let f := fun N y => deriv (laplaceLogSigma (jacobiLaplaceAtHalf N a b)) y -
      deriv (fun u => σ u + u) y
    (∃ C > (0 : ℝ), ∀ N ≥ M, ∀ x ∈ Ioc 0 r,
      |iteratedDeriv j (f N) x| ≤ C * (rho a (j + 1) x / (N : ℝ)) * (1 + 1 / (N : ℝ))) →
    ∃ C > (0 : ℝ), ∀ N ≥ N₀, ∀ x ∈ Ioc 0 r,
      |iteratedDeriv j (f N) x| ≤ C * (rho a (j + 1) x / (N : ℝ)) * (1 + 1 / (N : ℝ)) := by
  let f := fun N y => deriv (laplaceLogSigma (jacobiLaplaceAtHalf N a b)) y -
    deriv (fun u => σ u + u) y
  dsimp only
  rintro ⟨C, hC, hMain⟩
  have hFixed (N : ℕ) : ∃ K ≥ (0 : ℝ), ∀ x ∈ Ioc 0 r,
      0 < N → |iteratedDeriv j (f N) x| ≤ K * rho a (j + 1) x := by
    by_cases hN : 0 < N
    · obtain ⟨K, hK, hB⟩ := exists_iteratedDeriv_fixedJacobiCorrection_le_rho
        (r := r) hN ha hb hσ j
      exact ⟨K, hK.le, fun x hx _ => hB x hx⟩
    · exact ⟨0, le_rfl, fun _ _ h => (hN h).elim⟩
  choose K hK hB using hFixed
  let B : ℝ := ∑ N ∈ Finset.range M, K N
  let C₁ : ℝ := C + (M : ℝ) * B
  have hB₀ : 0 ≤ B := Finset.sum_nonneg fun N _ => hK N
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hCC : C ≤ C₁ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hB₀)
  refine ⟨C₁, hC₁, fun N hN x hx => ?_⟩
  have hNp : 0 < N := hN₀.trans_le hN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hNp
  have hρ := rho_nonneg a (j + 1) hx.1.le
  have hDiv : 0 ≤ rho a (j + 1) x / (N : ℝ) := div_nonneg hρ hNr.le
  have hFactor : 1 ≤ 1 + 1 / (N : ℝ) := le_add_of_nonneg_right (by positivity)
  by_cases hM : M ≤ N
  · exact (hMain N hM x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC hDiv) (zero_le_one.trans hFactor))
  · have hNM : N < M := lt_of_not_ge hM
    have hKN : K N ≤ B := Finset.single_le_sum (fun n _ => hK n) (Finset.mem_range.mpr hNM)
    have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM.le
    change |iteratedDeriv j (f N) x| ≤ _
    calc
      _ ≤ K N * rho a (j + 1) x := hB N x hx hNp
      _ ≤ B * rho a (j + 1) x := mul_le_mul_of_nonneg_right hKN hρ
      _ = ((N : ℝ) * B) * (rho a (j + 1) x / (N : ℝ)) := by
        field_simp [hNr.ne']
      _ ≤ ((M : ℝ) * B) * (rho a (j + 1) x / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNM' hB₀) hDiv
      _ ≤ C₁ * (rho a (j + 1) x / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hDiv
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hC₁.le hDiv) hFactor

end PainleveOrthogonalSymplectic
