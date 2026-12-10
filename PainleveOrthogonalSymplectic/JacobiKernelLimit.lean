module

public import PainleveOrthogonalSymplectic.Statements
public import SymplecticOrthogonal.JacobiProjectionLimit
import all SymplecticOrthogonal.JacobiProjectionLimit
import all InverseWishart.LaguerreHardEdge
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The compact hard-edge kernel limit for every Jacobi shape above `-1`.
The checked Jacobi projection argument at the pinned donor commit supplies the
polynomial limits and their mesh representation. For negative mesh exponents
we retain an integrable power singularity and treat degree zero separately. -/

open Filter Finset MeasureTheory Set SymplecticOrthogonal
open scoped BigOperators Topology

open private meshIndex meshPoint measurable_meshIndex meshPoint_bounds
  from InverseWishart.LaguerreHardEdge
open private shiftedMeshIndex tendsto_shiftedMeshIndex shiftedMesh_fraction_lim
  shiftedMesh_fraction_mem integral_shiftedMeshIndex jacobiMehlerHeine_bound
  regularJacobiProjectionTerm regularJacobiLimitIntegrand scaledJacobiWeightFactor
  sqrt_jacobiWeight_scaled jacobiPolynomialTerm regularJacobiProjectionTerm_eq
  tendsto_div_rankSq tendsto_scaledJacobiWeightFactor
  from SymplecticOrthogonal.JacobiProjectionLimit

namespace PainleveOrthogonalSymplectic

noncomputable section

private def positiveDegreeTerm (a b : ℝ) (N : ℕ) (x y : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else regularJacobiProjectionTerm a b N x y n

private theorem shiftedMesh_fraction_lower {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hj : shiftedMeshIndex N t ≠ 0) :
    t / 2 ≤ (shiftedMeshIndex N t : ℝ) / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hj' : meshIndex N t ≤ 2 * shiftedMeshIndex N t := by
    unfold shiftedMeshIndex at *
    omega
  have hm : (meshIndex N t : ℝ) / (N : ℝ) ≤
      (2 * (shiftedMeshIndex N t : ℝ)) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hj') hN'.le
  have ht' := (meshPoint_bounds N hN ht).1.trans hm
  rw [mul_div_assoc] at ht'
  linarith

private theorem shiftedMesh_rpow_bound (p : ℝ) {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hj : shiftedMeshIndex N t ≠ 0) :
    ((shiftedMeshIndex N t : ℝ) / (N : ℝ)) ^ p ≤
      ((1 / 2 : ℝ) ^ min 0 p) * t ^ min 0 p := by
  have hqt := shiftedMesh_fraction_lower hN ht hj
  have hq₀ := (half_pos ht.1).trans_le hqt
  have hq₁ := (shiftedMesh_fraction_mem hN ht).2
  calc
    _ ≤ (t / 2) ^ min 0 p :=
      (Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁ (min_le_right _ _)).trans
        (Real.rpow_le_rpow_of_nonpos (half_pos ht.1) hqt (min_le_left _ _))
    _ = _ := by
      rw [show t / 2 = (1 / 2 : ℝ) * t by ring,
        Real.mul_rpow (show (0 : ℝ) ≤ 1 / 2 by norm_num) ht.1.le]

/-- An integrable power on the positive-degree Jacobi mesh, with the degree-zero
term kept outside the sum. -/
public theorem sum_pos_nat_rpow_le (p : ℝ) (hp : -1 < p) :
    ∃ A > (0 : ℝ), ∀ N : ℕ, 0 < N →
      (∑ j ∈ (range N).erase 0, (j : ℝ) ^ p) ≤ A * (N : ℝ) ^ (p + 1) := by
  let k := min 0 p
  let A := ((1 / 2 : ℝ) ^ k) * (∫ t : ℝ in Ioc 0 1, t ^ k)
  have hk : -1 < k := lt_min (by norm_num) hp
  have ht : 0 ≤ ∫ t : ℝ in Ioc 0 1, t ^ k :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      Real.rpow_nonneg ht.1.le _)
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (by norm_num) _) ht
  refine ⟨A + 1, by linarith, fun N hN => ?_⟩
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let f (j : ℕ) := if j = 0 then 0 else ((j : ℝ) / (N : ℝ)) ^ p
  let F (t : ℝ) := f (shiftedMeshIndex N t)
  let G (t : ℝ) := ((1 / 2 : ℝ) ^ k) * t ^ k
  have hG : IntegrableOn G (Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hk).1).const_mul _
  have hF : Measurable F := (measurable_of_countable f).comp
    ((measurable_of_countable (fun j : ℕ => j - 1)).comp (measurable_meshIndex N))
  have hFG : ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖F t‖ ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases h : shiftedMeshIndex N t = 0
    · simp only [F, f, h, ite_eq_left, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg ht.1.le _)
    · simp only [F, f, ite_eq_right h]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact shiftedMesh_rpow_bound p hN ht h
  have hFI : IntegrableOn F (Ioc 0 1) := hG.mono' hF.aestronglyMeasurable hFG
  have hLe : (∫ t in Ioc 0 1, F t) ≤ ∫ t in Ioc 0 1, G t :=
    integral_mono_ae hFI hG (hFG.mono fun t ht => (le_abs_self _).trans ht)
  have hMesh : (∫ t in Ioc 0 1, F t) = (∑ j ∈ range N, f j) / (N : ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact integral_shiftedMeshIndex N hN f
  have hSum : (∑ j ∈ range N, f j) =
      (∑ j ∈ (range N).erase 0, (j : ℝ) ^ p) / (N : ℝ) ^ p := by
    rw [← sum_erase_add _ _ (mem_range.mpr hN), show f 0 = 0 by simp [f], add_zero, sum_div]
    refine sum_congr rfl fun j hj => ?_
    simp only [f, ite_eq_right (mem_erase.mp hj).1]
    exact Real.div_rpow (Nat.cast_nonneg _) hN'.le p
  rw [hMesh, hSum, div_div, ← Real.rpow_add_one hN'.ne'] at hLe
  have hIntegral : (∫ t in Ioc 0 1, G t) = A := integral_const_mul _ _
  rw [hIntegral] at hLe
  exact ((div_le_iff₀ (Real.rpow_pos_of_pos hN' _)).mp hLe).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN'.le _))

private theorem tendsto_positiveDegreeTerm (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {x y : ℕ → ℝ} {u v : ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v)) {R : ℝ}
    (hR : ∀ n, |x n| ≤ R ∧ |y n| ≤ R) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => positiveDegreeTerm a b (r n) (x n) (y n)
      (shiftedMeshIndex (r n) t)) atTop (𝓝 (regularJacobiLimitIntegrand a u v t)) := by
  have hi := (tendsto_shiftedMeshIndex ht.1).comp hr
  have hq := (shiftedMesh_fraction_lim ht).comp hr
  have hpos := hr.eventually (eventually_gt_atTop (0 : ℕ))
  have hp (z : ℕ → ℝ) (w : ℝ) (hz : Tendsto z atTop (𝓝 w)) (hRz : ∀ n, |z n| ≤ R) :
      Tendsto (fun n => jacobiMehlerHeinePolynomial a b (shiftedMeshIndex (r n) t)
        (((shiftedMeshIndex (r n) t : ℝ) / (r n : ℝ)) ^ 2 * z n)) atTop
        (𝓝 (InverseWishart.laguerreMehlerHeineLimit a (t ^ 2 * w))) := by
    have hU : TendstoUniformlyOn (fun n => jacobiMehlerHeinePolynomial a b (shiftedMeshIndex (r n) t))
        (InverseWishart.laguerreMehlerHeineLimit a) atTop {z | |z| ≤ R} := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact hi.eventually (Metric.tendstoUniformlyOn_iff.mp
        (jacobiMehlerHeine_uniform a b R ha) ε hε)
    apply hU.tendsto_comp
      (InverseWishart.continuous_laguerreMehlerHeineLimit a).continuousAt.continuousWithinAt
    refine tendsto_nhdsWithin_iff.mpr ⟨(hq.pow 2).mul hz, ?_⟩
    filter_upwards [hpos] with n hn
    obtain ⟨hq₀, hq₁⟩ := shiftedMesh_fraction_mem hn ht
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq₀ hq₁)).trans (hRz n)
  refine ((((hq.rpow_const (Or.inl ht.1.ne')).mul
    ((tendsto_jacobiEndpointSqNorm_inv_scaled ha hb).comp hi)).mul
    (hp x u hx fun n => (hR n).1)).mul (hp y v hy fun n => (hR n).2)).congr' ?_
  filter_upwards [hi.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  change 0 < shiftedMeshIndex (r n) t at hn
  simp [positiveDegreeTerm, hn.ne', regularJacobiProjectionTerm]


private theorem positiveDegreeTerm_bound (a b R : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {N : ℕ} {x y t : ℝ},
      0 < N → t ∈ Ioc (0 : ℝ) 1 → |x| ≤ R → |y| ≤ R →
      ‖positiveDegreeTerm a b N x y (shiftedMeshIndex N t)‖ ≤
        D * ((1 / 2 : ℝ) ^ min 0 (2 * a + 1)) * t ^ min 0 (2 * a + 1) := by
  obtain ⟨B, hB, hP⟩ := jacobiMehlerHeine_bound a b R ha
  obtain ⟨L, hL⟩ := (Metric.isBounded_range_of_tendsto _
    (tendsto_jacobiEndpointSqNorm_inv_scaled ha hb)).exists_norm_le
  let k := min 0 (2 * a + 1)
  let D := max L 0 * B * B
  have hD : 0 ≤ D := by positivity
  refine ⟨D, hD, fun {N x y t} hN ht hx hy => ?_⟩
  have ht₀ : 0 ≤ t := ht.1.le
  let j := shiftedMeshIndex N t
  let q := (j : ℝ) / (N : ℝ)
  by_cases hj : j = 0
  · change ‖positiveDegreeTerm a b N x y j‖ ≤ _
    simp only [hj, positiveDegreeTerm, ite_eq_left, norm_zero]
    positivity
  have hqt : t / 2 ≤ q := shiftedMesh_fraction_lower hN ht hj
  have hq₀ : 0 < q := (half_pos ht.1).trans_le hqt
  have hq₁ : q ≤ 1 := (shiftedMesh_fraction_mem hN ht).2
  have hz (z : ℝ) (hz : |z| ≤ R) : |q ^ 2 * z| ≤ R := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq₀.le hq₁)).trans hz
  have hq : ‖q ^ (2 * a + 1)‖ ≤ (t / 2) ^ k := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq₀.le _)]
    exact (Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁ (min_le_right _ _)).trans
      (Real.rpow_le_rpow_of_nonpos (half_pos ht.1) hqt (min_le_left _ _))
  have hjNorm := (hL _ (mem_range_self j)).trans (le_max_left L 0)
  have hX := hP j _ (hz x hx)
  have hY := hP j _ (hz y hy)
  change ‖positiveDegreeTerm a b N x y j‖ ≤ D * ((1 / 2 : ℝ) ^ k) * t ^ k
  simp only [positiveDegreeTerm, ite_eq_right hj, regularJacobiProjectionTerm, norm_mul]
  calc
    _ ≤ (t / 2) ^ k * max L 0 * B * B := by gcongr
    _ = _ := by
      rw [show t / 2 = t * (1 / 2 : ℝ) by ring,
        Real.mul_rpow ht₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      ring

/-- The normalized sum of positive-degree Jacobi waves converges to the Bessel
integral. The statement allows the rank and both arguments to vary. -/
private theorem tendsto_positiveDegreeSum (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {x y : ℕ → ℝ} {u v : ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v)) {R : ℝ}
    (hR : ∀ n, |x n| ≤ R ∧ |y n| ≤ R) :
    Tendsto (fun n => (∑ j ∈ range (r n), positiveDegreeTerm a b (r n) (x n) (y n) j) /
      (r n : ℝ)) atTop (𝓝 (∫ t in (0 : ℝ)..1, regularJacobiLimitIntegrand a u v t)) := by
  let F (n : ℕ) (t : ℝ) :=
    positiveDegreeTerm a b (r n) (x n) (y n) (shiftedMeshIndex (r n) t)
  have hpos := hr.eventually (eventually_gt_atTop (0 : ℕ))
  obtain ⟨D, _, hD⟩ := positiveDegreeTerm_bound a b R ha hb
  let k := min 0 (2 * a + 1)
  have hk : -1 < k := lt_min (by norm_num) (by linarith)
  have hI : Tendsto (fun n => ∫ t in (0 : ℝ)..1, F n t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, regularJacobiLimitIntegrand a u v t)) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun t => D * ((1 / 2 : ℝ) ^ k) * t ^ k)
    · exact .of_forall fun n => ((measurable_of_countable
        (positiveDegreeTerm a b (r n) (x n) (y n))).comp
        ((measurable_of_countable (fun j : ℕ => j - 1)).comp
          (measurable_meshIndex (r n)))).aestronglyMeasurable
    · filter_upwards [hpos] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hD hn ht (hR n).1 (hR n).2
    · exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hk).1).const_mul _
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        tendsto_positiveDegreeTerm a b ha hb hr hx hy hR ht
  exact hI.congr' (hpos.mono fun n hn => integral_shiftedMeshIndex (r n) hn _)

private theorem scaledJacobiKernel_eq_projectionSum (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {N : ℕ} (hN : 0 < N) (x y : InverseWishart.Positive)
    (hx : x.val / (N : ℝ) ^ 2 < 1) (hy : y.val / (N : ℝ) ^ 2 < 1) :
    scaledJacobiKernel a b N x y =
      (scaledJacobiWeightFactor a b N x.val * scaledJacobiWeightFactor a b N y.val) *
        (((∑ j ∈ range N, positiveDegreeTerm a b N x.val y.val j) / (N : ℝ)) +
          jacobiPolynomialTerm a b N x.val y.val 0 / ((N : ℝ) ^ (2 * a + 1) * N)) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let P := jacobiPolynomialTerm a b N x.val y.val
  let T := positiveDegreeTerm a b N x.val y.val
  have h0 : 0 ∈ range N := mem_range.mpr hN
  have hS : (∑ j ∈ range N, P j) = (∑ j ∈ (range N).erase 0, P j) + P 0 :=
    (sum_erase_add _ _ h0).symm
  have hT0 : T 0 = 0 := by
    simp [T, positiveDegreeTerm]
  have hT : (∑ j ∈ range N, T j) =
      (∑ j ∈ (range N).erase 0, P j) / (N : ℝ) ^ (2 * a + 1) := by
    rw [← sum_erase_add _ _ h0, hT0, add_zero, sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hj' := (mem_erase.mp hj).1
    simpa only [T, positiveDegreeTerm, ite_eq_right hj'] using
      regularJacobiProjectionTerm_eq a b hN (Nat.pos_of_ne_zero hj') x.val y.val
  let w (u : ℝ) := Real.sqrt (jacobiWeight a b (u / (N : ℝ) ^ 2))
  have hK : scaledJacobiKernel a b N x y =
      w x.val * w y.val * (∑ j ∈ range N, P j) / (N : ℝ) ^ 2 := by
    rw [scaledJacobiKernel, jacobiProjectionKernel, Fin.sum_univ_eq_sum_range (fun j =>
      jacobiWave a b (jacobiEndpointSqNorm a b) j (x.val / (N : ℝ) ^ 2) *
      jacobiWave a b (jacobiEndpointSqNorm a b) j (y.val / (N : ℝ) ^ 2)), mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold jacobiWave P jacobiPolynomialTerm w
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt (jacobiEndpointSqNorm_pos j ha hb).le]
    ring
  have hpow : (N : ℝ) ^ (2 * a + 1) * N = ((N : ℝ) ^ a * (N : ℝ) ^ a) * (N : ℝ) ^ 2 := by
    calc
      _ = (N : ℝ) ^ ((2 * a + 1) + 1) := (Real.rpow_add_one hNp.ne' (2 * a + 1)).symm
      _ = (N : ℝ) ^ ((a + a) + (2 : ℕ)) := by congr 1; push_cast; ring
      _ = _ := by rw [Real.rpow_add hNp, Real.rpow_add hNp, Real.rpow_natCast]
  change _ = _ * ((∑ j ∈ range N, T j) / (N : ℝ) + P 0 / _)
  rw [hK, hS, hT]
  dsimp only [w]
  rw [sqrt_jacobiWeight_scaled a b hN x.property hx,
    sqrt_jacobiWeight_scaled a b hN y.property hy, div_mul_div_comm, div_div, hpow, ← add_div]
  ring

private theorem quarterBesselKernel_eq_projectionIntegral (a : ℝ) (ha : -1 < a)
    (x y : InverseWishart.Positive) :
    quarterBesselKernel a x y =
      (x.val ^ (a / 2) * y.val ^ (a / 2)) *
        ∫ t in (0 : ℝ)..1, regularJacobiLimitIntegrand a x.val y.val t := by
  let g (u : ℝ) := u ^ a * InverseWishart.laguerreMehlerHeineLimit a (u * x.val) *
    InverseWishart.laguerreMehlerHeineLimit a (u * y.val)
  have hi : (∫ t in (0 : ℝ)..1, regularJacobiLimitIntegrand a x.val y.val t) = ∫ t in (0 : ℝ)..1, g t := by
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1)
      (f := fun t : ℝ => t ^ 2) (f' := fun t : ℝ => 2 * t) (g := g)
      (continuous_id.pow 2).continuousOn
      (fun t _ => by simpa using (hasDerivAt_id' t).fun_pow 2)
      (fun t ht => mul_nonneg (by norm_num) (by simpa using ht.1.le))
    norm_num only [zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, Function.comp_apply] at h
    refine (intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_).trans h
    dsimp [g, regularJacobiLimitIntegrand]
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le, Nat.cast_ofNat,
      Real.rpow_add_one ht.1.ne' (2 * a)]
    ring
  rw [hi, quarterBesselKernel, InverseWishart.besselKernel_eq_integral_mehlerHeine a ha]
  have hloc (z : InverseWishart.Positive) : 4 * z.val / 4 = z.val := by ring
  simp only [hloc]
  change 4 * (_ / 4 * (∫ t in (0 : ℝ)..1, g t)) = _
  ring

private theorem tendsto_jacobiDegreeZero (a b : ℝ) (ha : -1 < a)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (x y : ℕ → ℝ) :
    Tendsto (fun n => jacobiPolynomialTerm a b (r n) (x n) (y n) 0 /
      ((r n : ℝ) ^ (2 * a + 1) * r n)) atTop (𝓝 0) := by
  have eval_zero (t : ℝ) : (jacobiEndpointPolynomial a b 0).eval t = (Real.Gamma (a + 1))⁻¹ := by
    simp [jacobiEndpointPolynomial, jacobiEndpointCoefficient]
  have hR : Tendsto (fun n => (r n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have ht := (tendsto_rpow_atTop (show 0 < 2 * a + 2 by linarith)).comp hR
  have hden : Tendsto (fun n => (r n : ℝ) ^ (2 * a + 1) * r n) atTop atTop := by
    refine ht.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
    change (r n : ℝ) ^ (2 * a + 2) = (r n : ℝ) ^ (2 * a + 1) * r n
    rw [← Real.rpow_add_one (Nat.cast_ne_zero.mpr hn.ne')]
    congr 1
    ring
  simp_rw [jacobiPolynomialTerm, eval_zero]
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp hden).const_mul
    ((Real.Gamma (a + 1))⁻¹ * (Real.Gamma (a + 1))⁻¹ / jacobiEndpointSqNorm a b 0)

private theorem tendsto_scaledJacobiKernel_on_seq (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {p : ℕ → InverseWishart.Positive × InverseWishart.Positive} {q : InverseWishart.Positive × InverseWishart.Positive}
    (hp : Tendsto p atTop (𝓝 q)) {R : ℝ}
    (hR : ∀ n, |(p n).1.val| ≤ R ∧ |(p n).2.val| ≤ R) :
    Tendsto (fun n => scaledJacobiKernel a b (r n) (p n).1 (p n).2) atTop
      (𝓝 (quarterBesselKernel a q.1 q.2)) := by
  have hx := (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hp
  have hy := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hp
  have hw := (tendsto_scaledJacobiWeightFactor a b hr q.1.property hx).mul
    (tendsto_scaledJacobiWeightFactor a b hr q.2.property hy)
  have hs := tendsto_positiveDegreeSum a b ha hb hr hx hy hR
  have h0 := tendsto_jacobiDegreeZero a b ha hr (fun n => (p n).1.val) (fun n => (p n).2.val)
  have h := hw.mul (hs.add h0)
  simp only [Function.comp_apply] at h
  rw [add_zero, ← quarterBesselKernel_eq_projectionIntegral a ha] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℕ)),
    (tendsto_order.mp (tendsto_div_rankSq hr hx)).2 1 zero_lt_one,
    (tendsto_order.mp (tendsto_div_rankSq hr hy)).2 1 zero_lt_one] with n hn hx₁ hy₁
  exact (scaledJacobiKernel_eq_projectionSum a b ha hb hn (p n).1 (p n).2 hx₁ hy₁).symm

private theorem tendsto_quarterBesselKernel_on_seq (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {p : ℕ → InverseWishart.Positive × InverseWishart.Positive} {q : InverseWishart.Positive × InverseWishart.Positive}
    (hp : Tendsto p atTop (𝓝 q)) {R : ℝ}
    (hR : ∀ n, |(p n).1.val| ≤ R ∧ |(p n).2.val| ≤ R) :
    Tendsto (fun n => quarterBesselKernel a (p n).1 (p n).2) atTop (𝓝 (quarterBesselKernel a q.1 q.2)) := by
  have hlevel (n : ℕ) : ∃ N : ℕ, n ≤ N ∧
      dist (quarterBesselKernel a (p n).1 (p n).2) (scaledJacobiKernel a b N (p n).1 (p n).2) <
        1 / ((n : ℝ) + 1) := by
    have h := tendsto_scaledJacobiKernel_on_seq a b ha hb tendsto_id
      (p := fun _ => p n) tendsto_const_nhds (fun _ => hR n)
    have hclose := Metric.tendsto_nhds.mp h (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨N, hN, hdist⟩ := ((eventually_ge_atTop n).and hclose).exists
    exact ⟨N, hN, by rw [dist_comm]; exact hdist⟩
  choose r hr hclose using hlevel
  have hrt : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  have hscaled := tendsto_scaledJacobiKernel_on_seq a b ha hb hrt hp hR
  have hbound : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simp only [one_div]
    change Tendsto ((fun z : ℝ => z⁻¹) ∘ (fun n : ℕ => (n : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp h
  have hdist : Tendsto (fun n => dist (quarterBesselKernel a (p n).1 (p n).2)
      (scaledJacobiKernel a b (r n) (p n).1 (p n).2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ => dist_nonneg) (fun n => (hclose n).le)
  exact tendsto_iff_dist_tendsto_zero.mpr <| by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => dist (quarterBesselKernel a (p n).1 (p n).2)
          (scaledJacobiKernel a b (r n) (p n).1 (p n).2) +
        dist (scaledJacobiKernel a b (r n) (p n).1 (p n).2) (quarterBesselKernel a q.1 q.2))
          atTop (𝓝 0) by simpa only [add_zero] using hdist.add (tendsto_iff_dist_tendsto_zero.mp hscaled))
      (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _)

/-- Local uniform convergence, including diagonal entries, at the Jacobi
hard edge with the quarter-scale Bessel normalization. -/
public theorem jacobiHardEdge_quarter_uniform (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {C : Set (InverseWishart.Positive × InverseWishart.Positive)} (hC : IsCompact C) :
    TendstoUniformlyOn (fun N p => scaledJacobiKernel a b N p.1 p.2)
      (fun p => quarterBesselKernel a p.1 p.2) atTop C := by
  obtain ⟨R₁, hR₁⟩ := hC.bddAbove_image
    (continuous_subtype_val.comp continuous_fst).abs.continuousOn
  obtain ⟨R₂, hR₂⟩ := hC.bddAbove_image
    (continuous_subtype_val.comp continuous_snd).abs.continuousOn
  let R := max R₁ R₂
  have hR (p : InverseWishart.Positive × InverseWishart.Positive) (hp : p ∈ C) :
      |p.1.val| ≤ R ∧ |p.2.val| ≤ R :=
    ⟨(hR₁ (mem_image_of_mem _ hp)).trans (le_max_left _ _),
      (hR₂ (mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  have hfreq : ∃ᶠ n in atTop, ∃ p ∈ C,
      ε ≤ dist (quarterBesselKernel a p.1 p.2) (scaledJacobiKernel a b n p.1 p.2) := by
    intro he
    apply hn
    filter_upwards [he] with n hn p hp
    exact lt_of_not_ge (fun h => hn ⟨p, hp, h⟩)
  obtain ⟨r, hr, hbad⟩ := exists_seq_forall_of_frequently hfreq
  choose p hpC hbad using hbad
  obtain ⟨q, _, σ, hσ, hp⟩ := hC.tendsto_subseq hpC
  have hRC (n : ℕ) := hR (p (σ n)) (hpC (σ n))
  have hf := tendsto_scaledJacobiKernel_on_seq a b ha hb (hr.comp hσ.tendsto_atTop) hp hRC
  have hlim := tendsto_quarterBesselKernel_on_seq a b ha hb hp hRC
  have hdist := hlim.dist hf
  rw [dist_self] at hdist
  exact hε.not_ge (ge_of_tendsto' hdist (fun n => hbad (σ n)))

/-- The limit is continuous on the positive quadrant for every admissible shape. -/
public theorem continuous_quarterBesselKernel_all (a : ℝ) (ha : -1 < a) :
    Continuous (fun p : InverseWishart.Positive × InverseWishart.Positive =>
      quarterBesselKernel a p.1 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro q p hp
  have hx := (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hp
  have hy := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hp
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_range_of_tendsto _ hx).exists_norm_le
  obtain ⟨R₂, hR₂⟩ := (Metric.isBounded_range_of_tendsto _ hy).exists_norm_le
  apply tendsto_quarterBesselKernel_on_seq a 0 ha (by norm_num) hp (R := max R₁ R₂)
  intro n
  exact ⟨(hR₁ _ (mem_range_self n)).trans (le_max_left _ _),
    (hR₂ _ (mem_range_self n)).trans (le_max_right _ _)⟩

/-- Pointwise form at the positive coordinates of the donor kernel. -/
public theorem tendsto_scaledJacobiKernel_all (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (x y : InverseWishart.Positive) :
    Tendsto (fun N => scaledJacobiKernel a b N x y) atTop (𝓝 (quarterBesselKernel a x y)) :=
  tendsto_scaledJacobiKernel_on_seq a b ha hb tendsto_id
    (p := fun _ => (x, y)) tendsto_const_nhds (R := max |x.val| |y.val|)
    (fun _ => ⟨le_max_left _ _, le_max_right _ _⟩)


private def quarterCoordinate (x : InverseWishart.Positive) : InverseWishart.Positive :=
  ⟨x.val / 4, div_pos x.property (by norm_num)⟩

private theorem standardScaledJacobiKernel_eq_quarter (N : ℕ) (a b : ℝ)
    (x y : InverseWishart.Positive) :
    standardScaledJacobiKernel N a b x y =
      scaledJacobiKernel a b N (quarterCoordinate x) (quarterCoordinate y) / 4 := by
  simp only [standardScaledJacobiKernel, jacobiKernel, scaledJacobiKernel, quarterCoordinate,
    div_div, mul_comm (4 : ℝ)]

private theorem besselKernel_eq_quarter (a : ℝ) (x y : InverseWishart.Positive) :
    InverseWishart.besselKernel a x y =
      quarterBesselKernel a (quarterCoordinate x) (quarterCoordinate y) / 4 := by
  unfold quarterBesselKernel
  have h (z : InverseWishart.Positive) :
      (⟨4 * (quarterCoordinate z).val, mul_pos (by norm_num) (quarterCoordinate z).property⟩ :
        InverseWishart.Positive) = z := by
    apply Subtype.ext
    change 4 * (z.val / 4) = z.val
    ring
  rw [h, h]
  ring

/-- The compact Jacobi hard-edge limit at standard Bessel coordinates. -/
public theorem jacobiHardEdgeKernelLimit : JacobiHardEdgeKernelLimit := by
  intro a b ha hb ε C _ η hη
  let T : InverseWishart.Positive × InverseWishart.Positive →
      InverseWishart.Positive × InverseWishart.Positive :=
    fun p => (quarterCoordinate p.1, quarterCoordinate p.2)
  have hc : Continuous quarterCoordinate := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div_const _
  have hT : Continuous T := (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
  have hIcc : IsCompact (Icc ε C) := by
    rw [Subtype.isCompact_iff]
    have hImage : Subtype.val '' Icc ε C = Icc ε.val C.val := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        exact ⟨⟨x, ε.property.trans_le hx.1⟩, hx, rfl⟩
    exact hImage ▸ isCompact_Icc
  have hK := (hIcc.prod hIcc).image hT
  have h := Metric.tendstoUniformlyOn_iff.mp (jacobiHardEdge_quarter_uniform a b ha hb hK)
    (4 * η) (mul_pos (by norm_num) hη)
  filter_upwards [h] with N hN x hx y hy
  have hxy := hN (T (x, y)) ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  rw [dist_comm, Real.dist_eq] at hxy
  rw [standardScaledJacobiKernel_eq_quarter, besselKernel_eq_quarter, ← sub_div, abs_div,
    abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  exact (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using hxy.le)

end

end PainleveOrthogonalSymplectic
