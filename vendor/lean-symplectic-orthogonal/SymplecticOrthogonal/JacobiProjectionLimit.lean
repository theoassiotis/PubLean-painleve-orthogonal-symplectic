module

public import SymplecticOrthogonal.BesselScale
public import SymplecticOrthogonal.JacobiOrthogonality
public import SymplecticOrthogonal.JacobiProjection
import all InverseWishart.LaguerreHardEdge
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The scaled Jacobi projection is a Riemann sum with the squared degree parameter. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

-- The mesh lemmas are generic. Reuse their checked proofs from inverse-Wishart
-- The kernel limit uses the bundled inverse-Wishart results.
open private meshIndex meshPoint measurable_meshIndex integral_meshIndex meshPoint_bounds
  tendsto_meshPoint tendsto_meshIndex from InverseWishart.LaguerreHardEdge

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private def shiftedMeshIndex (N : ℕ) (t : ℝ) : ℕ := meshIndex N t - 1

private theorem tendsto_shiftedMeshIndex {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => shiftedMeshIndex N t) atTop atTop :=
  (tendsto_sub_atTop_nat 1).comp (tendsto_meshIndex ht)

private theorem shiftedMesh_fraction_lim {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => (shiftedMeshIndex N t : ℝ) / (N : ℝ)) atTop (𝓝 t) := by
  have he := (tendsto_meshPoint ht).sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [(tendsto_meshIndex ht.1).eventually (eventually_ge_atTop (1 : ℕ))] with n hn
  simp only [shiftedMeshIndex, meshPoint, Nat.cast_sub hn, Nat.cast_one, sub_div]

private theorem shiftedMesh_fraction_mem {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    (shiftedMeshIndex N t : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  apply le_trans _ (meshPoint_bounds N hN ht).2.1
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.sub_le (meshIndex N t) 1

private theorem integral_shiftedMeshIndex (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, f (shiftedMeshIndex N t)) = (∑ j ∈ range N, f j) / (N : ℝ) := by
  simpa only [shiftedMeshIndex, Nat.add_sub_cancel] using
    integral_meshIndex N hN (fun j => f (j - 1))

private theorem continuous_jacobiMehlerHeinePolynomial (a b : ℝ) (n : ℕ) :
    Continuous (jacobiMehlerHeinePolynomial a b n) := by
  unfold jacobiMehlerHeinePolynomial
  fun_prop

private theorem jacobiMehlerHeine_bound (a b R : ℝ) (ha : -1 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n z, |z| ≤ R → ‖jacobiMehlerHeinePolynomial a b n z‖ ≤ B := by
  have hset : {z : ℝ | |z| ≤ R} = Icc (-R) R := by
    ext x
    exact abs_le (a := x) (b := R)
  have hc : IsCompact {z : ℝ | |z| ≤ R} := hset ▸ isCompact_Icc
  obtain ⟨L, hL⟩ := (hc.image (InverseWishart.continuous_laguerreMehlerHeineLimit a)).isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (jacobiMehlerHeine_uniform a b R ha) 1 zero_lt_one)
  have hfinite (n : ℕ) : ∃ A, ∀ z, |z| ≤ R → ‖jacobiMehlerHeinePolynomial a b n z‖ ≤ A := by
    obtain ⟨A, hA⟩ := (hc.image (continuous_jacobiMehlerHeinePolynomial a b n)).isBounded.exists_norm_le
    exact ⟨A, fun z hz => hA _ ⟨z, hz, rfl⟩⟩
  choose A hA using hfinite
  let B := max L 0 + 1 + ∑ n ∈ range m, max (A n) 0
  have hsum : 0 ≤ ∑ n ∈ range m, max (A n) 0 := sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨B, by dsimp [B]; positivity, fun n z hz => ?_⟩
  by_cases hn : m ≤ n
  · have hd := hm n hn z hz
    rw [dist_comm, dist_eq_norm] at hd
    have hnL := hL _ ⟨z, hz, rfl⟩
    have htri := norm_le_of_mem_closedBall (show jacobiMehlerHeinePolynomial a b n z ∈
      Metric.closedBall (InverseWishart.laguerreMehlerHeineLimit a z) 1 by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hd.le)
    dsimp [B] at *
    linarith only [htri, hnL, le_max_left L 0, hsum]
  · have hmax : max (A n) 0 ≤ ∑ j ∈ range m, max (A j) 0 :=
      single_le_sum (fun _ _ => le_max_right _ _) (mem_range.mpr (lt_of_not_ge hn))
    calc
      _ ≤ A n := hA n z hz
      _ ≤ max (A n) 0 := le_max_left _ _
      _ ≤ _ := hmax
      _ ≤ B := by dsimp [B]; linarith only [le_max_right L (0 : ℝ)]

private def regularJacobiProjectionTerm (a b : ℝ) (N : ℕ) (x y : ℝ) (n : ℕ) : ℝ :=
  let q := (n : ℝ) / (N : ℝ)
  q ^ (2 * a + 1) *
    ((jacobiEndpointSqNorm a b n)⁻¹ / (n : ℝ) ^ (2 * a + 1)) *
    jacobiMehlerHeinePolynomial a b n (q ^ 2 * x) *
    jacobiMehlerHeinePolynomial a b n (q ^ 2 * y)

private def regularJacobiLimitIntegrand (a x y t : ℝ) : ℝ :=
  t ^ (2 * a + 1) * 2 * InverseWishart.laguerreMehlerHeineLimit a (t ^ 2 * x) *
    InverseWishart.laguerreMehlerHeineLimit a (t ^ 2 * y)

private theorem tendsto_regularJacobiProjectionTerm (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {x y : ℕ → ℝ} {u v : ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v)) {R : ℝ}
    (hR : ∀ n, |x n| ≤ R ∧ |y n| ≤ R) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => regularJacobiProjectionTerm a b (r n) (x n) (y n)
      (shiftedMeshIndex (r n) t)) atTop (𝓝 (regularJacobiLimitIntegrand a u v t)) := by
  have ha' : -1 < a := by linarith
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
        (jacobiMehlerHeine_uniform a b R ha') ε hε)
    apply hU.tendsto_comp
      (InverseWishart.continuous_laguerreMehlerHeineLimit a).continuousAt.continuousWithinAt
    refine tendsto_nhdsWithin_iff.mpr ⟨(hq.pow 2).mul hz, ?_⟩
    filter_upwards [hpos] with n hn
    obtain ⟨hq₀, hq₁⟩ := shiftedMesh_fraction_mem hn ht
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq₀ hq₁)).trans (hRz n)
  exact (((hq.rpow_const (Or.inl ht.1.ne')).mul
    ((tendsto_jacobiEndpointSqNorm_inv_scaled ha' hb).comp hi)).mul
    (hp x u hx fun n => (hR n).1)).mul (hp y v hy fun n => (hR n).2)

private theorem regularJacobiProjectionTerm_bound (a b R : ℝ) (ha : 0 < a) (hb : -1 < b) :
    ∃ D : ℝ, ∀ {N n : ℕ} {x y : ℝ},
      0 ≤ (n : ℝ) / (N : ℝ) → (n : ℝ) / (N : ℝ) ≤ 1 →
      |x| ≤ R → |y| ≤ R → ‖regularJacobiProjectionTerm a b N x y n‖ ≤ D := by
  have ha' : -1 < a := by linarith
  obtain ⟨B, hB, hP⟩ := jacobiMehlerHeine_bound a b R ha'
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _
    (tendsto_jacobiEndpointSqNorm_inv_scaled ha' hb)).exists_norm_le
  refine ⟨max C 0 * B * B, fun {N n x y} hq₀ hq₁ hx hy => ?_⟩
  let q := (n : ℝ) / (N : ℝ)
  have hz (z : ℝ) (hz : |z| ≤ R) : |q ^ 2 * z| ≤ R := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq₀ hq₁)).trans hz
  have hq : ‖q ^ (2 * a + 1)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq₀ _)]
    exact Real.rpow_le_one hq₀ hq₁ (by linarith)
  have hCn := (hC _ (mem_range_self n)).trans (le_max_left C 0)
  have hX := hP n _ (hz x hx)
  have hY := hP n _ (hz y hy)
  unfold regularJacobiProjectionTerm
  simp only [norm_mul]
  calc
    _ ≤ (1 * max C 0) * B * B := by gcongr
    _ = _ := by rw [one_mul]

/-- The normalized sum of positive-degree Jacobi waves converges to the Bessel
integral. The statement allows the rank and both arguments to vary. -/
private theorem tendsto_regularJacobiProjectionSum (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {x y : ℕ → ℝ} {u v : ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v)) {R : ℝ}
    (hR : ∀ n, |x n| ≤ R ∧ |y n| ≤ R) :
    Tendsto (fun n => (∑ j ∈ range (r n), regularJacobiProjectionTerm a b (r n) (x n) (y n) j) /
      (r n : ℝ)) atTop (𝓝 (∫ t in (0 : ℝ)..1, regularJacobiLimitIntegrand a u v t)) := by
  let F (n : ℕ) (t : ℝ) :=
    regularJacobiProjectionTerm a b (r n) (x n) (y n) (shiftedMeshIndex (r n) t)
  have hpos := hr.eventually (eventually_gt_atTop (0 : ℕ))
  obtain ⟨D, hD⟩ := regularJacobiProjectionTerm_bound a b R ha hb
  have hI : Tendsto (fun n => ∫ t in (0 : ℝ)..1, F n t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, regularJacobiLimitIntegrand a u v t)) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => D)
    · exact .of_forall fun n => ((measurable_of_countable
        (regularJacobiProjectionTerm a b (r n) (x n) (y n))).comp
        ((measurable_of_countable (fun j : ℕ => j - 1)).comp
          (measurable_meshIndex (r n)))).aestronglyMeasurable
    · filter_upwards [hpos] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hq := shiftedMesh_fraction_mem hn ht
      exact hD hq.1 hq.2 (hR n).1 (hR n).2
    · exact integrableOn_const (by simp)
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        tendsto_regularJacobiProjectionTerm a b ha hb hr hx hy hR ht
  exact hI.congr' (hpos.mono fun n hn => integral_shiftedMeshIndex (r n) hn _)

/-- The finite Jacobi kernel at the positions `N² x_j`, including its density Jacobian. -/
def scaledJacobiKernel (a b : ℝ) (N : ℕ) (x y : InverseWishart.Positive) : ℝ :=
  jacobiProjectionKernel a b (jacobiEndpointSqNorm a b) N
    (x.val / (N : ℝ) ^ 2) (y.val / (N : ℝ) ^ 2) / (N : ℝ) ^ 2

private def scaledJacobiWeightFactor (a b : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  x ^ (a / 2) * (1 - x / (N : ℝ) ^ 2) ^ (b / 2)

private theorem sqrt_jacobiWeight_scaled (a b : ℝ) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : 0 < x) (hxN : x / (N : ℝ) ^ 2 < 1) :
    Real.sqrt (jacobiWeight a b (x / (N : ℝ) ^ 2)) =
      scaledJacobiWeightFactor a b N x / (N : ℝ) ^ a := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hxp : 0 ≤ x / (N : ℝ) ^ 2 := by positivity
  have hsub : 0 ≤ 1 - x / (N : ℝ) ^ 2 := sub_nonneg.mpr hxN.le
  change Real.sqrt ((x / (N : ℝ) ^ 2) ^ a * (1 - x / (N : ℝ) ^ 2) ^ b) = _
  rw [Real.sqrt_mul (Real.rpow_nonneg hxp a)]
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hxp, ← Real.rpow_mul hsub,
    show a * (1 / 2 : ℝ) = a / 2 by ring, show b * (1 / 2 : ℝ) = b / 2 by ring]
  have hpow : ((N : ℝ) ^ (2 : ℕ)) ^ (a / 2) = (N : ℝ) ^ a := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hNp.le]
    congr 1
    push_cast
    ring
  rw [Real.div_rpow hx.le (sq_nonneg (N : ℝ)) (a / 2), hpow]
  unfold scaledJacobiWeightFactor
  ring

private def jacobiPolynomialTerm (a b : ℝ) (N : ℕ) (x y : ℝ) (j : ℕ) : ℝ :=
  (jacobiEndpointPolynomial a b j).eval (x / (N : ℝ) ^ 2) *
    (jacobiEndpointPolynomial a b j).eval (y / (N : ℝ) ^ 2) / jacobiEndpointSqNorm a b j

private theorem regularJacobiProjectionTerm_eq (a b : ℝ)
    {N j : ℕ} (hN : 0 < N) (hj : 0 < j) (x y : ℝ) :
    regularJacobiProjectionTerm a b N x y j =
      jacobiPolynomialTerm a b N x y j / (N : ℝ) ^ (2 * a + 1) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hjp : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjpow : (j : ℝ) ^ (2 * a + 1) ≠ 0 := (Real.rpow_pos_of_pos hjp _).ne'
  unfold regularJacobiProjectionTerm jacobiPolynomialTerm
  simp only [jacobiMehlerHeinePolynomial_eq_eval a b hj]
  have hloc (t : ℝ) : ((j : ℝ) / (N : ℝ)) ^ 2 * t / (j : ℝ) ^ 2 =
      t / (N : ℝ) ^ 2 := by
    field_simp
  rw [hloc, hloc, Real.div_rpow hjp.le hNp.le]
  field_simp [hjpow]

private theorem scaledJacobiKernel_eq_projectionSum (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {N : ℕ} (hN : 0 < N) (x y : InverseWishart.Positive)
    (hx : x.val / (N : ℝ) ^ 2 < 1) (hy : y.val / (N : ℝ) ^ 2 < 1) :
    scaledJacobiKernel a b N x y =
      (scaledJacobiWeightFactor a b N x.val * scaledJacobiWeightFactor a b N y.val) *
        (((∑ j ∈ range N, regularJacobiProjectionTerm a b N x.val y.val j) / (N : ℝ)) +
          jacobiPolynomialTerm a b N x.val y.val 0 / ((N : ℝ) ^ (2 * a + 1) * N)) := by
  have ha' : -1 < a := by linarith
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let P := jacobiPolynomialTerm a b N x.val y.val
  let T := regularJacobiProjectionTerm a b N x.val y.val
  have h0 : 0 ∈ range N := mem_range.mpr hN
  have hS : (∑ j ∈ range N, P j) = (∑ j ∈ (range N).erase 0, P j) + P 0 :=
    (sum_erase_add _ _ h0).symm
  have hT0 : T 0 = 0 := by
    simp [T, regularJacobiProjectionTerm, Real.zero_rpow (show 2 * a + 1 ≠ 0 by linarith)]
  have hT : (∑ j ∈ range N, T j) =
      (∑ j ∈ (range N).erase 0, P j) / (N : ℝ) ^ (2 * a + 1) := by
    rw [← sum_erase_add _ _ h0, hT0, add_zero, sum_div]
    exact sum_congr rfl fun j hj => regularJacobiProjectionTerm_eq a b hN
      (Nat.pos_of_ne_zero (mem_erase.mp hj).1) _ _
  let w (u : ℝ) := Real.sqrt (jacobiWeight a b (u / (N : ℝ) ^ 2))
  have hK : scaledJacobiKernel a b N x y =
      w x.val * w y.val * (∑ j ∈ range N, P j) / (N : ℝ) ^ 2 := by
    rw [scaledJacobiKernel, jacobiProjectionKernel, Fin.sum_univ_eq_sum_range (fun j =>
      jacobiWave a b (jacobiEndpointSqNorm a b) j (x.val / (N : ℝ) ^ 2) *
      jacobiWave a b (jacobiEndpointSqNorm a b) j (y.val / (N : ℝ) ^ 2)), mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold jacobiWave P jacobiPolynomialTerm w
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt (jacobiEndpointSqNorm_pos j ha' hb).le]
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

private theorem quarterBesselKernel_eq_projectionIntegral (a : ℝ) (ha : 0 < a)
    (x y : InverseWishart.Positive) :
    quarterBesselKernel a x y =
      (x.val ^ (a / 2) * y.val ^ (a / 2)) *
        ∫ t in (0 : ℝ)..1, regularJacobiLimitIntegrand a x.val y.val t := by
  let g (u : ℝ) := u ^ a * InverseWishart.laguerreMehlerHeineLimit a (u * x.val) *
    InverseWishart.laguerreMehlerHeineLimit a (u * y.val)
  have hg : Continuous g := by
    apply ((Real.continuous_rpow_const ha.le).mul
      ((InverseWishart.continuous_laguerreMehlerHeineLimit a).comp
        (continuous_id.mul_const x.val))).mul
    exact (InverseWishart.continuous_laguerreMehlerHeineLimit a).comp
      (continuous_id.mul_const y.val)
  have hi : (∫ t in (0 : ℝ)..1, regularJacobiLimitIntegrand a x.val y.val t) = ∫ t in (0 : ℝ)..1, g t := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (f := fun t : ℝ => t ^ 2) (f' := fun t : ℝ => 2 * t)
      (fun t _ => by simpa using (hasDerivAt_id' t).fun_pow 2)
      (continuous_const.mul continuous_id).continuousOn hg
    norm_num only [zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, Function.comp_apply] at h
    refine (intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_).trans h
    dsimp [g, regularJacobiLimitIntegrand]
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le, Nat.cast_ofNat,
      Real.rpow_add_one ht.1.ne' (2 * a)]
    ring
  rw [hi, quarterBesselKernel, InverseWishart.besselKernel_eq_integral_mehlerHeine a (by linarith)]
  have hloc (z : InverseWishart.Positive) : 4 * z.val / 4 = z.val := by ring
  simp only [hloc]
  change 4 * (_ / 4 * (∫ t in (0 : ℝ)..1, g t)) = _
  ring

private theorem tendsto_div_rankSq {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {x : ℕ → ℝ} {u : ℝ} (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun n => x n / (r n : ℝ) ^ 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (r n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hr
  simpa [div_eq_mul_inv, inv_pow] using hx.mul (ht.pow 2)

private theorem tendsto_scaledJacobiWeightFactor (a b : ℝ)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {x : ℕ → ℝ} {u : ℝ} (hu : 0 < u)
    (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun n => scaledJacobiWeightFactor a b (r n) (x n)) atTop (𝓝 (u ^ (a / 2))) := by
  have hW : Tendsto (fun n => 1 - x n / (r n : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_div_rankSq hr hx)
  simpa only [scaledJacobiWeightFactor, Real.one_rpow, mul_one] using
    (hx.rpow_const (Or.inl hu.ne')).mul (hW.rpow_const (Or.inl one_ne_zero))

private theorem tendsto_jacobiDegreeZero (a b : ℝ) (ha : 0 < a)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (x y : ℕ → ℝ) :
    Tendsto (fun n => jacobiPolynomialTerm a b (r n) (x n) (y n) 0 /
      ((r n : ℝ) ^ (2 * a + 1) * r n)) atTop (𝓝 0) := by
  have eval_zero (t : ℝ) : (jacobiEndpointPolynomial a b 0).eval t = (Real.Gamma (a + 1))⁻¹ := by
    simp [jacobiEndpointPolynomial, jacobiEndpointCoefficient]
  have hR : Tendsto (fun n => (r n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have ht := ((tendsto_rpow_atTop (show 0 < 2 * a + 1 by linarith)).comp hR).atTop_mul_atTop₀ hR
  simp_rw [jacobiPolynomialTerm, eval_zero]
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp ht).const_mul
    ((Real.Gamma (a + 1))⁻¹ * (Real.Gamma (a + 1))⁻¹ / jacobiEndpointSqNorm a b 0)

private theorem tendsto_scaledJacobiKernel_on_seq (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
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
  have hs := tendsto_regularJacobiProjectionSum a b ha hb hr hx hy hR
  have h0 := tendsto_jacobiDegreeZero a b ha hr (fun n => (p n).1.val) (fun n => (p n).2.val)
  have h := hw.mul (hs.add h0)
  simp only [Function.comp_apply] at h
  rw [add_zero, ← quarterBesselKernel_eq_projectionIntegral a ha] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℕ)),
    (tendsto_order.mp (tendsto_div_rankSq hr hx)).2 1 zero_lt_one,
    (tendsto_order.mp (tendsto_div_rankSq hr hy)).2 1 zero_lt_one] with n hn hx₁ hy₁
  exact (scaledJacobiKernel_eq_projectionSum a b ha hb hn (p n).1 (p n).2 hx₁ hy₁).symm

private theorem tendsto_quarterBesselKernel_on_seq (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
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
theorem jacobiHardEdge_kernel_uniform (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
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

theorem tendsto_scaledJacobiKernel (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    (x y : InverseWishart.Positive) :
    Tendsto (fun N => scaledJacobiKernel a b N x y) atTop (𝓝 (quarterBesselKernel a x y)) := by
  exact tendsto_scaledJacobiKernel_on_seq a b ha hb tendsto_id
    (p := fun _ => (x, y)) tendsto_const_nhds (R := max |x.val| |y.val|)
    (fun _ => ⟨le_max_left _ _, le_max_right _ _⟩)

theorem continuous_quarterBesselKernel (a : ℝ) (ha : 0 < a) :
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
  exact ⟨((Real.norm_eq_abs _).symm ▸ hR₁ _ (mem_range_self n)).trans (le_max_left _ _),
    ((Real.norm_eq_abs _).symm ▸ hR₂ _ (mem_range_self n)).trans (le_max_right _ _)⟩

end SymplecticOrthogonal
