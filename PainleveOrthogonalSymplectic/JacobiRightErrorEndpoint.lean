import PainleveOrthogonalSymplectic.JacobiRightBesselParametrix
import PainleveOrthogonalSymplectic.JacobiFIKPositiveRightEndpoint
import PainleveOrthogonalSymplectic.JacobiLensOpening
import PainleveOrthogonalSymplectic.JacobiLocalParametrix
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Right endpoint cancellation for the finite error matrix. The first
FIK column stays bounded when the second column has negative-power growth.
Keeping that distinction prevents the spurious exponent 2b for -1<b<0. -/

open Filter Set Asymptotics
open scoped Topology Matrix Matrix.Norms.Operator
open private norm_matrix_fin_two from PainleveOrthogonalSymplectic.JacobiFIKEndpoints

namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 1200000

/-- The exact columnwise estimate after the lens/sector factors cancel. -/
theorem rightEndpoint_norm_column_product (Y : RHMatrix) (d c : ℂ) {M G D H : ℝ}
    (hM : 0≤M) (hG : 0≤G) (hD : 0≤D) (_hH : 0≤H)
    (hFirst : ∀ i : Fin 2, ‖Y i 0‖≤M) (hSecond : ∀ i : Fin 2, ‖Y i 1‖≤G)
    (hd : ‖d‖≤D) (hdi : ‖d⁻¹‖≤D) (hc : ‖c‖≤H) :
    ‖Y * rhDiagonal d d⁻¹ * rhUpper (-c)‖ ≤ M*D+(M*D*H+G*D) := by
  have hEq : Y * rhDiagonal d d⁻¹ * rhUpper (-c) =
      (!![Y 0 0*d,-(Y 0 0*d*c)+Y 0 1*d⁻¹;
          Y 1 0*d,-(Y 1 0*d*c)+Y 1 1*d⁻¹] : RHMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rhDiagonal,rhUpper,Matrix.mul_apply,Fin.sum_univ_two]
  have h₀ (i : Fin 2) : ‖Y i 0*d‖≤M*D := by
    rw [norm_mul]
    exact mul_le_mul (hFirst i) hd (norm_nonneg _) hM
  have h₁ (i : Fin 2) : ‖-(Y i 0*d*c)+Y i 1*d⁻¹‖≤M*D*H+G*D := by
    calc
      _ ≤ ‖Y i 0*d‖*‖c‖+‖Y i 1‖*‖d⁻¹‖ := by simpa [norm_neg,norm_mul] using norm_add_le (-(Y i 0*d*c)) (Y i 1*d⁻¹)
      _ ≤ _ := add_le_add (mul_le_mul (h₀ i) hc (norm_nonneg _) (mul_nonneg hM hD))
        (mul_le_mul (hSecond i) hdi (norm_nonneg _) hG)
  rw [hEq,norm_matrix_fin_two]
  exact max_le (add_le_add (h₀ 0) (h₁ 0)) (add_le_add (h₀ 1) (h₁ 1))

/-- The actual first FIK column is bounded on a whole right endpoint disk,
independently of the sign of b. -/
theorem exists_jacobiFIK_firstColumn_bound {a b t : ℝ} (ha : -1<a) (hb : -1<b)
    (ht : 0≤t) (n : ℕ) :
    ∃ M>(0:ℝ), ∀ z : ℂ, ‖z-1‖≤1/4 → ∀ i : Fin 2, ‖jacobiFIKMatrix ha hb ht n z i 0‖≤M := by
  let F : ℂ → Fin 2 → ℂ := fun z i => jacobiFIKMatrix ha hb ht n z i 0
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [F,jacobiFIKMatrix] <;> fun_prop
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (1:ℂ) (1/4)).image hF).isBounded.exists_norm_le
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun z hz i => ?_⟩
  have hNorm : ‖F z‖≤M := hM _ ⟨z,by simpa [Metric.mem_closedBall,dist_eq_norm] using hz,rfl⟩
  exact (norm_le_pi_norm (F z) i).trans (hNorm.trans (le_max_left _ _))

/-- Negative endpoint shapes retain exponent b, not 2b, after the exact
columnwise cancellation. This is the delicate integrable-shape case. -/
theorem rightEndpoint_negative_column_bound (Y : RHMatrix) (d c : ℂ) {M K D C r b : ℝ}
    (hM : 0≤M) (hK : 0≤K) (hD : 0≤D) (hC : 0≤C) (hr : 0<r) (hr1 : r≤1) (hb : b<0)
    (hFirst : ∀ i : Fin 2, ‖Y i 0‖≤M) (hSecond : ∀ i : Fin 2, ‖Y i 1‖≤K*r^b)
    (hd : ‖d‖≤D) (hdi : ‖d⁻¹‖≤D) (hc : ‖c‖≤C*r^b) :
    ‖Y * rhDiagonal d d⁻¹ * rhUpper (-c)‖ ≤ (M*D+M*D*C+K*D)*r^b := by
  have hp := Real.rpow_pos_of_pos hr b
  have hp1 : 1≤r^b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 hb.le
  have h := rightEndpoint_norm_column_product Y d c hM (mul_nonneg hK hp.le) hD
    (mul_nonneg hC hp.le) hFirst hSecond hd hdi hc
  apply h.trans
  nlinarith [mul_le_mul_of_nonneg_left hp1 (mul_nonneg hM hD)]

/-- Every integrable negative endpoint power is o(1/|z-1|). -/
theorem rightEndpoint_isLittleO_of_rpow_bound {E : Type*} [NormedAddCommGroup E]
    {F : ℂ → E} {b C : ℝ} (hb : -1<b)
    (hBound : ∀ᶠ z in 𝓝[≠] (1:ℂ), ‖F z‖≤C*‖z-1‖^b) :
    F =o[𝓝[≠] (1:ℂ)] (fun z => (z-1)⁻¹) := by
  have hR := (tendsto_norm_sub_self_nhdsNE (1:ℂ))
  have hPow : Tendsto (fun z : ℂ => ‖z-1‖^(b+1)) (𝓝[≠] 1) (𝓝 0) :=
    (hR.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero (by linarith)
  have hSmall := (hPow.const_mul C)
  rw [mul_zero] at hSmall
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hBound,hSmall.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with z hB hSmall hz
  have hr : 0<‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [norm_inv]
  apply (le_div_iff₀ hr).mpr
  calc
    ‖F z‖*‖z-1‖ ≤ (C*‖z-1‖^b)*‖z-1‖ := mul_le_mul_of_nonneg_right hB hr.le
    _ = C*‖z-1‖^(b+1) := by rw [Real.rpow_add hr,Real.rpow_one]; ring
    _ ≤ ε := hSmall.le

/-- Any punctured-disk holomorphic gluing of an error with the checked
integrable-power bound has a canonical holomorphic endpoint extension. -/
theorem rightEndpoint_removable_of_rpow_bound {R : ℂ → RHMatrix} {δ b C : ℝ}
    (hδ : 0<δ) (hb : -1<b)
    (hAnalytic : DifferentiableOn ℂ R (Metric.ball (1:ℂ) δ \ {1}))
    (hBound : ∀ᶠ z in 𝓝[≠] (1:ℂ), ‖R z‖≤C*‖z-1‖^b) :
    DifferentiableOn ℂ (Function.update R 1 (limUnder (𝓝[≠] (1:ℂ)) R)) (Metric.ball (1:ℂ) δ) := by
  have ho := rightEndpoint_isLittleO_of_rpow_bound hb hBound
  have hc : (fun _ : ℂ => R 1) =o[𝓝[≠] (1:ℂ)] (fun z => (z-1)⁻¹) :=
    Filter.isBoundedUnder_const.isLittleO_sub_self_inv
  exact Complex.differentiableOn_update_limUnder_of_isLittleO (Metric.ball_mem_nhds _ hδ) hAnalytic (ho.sub hc)

private theorem rightEndpoint_entry_le_norm (Y : RHMatrix) (i j : Fin 2) : ‖Y i j‖≤‖Y‖ := by
  have hEq : Y=(!![Y 0 0,Y 0 1;Y 1 0,Y 1 1] : RHMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hEq,norm_matrix_fin_two]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_left _ _)
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_max_left _ _)
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_right _ _)
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_max_right _ _)

/-- The checked actual finite FIK estimate, after the sector cancellation.
The constants for d and Cauchy are separate explicit local obligations. -/
theorem exists_jacobiFIK_negative_column_product_bound {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (hb0 : b<0) (ht : 0<t) (n : ℕ)
    {D C : ℝ} (hD : 0≤D) (hC : 0≤C) :
    ∃ K>(0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z-1‖≤1/4 → ∀ d c : ℂ,
      ‖d‖≤D → ‖d⁻¹‖≤D → ‖c‖≤C*‖z-1‖^b →
      ‖jacobiFIKMatrix ha hb ht.le n z * rhDiagonal d d⁻¹ * rhUpper (-c)‖≤K*‖z-1‖^b := by
  obtain ⟨M,hM,hFirst⟩ := exists_jacobiFIK_firstColumn_bound ha hb ht.le n
  obtain ⟨G,hG,hY⟩ := exists_norm_jacobiFIKMatrix_le_rpow_one ha hb hb0 ht n
  let K := M*D+M*D*C+G*D+1
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,fun z hz hzr d c hd hdi hc => ?_⟩
  have hr : 0<‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz 1 (by constructor <;> norm_num)))
  have hSecond (i : Fin 2) : ‖jacobiFIKMatrix ha hb ht.le n z i 1‖≤G*‖z-1‖^b :=
    (rightEndpoint_entry_le_norm _ i 1).trans (hY z hz hzr)
  apply (rightEndpoint_negative_column_bound _ d c hM.le hG.le hD hC hr
    (hzr.trans (by norm_num)) hb0 (hFirst z hzr) hSecond hd hdi hc).trans
  exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Exact cancellation algebra: common right lens/sector factors cancel
before estimating the upper Cauchy factor. -/
theorem rightEndpoint_cancel_common_right_factor {Y H J : RHMatrix} {d c : ℂ}
    (hJ : J.det=1) (hd : d≠0) :
    (Y*J) * (H * rhUpper c * rhDiagonal d d⁻¹ * J)⁻¹ =
      Y * rhDiagonal d⁻¹ d * rhUpper (-c) * H⁻¹ := by
  have hJunit : IsUnit J.det := by rw [hJ]; exact isUnit_one
  have hDunit : IsUnit (rhDiagonal d d⁻¹).det := by rw [det_rhDiagonal,mul_inv_cancel₀ hd]; exact isUnit_one
  have hUunit : IsUnit (rhUpper c).det := by rw [det_rhUpper]; exact isUnit_one
  have hDi : (rhDiagonal d d⁻¹)⁻¹ = rhDiagonal d⁻¹ d := by
    apply Matrix.inv_eq_left_inv
    rw [rhDiagonal_mul_diagonal,inv_mul_cancel₀ hd,mul_inv_cancel₀ hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  have hUi : (rhUpper c)⁻¹ = rhUpper (-c) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhUpper,Matrix.mul_apply,Fin.sum_univ_two]
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.mul_inv_rev,hDi,hUi]
  simp only [mul_assoc]
  rw [←mul_assoc J J⁻¹,Matrix.mul_nonsing_inv _ hJunit,one_mul]

/-- A bound established away from the real cut extends to every point of
a glued punctured disk. -/
theorem rightEndpoint_bound_extend_nonreal {R : ℂ → RHMatrix} {g : ℂ → ℝ} {δ : ℝ}
    (hR : ContinuousOn R (Metric.ball (1:ℂ) δ \ {1}))
    (hg : ContinuousOn g (Metric.ball (1:ℂ) δ \ {1}))
    (hBound : ∀ z ∈ Metric.ball (1:ℂ) δ \ {1}, z.im≠0 → ‖R z‖≤g z) :
    ∀ z ∈ Metric.ball (1:ℂ) δ \ {1}, ‖R z‖≤g z := by
  have hOpen : IsOpen (Metric.ball (1:ℂ) δ \ {1}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hDense : Dense {z : ℂ | z.im≠0} :=
    (dense_compl_singleton (0:ℝ)).preimage Complex.isOpenMap_im
  intro z hz
  have : NeBot (𝓝[{w : ℂ | w.im≠0}] z) := mem_closure_iff_nhdsWithin_neBot.mp (hDense z)
  have hRt : Tendsto (fun w => ‖R w‖) (𝓝[{w : ℂ | w.im≠0}] z) (𝓝 ‖R z‖) :=
    (((hR z hz).continuousAt (hOpen.mem_nhds hz)).norm.tendsto.mono_left nhdsWithin_le_nhds)
  have hgt : Tendsto g (𝓝[{w : ℂ | w.im≠0}] z) (𝓝 (g z)) :=
    (((hg z hz).continuousAt (hOpen.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
  apply le_of_tendsto_of_tendsto hRt hgt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds hz),self_mem_nhdsWithin] with w hw hIm
  exact hBound w hw hIm

/-- The slit estimate suffices after holomorphic gluing; real cut values
are filled by continuity, with no additional endpoint estimate. -/
theorem rightEndpoint_removable_of_nonreal_rpow_bound {R : ℂ → RHMatrix} {δ b C : ℝ}
    (hδ : 0<δ) (hb : -1<b)
    (hAnalytic : DifferentiableOn ℂ R (Metric.ball (1:ℂ) δ \ {1}))
    (hBound : ∀ z ∈ Metric.ball (1:ℂ) δ \ {1}, z.im≠0 → ‖R z‖≤C*‖z-1‖^b) :
    DifferentiableOn ℂ (Function.update R 1 (limUnder (𝓝[≠] (1:ℂ)) R)) (Metric.ball (1:ℂ) δ) := by
  have hg : ContinuousOn (fun z : ℂ => C*‖z-1‖^b) (Metric.ball (1:ℂ) δ \ {1}) := by
    intro z hz
    have hr : ‖z-1‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2)
    exact (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).norm).rpow_const (Or.inl hr))).continuousWithinAt
  have hFull := rightEndpoint_bound_extend_nonreal hAnalytic.continuousOn hg hBound
  apply rightEndpoint_removable_of_rpow_bound hδ hb hAnalytic
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1:ℂ) hδ),self_mem_nhdsWithin] with z hz hz1
  exact hFull z ⟨hz,hz1⟩

/-- The actual scalar left after right-endpoint weight/model cancellation. -/
def jacobiRightEndpointBalance (N : ℕ) (a b t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(t:ℂ)/(2*z)) * jacobiRightSzegoRoot a b z *
    (jacobiRightCoordinate N z)^(-(b:ℂ)/2)

/-- The right endpoint balance is bounded for every real pair of shapes;
this is a checked cancellation, including negative b. -/
theorem exists_jacobiRightEndpointBalance_bound {N : ℕ} (hN : 0<N) (a b t : ℝ) :
    ∃ δ D : ℝ, 0<δ ∧ 0<D ∧ ∀ z : ℂ, ‖z-1‖<δ → z≠1 →
      ‖jacobiRightEndpointBalance N a b t z‖≤D := by
  obtain ⟨δ₀,C,K,hδ₀,hC,_,hB⟩ := exists_ball_jacobiLocalOriginBalance_bound hN b a
  have hExp : ContinuousAt (fun z : ℂ => Complex.exp (-(t:ℂ)/(2*z))) 1 := by
    fun_prop (disch := norm_num)
  have hExpB : ∀ᶠ z in 𝓝 (1:ℂ), ‖Complex.exp (-(t:ℂ)/(2*z))‖ < ‖Complex.exp (-(t:ℂ)/2)‖+1 := by
    exact hExp.norm.eventually (gt_mem_nhds (by simp))
  obtain ⟨δE,hδE,hE⟩ := Metric.eventually_nhds_iff.mp hExpB
  let B := ‖Complex.exp (-(t:ℂ)/2)‖+1
  refine ⟨min δ₀ δE,B*C,lt_min hδ₀ hδE,mul_pos (by dsimp [B]; positivity) hC,fun z hz hz1 => ?_⟩
  have hz₀ : 1-z≠0 := sub_ne_zero.mpr hz1.symm
  have hW : jacobiLocalWeightRoot b a (1-z)=jacobiRightSzegoRoot a b z := by
    simp only [jacobiLocalWeightRoot,jacobiRightSzegoRoot,show -(1-z)=z-1 by ring,
      show (1:ℂ)-(1-z)=z by ring,mul_comm]
  have hCoord : jacobiLocalCoordinate N (1-z)=jacobiRightCoordinate N z := rfl
  have hBz := hB (1-z) 0 (by simpa only [norm_sub_rev] using lt_of_lt_of_le hz (min_le_left _ _)) hz₀
  simp only [jacobiLocalOriginBalance,hW,hCoord,mul_zero,zero_div,sub_zero,neg_zero,
    Complex.exp_zero,norm_zero,mul_one,Real.exp_zero] at hBz
  have hEz := (hE (by rw [dist_eq_norm]; exact lt_of_lt_of_le hz (min_le_right _ _))).le
  rw [jacobiRightEndpointBalance,mul_assoc,norm_mul]
  exact mul_le_mul hEz hBz (norm_nonneg _) (by dsimp [B]; positivity)

private theorem jacobiRightEndpointBalance_neg (N : ℕ) (a b t : ℝ) (z : ℂ) :
    jacobiRightEndpointBalance N (-a) (-b) (-t) z = (jacobiRightEndpointBalance N a b t z)⁻¹ := by
  have hW : jacobiRightSzegoRoot (-a) (-b) z = (jacobiRightSzegoRoot a b z)⁻¹ := by
    simp only [jacobiRightSzegoRoot,Complex.ofReal_neg,neg_div,Complex.cpow_neg,mul_inv_rev]
    ring
  have hP : (jacobiRightCoordinate N z)^(-((-b:ℝ):ℂ)/2) =
      ((jacobiRightCoordinate N z)^(-(b:ℂ)/2))⁻¹ := by
    rw [←Complex.cpow_neg]
    congr 1
    push_cast
    ring
  rw [jacobiRightEndpointBalance,hW,hP,jacobiRightEndpointBalance]
  simp only [Complex.ofReal_neg,neg_neg,mul_inv_rev]
  rw [←Complex.exp_neg,show -(-(t:ℂ)/(2*z))=(t:ℂ)/(2*z) by ring]
  ring

/-- Both the right endpoint balance and its inverse are bounded. -/
theorem exists_jacobiRightEndpointBalance_unit_bound {N : ℕ} (hN : 0<N) (a b t : ℝ) :
    ∃ δ D : ℝ, 0<δ ∧ 0<D ∧ ∀ z : ℂ, ‖z-1‖<δ → z≠1 →
      ‖jacobiRightEndpointBalance N a b t z‖≤D ∧ ‖(jacobiRightEndpointBalance N a b t z)⁻¹‖≤D := by
  obtain ⟨δ₁,D₁,hδ₁,hD₁,h₁⟩ := exists_jacobiRightEndpointBalance_bound hN a b t
  obtain ⟨δ₂,D₂,hδ₂,hD₂,h₂⟩ := exists_jacobiRightEndpointBalance_bound hN (-a) (-b) (-t)
  refine ⟨min δ₁ δ₂,max D₁ D₂,lt_min hδ₁ hδ₂,lt_of_lt_of_le hD₁ (le_max_left _ _),fun z hz hz1 => ?_⟩
  constructor
  · exact (h₁ z (hz.trans_le (min_le_left _ _)) hz1).trans (le_max_left _ _)
  · rw [←jacobiRightEndpointBalance_neg]
    exact (h₂ z (hz.trans_le (min_le_right _ _)) hz1).trans (le_max_right _ _)

/-- The actual zero-time Bessel Cauchy term has the same negative power
as the physical distance to the right endpoint. -/
theorem exists_rightOriginCauchy_negative_bound {N : ℕ} (hN : 0<N) {b : ℝ}
    (hb : -1<b) (hb0 : b<0) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ z : ℂ, ‖z-1‖<δ →
      jacobiRightCoordinate N z ∈ Complex.slitPlane →
      ‖rhOriginCauchy b 0 (jacobiRightCoordinate N z)‖≤C*‖z-1‖^b := by
  obtain ⟨K,hK,hC⟩ := exists_norm_rhOriginCauchy_zero_le_rpow hb hb0
  obtain ⟨δR,hδR,_,hR⟩ := exists_jacobiRight_phase_radius
  have hCont : ContinuousAt (jacobiRightCoordinate N) 1 :=
    (analyticAt_const.mul analyticAt_jacobiConformalPhaseRight).continuousAt
  have hSmall : ∀ᶠ z in 𝓝 (1:ℂ), ‖jacobiRightCoordinate N z‖<1/2 := by
    have h := hCont.norm.eventually (gt_mem_nhds (by simp : ‖jacobiRightCoordinate N 1‖<(1/2:ℝ)))
    exact h
  obtain ⟨δC,hδC,hSmall⟩ := Metric.eventually_nhds_iff.mp hSmall
  let q := 2*(N:ℝ)^2
  have hq : 0<q := by dsimp [q]; positivity
  refine ⟨min δR δC,K*q^b,lt_min hδR hδC,mul_pos hK (Real.rpow_pos_of_pos hq _),fun z hz hξ => ?_⟩
  have hr : 0<‖z-1‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hz1 : z=1 := sub_eq_zero.mp h
    simpa [hz1] using Complex.slitPlane_ne_zero hξ
  have hLower : q*‖z-1‖≤‖jacobiRightCoordinate N z‖ := by
    have hPhase := hR z (hz.trans_le (min_le_left _ _)).le
    rw [jacobiRightCoordinate,norm_mul,norm_pow,Complex.norm_natCast]
    dsimp [q]
    nlinarith [sq_nonneg (N:ℝ)]
  have hSmallZ := hSmall (by rw [dist_eq_norm]; exact hz.trans_le (min_le_right _ _))
  apply (hC _ hξ hSmallZ.le).trans
  calc
    K*‖jacobiRightCoordinate N z‖^b ≤ K*(q*‖z-1‖)^b :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hq hr) hLower hb0.le) hK.le
    _ = _ := by rw [Real.mul_rpow hq.le hr.le]; ring

/-- The actual right error is removable for every negative integrable b.
Only punctured holomorphic gluing and the explicit eventual lens/sector
cancellation remain as hypotheses; all growth estimates are derived from
the actual finite FIK matrix and the actual zero-time Bessel Cauchy term. -/
theorem jacobiRightError_removable_negative {a b t : ℝ} (ha : -1<a) (hb : -1<b)
    (hb0 : b<0) (ht : 0<t) (n : ℕ) (upper lower : Set ℂ)
    {R H : ℂ → RHMatrix} {δ₀ : ℝ} (hδ₀ : 0<δ₀)
    (hH : AnalyticAt ℂ H 1) (hHdet : (H 1).det=1)
    (hAnalytic : DifferentiableOn ℂ R (Metric.ball (1:ℂ) δ₀ \ {1}))
    (hGlue : ∀ z ∈ Metric.ball (1:ℂ) δ₀ \ {1}, z.im≠0 →
      R z = jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹)
    (hCancel : ∀ᶠ z in 𝓝 (1:ℂ), z.im≠0 →
      jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹ =
        rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹ *
          (jacobiFIKMatrix ha hb ht.le n z *
            rhDiagonal (jacobiRightEndpointBalance (n+1) a b t z) (jacobiRightEndpointBalance (n+1) a b t z)⁻¹ *
              rhUpper (-rhOriginCauchy b 0 (jacobiRightCoordinate (n+1) z))) * (H z)⁻¹) :
    ∃ δ>(0:ℝ), δ≤δ₀ ∧ DifferentiableOn ℂ
      (Function.update R 1 (limUnder (𝓝[≠] (1:ℂ)) R)) (Metric.ball (1:ℂ) δ) := by
  have hN : 0<n+1 := Nat.succ_pos n
  obtain ⟨δD,D,hδD,hD,hBalance⟩ := exists_jacobiRightEndpointBalance_unit_bound hN a b t
  obtain ⟨δC,C,hδC,hC,hCauchy⟩ := exists_rightOriginCauchy_negative_bound hN hb hb0
  obtain ⟨K,hK,hProduct⟩ := exists_jacobiFIK_negative_column_product_bound ha hb hb0 ht n hD.le hC.le
  have hHinv : ContinuousAt (fun z => (H z)⁻¹) 1 :=
    (continuousAt_matrix_inv (H 1) (by rw [Ring.inverse_eq_inv',hHdet]; exact continuousAt_inv₀ one_ne_zero)).comp hH.continuousAt
  let L := ‖(H 1)⁻¹‖+1
  have hL : 0<L := by dsimp [L]; positivity
  have hHBound : ∀ᶠ z in 𝓝 (1:ℂ), ‖(H z)⁻¹‖<L :=
    hHinv.norm.eventually (gt_mem_nhds (by dsimp [L]; linarith))
  have hCond : ∀ᶠ z in 𝓝 (1:ℂ), ‖z-1‖<δD ∧ ‖z-1‖<δC ∧ ‖(H z)⁻¹‖≤L ∧
      (z.im≠0 → jacobiRightCoordinate (n+1) z ∈ Complex.slitPlane) ∧
      (z.im≠0 → jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹ =
        rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹ *
          (jacobiFIKMatrix ha hb ht.le n z *
            rhDiagonal (jacobiRightEndpointBalance (n+1) a b t z) (jacobiRightEndpointBalance (n+1) a b t z)⁻¹ *
              rhUpper (-rhOriginCauchy b 0 (jacobiRightCoordinate (n+1) z))) * (H z)⁻¹) := by
    filter_upwards [Metric.ball_mem_nhds (1:ℂ) hδD,Metric.ball_mem_nhds (1:ℂ) hδC,
      hHBound,eventually_jacobiRightCoordinate_sides,hCancel] with z hzD hzC hzH hzSide hzCancel
    refine ⟨by simpa [Metric.mem_ball,dist_eq_norm] using hzD,
      by simpa [Metric.mem_ball,dist_eq_norm] using hzC,hzH.le,?_,hzCancel⟩
    intro hzIm
    rcases lt_or_gt_of_ne hzIm with hz | hz
    · exact Or.inr ((hzSide (n+1) hN).2 hz).ne
    · exact Or.inr ((hzSide (n+1) hN).1 hz).ne'
  obtain ⟨δG,hδG,hCond⟩ := Metric.eventually_nhds_iff.mp hCond
  let δ := min δ₀ (min δG (1/4))
  have hδ : 0<δ := lt_min hδ₀ (lt_min hδG (by norm_num))
  have hδLe : δ≤δ₀ := min_le_left _ _
  let Q := ‖rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹‖
  refine ⟨δ,hδ,hδLe,rightEndpoint_removable_of_nonreal_rpow_bound (C := Q*K*L) hδ hb
    (hAnalytic.mono (sdiff_subset_sdiff_left (Metric.ball_subset_ball hδLe))) ?_⟩
  intro z hz hzIm
  have hzr : ‖z-1‖<δ := by simpa [Metric.mem_ball,dist_eq_norm] using hz.1
  have hGC := hCond (by rw [dist_eq_norm]; exact hzr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hOff : jacobiOffCut z := mem_jacobiOuterDomain_iff.mp (Or.inl hzIm)
  have hHalf : ‖z-1‖≤1/4 := (hzr.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hB := hBalance z hGC.1 hz.2
  have hCore := hProduct z hOff hHalf _ _ hB.1 hB.2 (hCauchy z hGC.2.1 (hGC.2.2.2.1 hzIm))
  rw [hGlue z ⟨Metric.ball_subset_ball hδLe hz.1,hz.2⟩ hzIm,hGC.2.2.2.2 hzIm]
  calc
    _ ≤ (Q*(K*‖z-1‖^b))*L :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hCore (norm_nonneg _))) hGC.2.2.1
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hK.le (Real.rpow_nonneg (norm_nonneg _) _))))
    _ = (Q*K*L)*‖z-1‖^b := by ring

/-- The literal finite opening factor, retaining the upper precedence of S. -/
def jacobiRightOpeningFactor (N : ℕ) (a b : ℝ) (upper lower : Set ℂ) (z : ℂ) : RHMatrix := by
  classical
  exact if z∈upper then rhLower (-jacobiLensDecay N a b z)
    else if z∈lower then rhLower (jacobiLensDecay N a b z) else 1

/-- Exact branch-coherent cancellation for the actual S and actual local
right parametrix. The premise concerns only the finite opening/sector
factors, and the model origin factorization is literal. -/
theorem jacobiRightError_cancel_of_sector_coherence {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (upper lower : Set ℂ)
    {z : ℂ} (hz : z∈jacobiOuterDomain) (hξ : jacobiRightCoordinate (n+1) z ≠ 0)
    (H : RHMatrix)
    (hOrigin : jacobiRightLocalParametrix a b (n+1) z =
      H * rhOriginFactor b 0 (jacobiRightCoordinate (n+1) z) *
        rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
          rhDiagonal (jacobiPhi z^(n+1))⁻¹ (jacobiPhi z^(n+1)))
    (hCoherent : rhDiagonal (jacobiPhi z^(n+1))⁻¹ (jacobiPhi z^(n+1)) *
      jacobiRightOpeningFactor (n+1) a b upper lower z =
        rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
          rhSectorFactor b (jacobiRightCoordinate (n+1) z) *
          rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
          rhDiagonal (jacobiPhi z^(n+1))⁻¹ (jacobiPhi z^(n+1))) :
    jacobiLensS ha hb ht n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹ =
      rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹ *
        (jacobiFIKMatrix ha hb ht n z *
          rhDiagonal (jacobiRightEndpointBalance (n+1) a b t z) (jacobiRightEndpointBalance (n+1) a b t z)⁻¹ *
            rhUpper (-rhOriginCauchy b 0 (jacobiRightCoordinate (n+1) z))) * H⁻¹ := by
  let ξ := jacobiRightCoordinate (n+1) z
  let W := jacobiRightSzegoRoot a b z
  let p := jacobiPhi z^(n+1)
  let e := Complex.exp (-(t:ℂ)/(2*z))
  let q := ξ^((b:ℂ)/2)
  let J := rhSectorFactor b ξ * rhDiagonal W⁻¹ W * rhDiagonal p⁻¹ p
  have hW : W≠0 := jacobiRightSzegoRoot_ne_zero a b (jacobiOuterDomain_ne_zero hz) (jacobiOuterDomain_ne_one hz)
  have hp : p≠0 := pow_ne_zero _ (jacobiPhi_ne_zero z)
  have hq : q≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  have he : e≠0 := Complex.exp_ne_zero _
  have hqi : ξ^(-(b:ℂ)/2)=q⁻¹ := by
    dsimp [q]
    rw [neg_div,Complex.cpow_neg]
  have hJ : J.det=1 := by
    simp only [J,Matrix.det_mul,det_rhSectorFactor,det_rhDiagonal,inv_mul_cancel₀ hW,inv_mul_cancel₀ hp,mul_one]
  have hG0 : rhOriginFactor b 0 ξ = rhUpper (rhOriginCauchy b 0 ξ) * rhDiagonal q q⁻¹ * rhSectorFactor b ξ := by
    simp only [rhOriginFactor,Complex.ofReal_zero,zero_div,neg_zero,Complex.exp_zero,
      show rhDiagonal (1:ℂ) 1=1 by ext i j; fin_cases i <;> fin_cases j <;> simp [rhDiagonal],mul_one,hqi]
    rfl
  have hP : jacobiRightLocalParametrix a b (n+1) z = H * rhUpper (rhOriginCauchy b 0 ξ) * rhDiagonal q q⁻¹ * J := by
    rw [hOrigin,hG0]
    simp only [J,ξ,W,p,mul_assoc]
  have hS₀ : jacobiLensS ha hb ht n upper lower z = jacobiLensT ha hb ht n z *
      jacobiRightOpeningFactor (n+1) a b upper lower z := by
    classical
    by_cases hu : z∈upper
    · simp [jacobiLensS,jacobiRightOpeningFactor,hu]
    · by_cases hl : z∈lower <;> simp [jacobiLensS,jacobiRightOpeningFactor,hu,hl]
  have hGauge : jacobiLensGauge (n+1) t z (jacobiLensPhase z) = rhDiagonal e e⁻¹ * rhDiagonal p⁻¹ p := by
    rw [jacobiLensPhase_eq_jacobiPhi hz,rhDiagonal_mul_diagonal]
    have hEi : Complex.exp ((t:ℂ)/(2*z))=e⁻¹ := by
      dsimp [e]
      rw [←Complex.exp_neg]
      congr 1
      ring
    simp only [jacobiLensGauge,e,p,hEi]
  have hS : jacobiLensS ha hb ht n upper lower z =
      (rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹ * jacobiFIKMatrix ha hb ht n z * rhDiagonal (e*W) (e*W)⁻¹) * J := by
    rw [hS₀,jacobiLensT,hGauge]
    simp only [mul_assoc]
    rw [hCoherent]
    simp only [←mul_assoc,rhDiagonal_mul_diagonal,J,W,ξ,p,mul_inv_rev,mul_comm]
  rw [hS,hP,rightEndpoint_cancel_common_right_factor hJ hq]
  have hD : rhDiagonal (e*W) (e*W)⁻¹ * rhDiagonal q⁻¹ q =
      rhDiagonal (jacobiRightEndpointBalance (n+1) a b t z) (jacobiRightEndpointBalance (n+1) a b t z)⁻¹ := by
    rw [rhDiagonal_mul_diagonal]
    change rhDiagonal (e*W*q⁻¹) ((e*W)⁻¹*q) =
      rhDiagonal (e*W*ξ^(-(b:ℂ)/2)) (e*W*ξ^(-(b:ℂ)/2))⁻¹
    rw [hqi]
    simp only [mul_inv_rev,inv_inv]
    congr 1
    ring
  simp only [mul_assoc]
  rw [←mul_assoc (rhDiagonal (e*W) (e*W)⁻¹),hD]


/-- Actual right endpoint removability for -1<b<0. The only external
inputs are holomorphic gluing of the error off the endpoint, agreement
with actual S(P1)⁻¹ off the cut, and the precise lens/sector branch coherence.
No growth, model factorization, inverse bound, or cancellation is assumed. -/
theorem jacobiRightError_removable_of_coherent_negative {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (hb0 : b<0) (ht : 0<t) (n : ℕ) (upper lower : Set ℂ)
    {R : ℂ → RHMatrix} {δ₀ : ℝ} (hδ₀ : 0<δ₀)
    (hAnalytic : DifferentiableOn ℂ R (Metric.ball (1:ℂ) δ₀ \ {1}))
    (hGlue : ∀ z ∈ Metric.ball (1:ℂ) δ₀ \ {1}, z.im≠0 →
      R z = jacobiLensS ha hb ht.le n upper lower z * (jacobiRightLocalParametrix a b (n+1) z)⁻¹)
    (hCoherent : ∀ᶠ z in 𝓝 (1:ℂ), z.im≠0 →
      rhDiagonal (jacobiPhi z^(n+1))⁻¹ (jacobiPhi z^(n+1)) *
        jacobiRightOpeningFactor (n+1) a b upper lower z =
      rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
        rhSectorFactor b (jacobiRightCoordinate (n+1) z) *
        rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
        rhDiagonal (jacobiPhi z^(n+1))⁻¹ (jacobiPhi z^(n+1))) :
    ∃ δ>(0:ℝ), δ≤δ₀ ∧ DifferentiableOn ℂ
      (Function.update R 1 (limUnder (𝓝[≠] (1:ℂ)) R)) (Metric.ball (1:ℂ) δ) := by
  have hN : 0<n+1 := Nat.succ_pos n
  obtain ⟨A,hA,hAdet,hAModel⟩ := exists_besselThetaModel_eq_rhLocalTheta hb
  let H : ℂ → RHMatrix := fun z => jacobiRightAnalyticPrefactor a b (n+1) z *
    rhLower (-jacobiRightBesselShear b) * A (jacobiRightCoordinate (n+1) z)
  have hC : AnalyticAt ℂ (jacobiRightCoordinate (n+1)) 1 :=
    analyticAt_const.mul analyticAt_jacobiConformalPhaseRight
  have hHA : AnalyticAt ℂ H 1 := ((analyticAt_jacobiRightAnalyticPrefactor_one a b (n+1)).mul
    analyticAt_const).mul ((hA 0 (by simp)).comp_of_eq hC (jacobiRightCoordinate_one (n+1)))
  obtain ⟨δE,hδE,_,hEdet,_⟩ := exists_ball_jacobiRightPrefactor a b hN
  have hHdet : (H 1).det=1 := by
    simp only [H,Matrix.det_mul,det_rhLower,hEdet 1 (by simpa using hδE),
      jacobiRightCoordinate_one,hAdet 0 (by simp),mul_one]
  apply jacobiRightError_removable_negative ha hb hb0 ht n upper lower hδ₀ hHA hHdet hAnalytic hGlue
  have hT : Tendsto (jacobiRightCoordinate (n+1)) (𝓝 (1:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [jacobiRightCoordinate_one] using hC.continuousAt.tendsto
  filter_upwards [hT.eventually (Metric.ball_mem_nhds (0:ℂ) zero_lt_one),
    eventually_jacobiRightCoordinate_sides,hCoherent] with z hzBall hzSide hzCoherent hzIm
  have hξ : jacobiRightCoordinate (n+1) z ∈ Complex.slitPlane := by
    rcases lt_or_gt_of_ne hzIm with hz | hz
    · exact Or.inr ((hzSide (n+1) hN).2 hz).ne
    · exact Or.inr ((hzSide (n+1) hN).1 hz).ne'
  apply jacobiRightError_cancel_of_sector_coherence ha hb ht.le n upper lower
    (Or.inl hzIm) (Complex.slitPlane_ne_zero hξ) (H z) ?_ (hzCoherent hzIm)
  rw [jacobiRightLocalParametrix,jacobiRightBesselModel,hAModel ⟨hzBall,hξ⟩]
  simp only [H,rhLocalTheta,mul_assoc]

end
end PainleveOrthogonalSymplectic
