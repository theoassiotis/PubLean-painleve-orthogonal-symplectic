module

public import PainleveOrthogonalSymplectic.RHModelSpectralJetRemainder
public import PainleveOrthogonalSymplectic.JacobiLocalWeight
import Mathlib.Tactic

/-! Time jets of the left Jacobi matching jump. The fourth-root conjugation is
retained explicitly: its condition number grows like `|ξ|^(1/2)`, hence like `N`
on the fixed matching circle. The resulting matching estimate is `O(ρ/N)`.
Identification with the local parametrix is a separate algebraic construction. -/

open Filter Set MeasureTheory Complex
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic
set_option backward.isDefEq.respectTransparency false

/-- The physical normalized-model perturbation conjugated by a time-independent
matching prefactor. In the Jacobi application `E = P∞ D₀ M⁻¹ ξ^(σ₃/4)`. -/
def jacobiLeftMatchingPerturbation (E : RHMatrix) (Ψ : ℝ → ℂ → RHMatrix)
    (ξ : ℂ) (x : ℝ) : RHMatrix :=
  E * (Ψ x ξ * rhInfinityNormalizer ξ - 1) * E⁻¹

/-- Time jets commute with the fixed matching conjugation. -/
theorem iteratedDeriv_jacobiLeftMatchingPerturbation
    (E : RHMatrix) (Ψ : ℝ → ℂ → RHMatrix) (ξ : ℂ) (k : ℕ) (x : ℝ)
    (h : ContDiffAt ℝ k (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x) :
    iteratedDeriv k (jacobiLeftMatchingPerturbation E Ψ ξ) x =
      E * iteratedDeriv k (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x * E⁻¹ := by
  let L : RHMatrix →L[ℝ] RHMatrix :=
    (((ContinuousLinearMap.mul ℂ RHMatrix).flip E⁻¹).comp
      (ContinuousLinearMap.mul ℂ RHMatrix E)).restrictScalars ℝ
  change iteratedDeriv k (L ∘ (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1)) x = _
  simp only [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left h le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rfl

/-- Quantitative conjugation estimate, retaining the exact condition number. -/
theorem norm_iteratedDeriv_jacobiLeftMatchingPerturbation_le
    (E : RHMatrix) (Ψ : ℝ → ℂ → RHMatrix) (ξ : ℂ) (k : ℕ) (x : ℝ)
    (h : ContDiffAt ℝ k (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x) :
    ‖iteratedDeriv k (jacobiLeftMatchingPerturbation E Ψ ξ) x‖ ≤
      (‖E‖ * ‖E⁻¹‖) *
        ‖iteratedDeriv k (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x‖ := by
  rw [iteratedDeriv_jacobiLeftMatchingPerturbation E Ψ ξ k x h]
  exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans_eq (by ring)

/-- A prefactor with condition number `B*N` transports the actual `N⁻²`
normalized-model estimate to the required `N⁻¹` matching estimate. -/
theorem norm_iteratedDeriv_jacobiLeftMatchingPerturbation_le_div_rank
    {a B K : ℝ} {N : ℕ} (hN : 0 < N) (hB : 0 ≤ B) (_hK : 0 ≤ K)
    (E : RHMatrix) (Ψ : ℝ → ℂ → RHMatrix) (ξ : ℂ) (k : ℕ) {x : ℝ}
    (_hx : 0 ≤ x)
    (h : ContDiffAt ℝ k (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x)
    (hE : ‖E‖ * ‖E⁻¹‖ ≤ B * (N : ℝ))
    (hΨ : ‖iteratedDeriv k (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x‖ ≤
      K * rho a k x / (N : ℝ)^2) :
    ‖iteratedDeriv k (jacobiLeftMatchingPerturbation E Ψ ξ) x‖ ≤
      (B * K) * rho a k x / (N : ℝ) := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    _ ≤ (‖E‖ * ‖E⁻¹‖) *
        ‖iteratedDeriv k (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x‖ :=
      norm_iteratedDeriv_jacobiLeftMatchingPerturbation_le E Ψ ξ k x h
    _ ≤ (B * (N : ℝ)) * (K * rho a k x / (N : ℝ)^2) :=
      mul_le_mul hE hΨ (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- The actual normalized model is smooth in positive time at every exterior
spectral point. This follows from the global matching-circle reconstruction,
not from a differentiated infinity expansion. -/
theorem contDiffAt_modelRH_normalized_exterior {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x))
    {ξ : ℂ} (hξ : ξ ∈ rhDomain) (hξr : 1 / 2 < ‖ξ‖)
    {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  obtain ⟨A, hA, hAdet, hAMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  have hR : (0 : ℝ) < 1/2 := by norm_num
  have hR₁ : (1/2 : ℝ) < 1 := by norm_num
  obtain ⟨D, hRep⟩ := exists_matrixCircleMatchingDefectFamily
    (T := 2 * Real.pi) ha hR hR₁ hA
  have hD := contDiffOn_matrixCircleLInf_actualMatchingDefect ha hR hR₁ hA hRep
  have hBij := matchingCircleEquationOperator_bijective ha hR hR₁ hA hAdet hAMatch D hRep
  have he := contDiffAt_matrixCircleTimeDensity_of_bijective
    (hD.contDiffAt (Ioi_mem_nhds hx)) (hBij x hx)
  let L := (rhCircleCauchyEvaluationCLM (2 * Real.pi) (1/2) ξ).restrictScalars ℝ
  have hEq : (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) =ᶠ[𝓝 x]
      (fun y => (1 + L (matrixCircleTimeDensity (D y))) *
        (besselZeroModel a ξ * rhInfinityNormalizer ξ) - 1) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    obtain ⟨Φ, hΦ, _, hOut⟩ :=
      exists_modelRH_of_matching_defect_with_evaluation ha hR hR₁ hA hAdet hAMatch D hRep y hy
    have hFun := hΦ.function_unique (hModel y hy)
    rw [← hFun, hOut ξ hξ hξr, Matrix.mul_assoc]
    rfl
  exact (((contDiffAt_const.add (L.contDiff.contDiffAt.comp x he)).mul
    contDiffAt_const).sub contDiffAt_const).congr_of_eventuallyEq hEq

/-- All actual model normalization jets are `O(ρ/|ξ|)`, on one positive-time
interval and one exterior region common to every derivative order. -/
theorem modelRH_uniform_normalized_time_jets {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε S : ℝ, 0 < ε ∧ 1 ≤ S ∧
      ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ ξ ∈ rhDomain, S ≤ ‖ξ‖ →
        ∀ x ∈ Ioc (0 : ℝ) ε,
          ‖iteratedDeriv k (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x‖ ≤
            K * rho a k x / ‖ξ‖ := by
  obtain ⟨εR, S, hεR, hS, hR⟩ := modelRH_uniform_spectral_time_jet_remainder ha hModel
  obtain ⟨εC, hεC, _, hCS, _, hCB⟩ :=
    modelRH_coefficient_higher_derivatives_uniform (ι := Unit) ha zero_lt_one
      (C := fun _ => C) (fun _ x hx => ⟨Ψ x, hModel x hx.1⟩)
  let ε := min εR (εC/2)
  refine ⟨ε, max S 1, lt_min hεR (by positivity), le_max_right _ _, fun k => ?_⟩
  obtain ⟨K, hK, hKB⟩ := hR k
  obtain ⟨B, hB, hBB⟩ := hCB k
  refine ⟨B+K, by positivity, fun ξ hξ hξS x hx => ?_⟩
  have hxR : x ∈ Ioc (0 : ℝ) εR := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have hxC : x ∈ Ioo (0 : ℝ) εC := ⟨hx.1, by
    have := hx.2.trans (min_le_right εR (εC/2)); linarith⟩
  have hξ1 : 1 ≤ ‖ξ‖ := (le_max_right _ _).trans hξS
  have hξ0 : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ1
  have hc : ContDiffAt ℝ k C x :=
    ((hCS ()).contDiffAt (isOpen_Ioo.mem_nhds hxC)).of_le (by simp)
  have hn : ContDiffAt ℝ k (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) x :=
    (contDiffAt_modelRH_normalized_exterior ha hModel hξ (by linarith) hx.1).of_le (by simp)
  have hsc : ContDiffAt ℝ k (fun y => ξ⁻¹ • C y) x := hc.const_smul ξ⁻¹
  have hr : ContDiffAt ℝ k (fun y => modelNormalizationRemainder Ψ C y ξ) x :=
    hn.sub hsc
  have heq : (fun y => Ψ y ξ * rhInfinityNormalizer ξ - 1) =
      (fun y => ξ⁻¹ • C y + modelNormalizationRemainder Ψ C y ξ) := by
    funext y; simp only [modelNormalizationRemainder]; module
  rw [heq, iteratedDeriv_fun_add hsc hr,
    iteratedDeriv_fun_const_smul hc]
  calc
    _ ≤ ‖ξ⁻¹ • iteratedDeriv k C x‖ +
        ‖iteratedDeriv k (fun y => modelNormalizationRemainder Ψ C y ξ) x‖ := norm_add_le _ _
    _ ≤ B * rho a k x / ‖ξ‖ + K * rho a k x / ‖ξ‖^2 := by
      apply add_le_add
      · rw [norm_smul, norm_inv, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hBB () x hxC) (inv_nonneg.mpr hξ0.le)
      · exact hKB ξ hξ ((le_max_left _ _).trans hξS) x hxR
    _ ≤ (B+K) * rho a k x / ‖ξ‖ := by
      have hρ := rho_nonneg a k hx.1.le
      apply (le_div_iff₀ hξ0).mpr
      have hcancel : (B * rho a k x / ‖ξ‖ + K * rho a k x / ‖ξ‖^2) * ‖ξ‖ =
          B * rho a k x + K * rho a k x / ‖ξ‖ := by field_simp
      rw [hcancel]
      have hdiv : K * rho a k x / ‖ξ‖ ≤ K * rho a k x :=
        div_le_self (by positivity) hξ1
      nlinarith

/-- The fourth-root diagonal in the literal matching prefactor. -/
def jacobiMatchingQuarter (ξ : ℂ) : RHMatrix :=
  rhDiagonal (ξ ^ (1/4 : ℂ)) (ξ ^ (-1/4 : ℂ))

/-- Both quarter-power factors have determinant one off the origin. -/
theorem det_jacobiMatchingQuarter {ξ : ℂ} (hξ : ξ ≠ 0) :
    (jacobiMatchingQuarter ξ).det = 1 := by
  have hp : ξ ^ (1/4 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  rw [jacobiMatchingQuarter, det_rhDiagonal,
    show (-1/4 : ℂ) = -(1/4 : ℂ) by ring, Complex.cpow_neg, mul_inv_cancel₀ hp]

theorem inv_jacobiMatchingQuarter {ξ : ℂ} (hξ : ξ ≠ 0) :
    (jacobiMatchingQuarter ξ)⁻¹ = rhDiagonal (ξ ^ (-1/4 : ℂ)) (ξ ^ (1/4 : ℂ)) := by
  apply Matrix.inv_eq_left_inv
  have hp : ξ ^ (1/4 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  rw [jacobiMatchingQuarter, rhDiagonal_mul_diagonal,
    show (-1/4 : ℂ) = -(1/4 : ℂ) by ring, Complex.cpow_neg,
    inv_mul_cancel₀ hp, mul_inv_cancel₀ hp]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhDiagonal]

private theorem norm_jacobi_quarter_diagonal_le {ξ : ℂ} (hξ : 1 ≤ ‖ξ‖) :
    ‖rhDiagonal (ξ ^ (1/4 : ℂ)) (ξ ^ (-1/4 : ℂ))‖ ≤ ‖ξ‖ ^ (1/4 : ℝ) := by
  have hd : rhDiagonal (ξ ^ (1/4 : ℂ)) (ξ ^ (-1/4 : ℂ)) =
      Matrix.diagonal ![ξ ^ (1/4 : ℂ), ξ ^ (-1/4 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  rw [hd]
  rw [Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖ξ ^ (1/4 : ℂ)‖ ≤ _
    rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
  · change ‖ξ ^ (-1/4 : ℂ)‖ ≤ _
    rw [show (-1/4 : ℂ) = ((-1/4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)

/-- The quarter-power conjugation has condition number at most `|ξ|^(1/2)`.
This factor cannot be suppressed uniformly in the Jacobi rank. -/
theorem norm_jacobiMatchingQuarter_mul_inv_le {ξ : ℂ} (hξ : 1 ≤ ‖ξ‖) :
    ‖jacobiMatchingQuarter ξ‖ * ‖(jacobiMatchingQuarter ξ)⁻¹‖ ≤ ‖ξ‖ ^ (1/2 : ℝ) := by
  have hξ0 : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hξ)
  have hP := norm_jacobi_quarter_diagonal_le hξ
  have hM : ‖(jacobiMatchingQuarter ξ)⁻¹‖ ≤ ‖ξ‖ ^ (1/4 : ℝ) := by
    rw [inv_jacobiMatchingQuarter hξ0]
    have hd : rhDiagonal (ξ ^ (-1/4 : ℂ)) (ξ ^ (1/4 : ℂ)) =
        Matrix.diagonal ![ξ ^ (-1/4 : ℂ), ξ ^ (1/4 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
    rw [hd]
    rw [Matrix.linfty_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · change ‖ξ ^ (-1/4 : ℂ)‖ ≤ _
      rw [show (-1/4 : ℂ) = ((-1/4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
      exact Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
    · change ‖ξ ^ (1/4 : ℂ)‖ ≤ _
      rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
  calc
    _ ≤ (‖ξ‖ ^ (1/4 : ℝ)) * (‖ξ‖ ^ (1/4 : ℝ)) :=
      mul_le_mul hP hM (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

/-- The remaining fixed conjugator is charged only its condition number. -/
theorem norm_jacobiMatchingPrefactor_condition_le (F : RHMatrix) {ξ : ℂ}
    (hξ : 1 ≤ ‖ξ‖) :
    ‖F * jacobiMatchingQuarter ξ‖ * ‖(F * jacobiMatchingQuarter ξ)⁻¹‖ ≤
      (‖F‖ * ‖F⁻¹‖) * ‖ξ‖ ^ (1/2 : ℝ) := by
  rw [Matrix.mul_inv_rev]
  calc
    _ ≤ (‖F‖ * ‖jacobiMatchingQuarter ξ‖) *
        (‖(jacobiMatchingQuarter ξ)⁻¹‖ * ‖F⁻¹‖) :=
      mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _) (by positivity)
    _ = (‖F‖ * ‖F⁻¹‖) *
        (‖jacobiMatchingQuarter ξ‖ * ‖(jacobiMatchingQuarter ξ)⁻¹‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_jacobiMatchingQuarter_mul_inv_le hξ) (by positivity)

/-- Exact rank growth of the matching prefactor from the upper coordinate bound. -/
theorem norm_jacobiMatchingPrefactor_condition_le_rank
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (F : RHMatrix) {N : ℕ} {ξ : ℂ}
    (hξ : 1 ≤ ‖ξ‖) (hξN : ‖ξ‖ ≤ (6*r)*(N : ℝ)^2)
    (hF : ‖F‖ * ‖F⁻¹‖ ≤ B) :
    ‖F * jacobiMatchingQuarter ξ‖ * ‖(F * jacobiMatchingQuarter ξ)⁻¹‖ ≤
      (B * Real.sqrt (6*r)) * (N : ℝ) := by
  have hs : ‖ξ‖ ^ (1/2 : ℝ) ≤ Real.sqrt (6*r) * (N : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc
      _ ≤ Real.sqrt ((6*r)*(N : ℝ)^2) := Real.sqrt_le_sqrt hξN
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg N)]
  exact (norm_jacobiMatchingPrefactor_condition_le F hξ).trans
    ((mul_le_mul hF hs (by positivity) hB).trans_eq (by ring))

/-- The left-circle matching estimate with its precise uniformity scope. The
positive time interval and spatial disk depend only on the model shape `a`;
the sufficient-rank cutoff also depends on the fixed circle radius. Any
uniformly bounded fixed conjugator (in particular the Jacobi outer/weight
conjugator) may then be inserted, without shrinking the time interval. -/
theorem modelRH_jacobiLeftMatching_time_jets {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      ∀ r : ℝ, 0 < r → r < η →
        ∃ N₀ : ℕ, 0 < N₀ ∧
          ∀ (B : ℝ), 0 ≤ B → ∀ F : ℕ → ℂ → RHMatrix,
            (∀ N z, z ∈ Metric.sphere (0 : ℂ) r → ‖F N z‖ * ‖(F N z)⁻¹‖ ≤ B) →
            ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ N : ℕ, N₀ ≤ N →
              ∀ z ∈ Metric.sphere (0 : ℂ) r, jacobiLocalCoordinate N z ∈ rhDomain →
                ∀ x ∈ Ioc (0 : ℝ) ε,
                  ‖iteratedDeriv k (jacobiLeftMatchingPerturbation
                    (F N z * jacobiMatchingQuarter (jacobiLocalCoordinate N z)) Ψ
                    (jacobiLocalCoordinate N z)) x‖ ≤ K * rho a k x / (N : ℝ) := by
  obtain ⟨ε, S, hε, hS, hNorm⟩ := modelRH_uniform_normalized_time_jets ha hModel
  obtain ⟨η, hη, hCoord⟩ := exists_jacobiLocalCoordinate_matching_circle
  refine ⟨ε, η, hε, hη, fun r hr hrη => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (S/(2*r)))
  have hN₀pos : 0 < N₀ := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN₀.le))
  have hLarge (N : ℕ) (hN : N₀ ≤ N) : S ≤ (2*r)*(N : ℝ)^2 := by
    have hn : 1 ≤ (N : ℝ) := (le_max_left _ _).trans (hN₀.le.trans (Nat.cast_le.mpr hN))
    have hb : S/(2*r) ≤ (N : ℝ) :=
      (le_max_right _ _).trans (hN₀.le.trans (Nat.cast_le.mpr hN))
    have hb' := (div_le_iff₀ (by positivity : 0 < 2*r)).mp hb
    nlinarith [sq_nonneg ((N : ℝ)-1)]
  refine ⟨N₀, hN₀pos, fun B hB F hF k => ?_⟩
  obtain ⟨K, hK, hKB⟩ := hNorm k
  let D := (B+1)*Real.sqrt (6*r)
  have hD : 0 < D := mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨D*(K/(2*r)), by positivity, fun N hN z hz hξ x hx => ?_⟩
  have hNp : 0 < N := hN₀pos.trans_le hN
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hNp
  obtain ⟨hlo, hhi⟩ := hCoord r hr hrη N z hz
  have hξS : S ≤ ‖jacobiLocalCoordinate N z‖ := (hLarge N hN).trans hlo
  have hξ1 : 1 ≤ ‖jacobiLocalCoordinate N z‖ := hS.trans hξS
  have hξ0 : 0 < ‖jacobiLocalCoordinate N z‖ := lt_of_lt_of_le zero_lt_one hξ1
  have he : ‖F N z * jacobiMatchingQuarter (jacobiLocalCoordinate N z)‖ *
      ‖(F N z * jacobiMatchingQuarter (jacobiLocalCoordinate N z))⁻¹‖ ≤ D*(N : ℝ) := by
    exact (norm_jacobiMatchingPrefactor_condition_le_rank hr (by linarith : 0 ≤ B+1)
      (F N z) hξ1 hhi ((hF N z hz).trans (by linarith)))
  apply norm_iteratedDeriv_jacobiLeftMatchingPerturbation_le_div_rank hNp hD.le
    (by positivity) _ Ψ _ k hx.1.le
    ((contDiffAt_modelRH_normalized_exterior ha hModel hξ (by linarith) hx.1).of_le (by simp)) he
  calc
    _ ≤ K * rho a k x / ‖jacobiLocalCoordinate N z‖ := hKB _ hξ hξS x hx
    _ ≤ K * rho a k x / ((2*r)*(N : ℝ)^2) :=
      div_le_div_of_nonneg_left (by positivity [rho_nonneg a k hx.1.le]) (by positivity) hlo
    _ = _ := by field_simp

/-- Actual model coefficients are smooth independently of their choice of
positive-time representatives. -/
theorem contDiffAt_modelRH_coefficient {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x))
    {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ C x := by
  obtain ⟨D, hD, hModelD⟩ := exists_modelRH_coefficient_smooth ha
  have hEq : C =ᶠ[𝓝 x] D := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    obtain ⟨Φ, hΦ⟩ := hModelD y hy
    exact (hModel y hy).coefficient_unique hΦ
  exact (hD.contDiffAt (Ioi_mem_nhds hx)).congr_of_eventuallyEq hEq

/-- The `|ξ|⁻²` remainder is a genuine smooth time family. -/
theorem contDiffAt_modelRH_remainder_exterior {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x))
    {ξ : ℂ} (hξ : ξ ∈ rhDomain) (hξr : 1/2 < ‖ξ‖)
    {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun y => modelNormalizationRemainder Ψ C y ξ) x := by
  exact (contDiffAt_modelRH_normalized_exterior ha hModel hξ hξr hx).sub
    ((contDiffAt_modelRH_coefficient ha hModel hx).const_smul ξ⁻¹)

/-- The separately conjugated remainder term in (109). -/
def jacobiLeftMatchingRemainder (E : RHMatrix) (Ψ : ℝ → ℂ → RHMatrix)
    (C : ℝ → RHMatrix) (ξ : ℂ) (x : ℝ) : RHMatrix :=
  E * modelNormalizationRemainder Ψ C x ξ * E⁻¹

theorem iteratedDeriv_jacobiLeftMatchingRemainder
    (E : RHMatrix) (Ψ : ℝ → ℂ → RHMatrix) (C : ℝ → RHMatrix)
    (ξ : ℂ) (k : ℕ) (x : ℝ)
    (h : ContDiffAt ℝ k (fun y => modelNormalizationRemainder Ψ C y ξ) x) :
    iteratedDeriv k (jacobiLeftMatchingRemainder E Ψ C ξ) x =
      E * iteratedDeriv k (fun y => modelNormalizationRemainder Ψ C y ξ) x * E⁻¹ := by
  let L : RHMatrix →L[ℝ] RHMatrix :=
    (((ContinuousLinearMap.mul ℂ RHMatrix).flip E⁻¹).comp
      (ContinuousLinearMap.mul ℂ RHMatrix E)).restrictScalars ℝ
  change iteratedDeriv k (L ∘ (fun y => modelNormalizationRemainder Ψ C y ξ)) x = _
  simp only [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left h le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rfl

/-- The fourth-root prefactor changes the remainder rate from `N⁻⁴` to `N⁻³`.
The sharper remainder rate is separated from the leading `N⁻¹` matching term. -/
theorem modelRH_jacobiLeftMatching_remainder_time_jets {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      ∀ r : ℝ, 0 < r → r < η →
        ∃ N₀ : ℕ, 0 < N₀ ∧
          ∀ (B : ℝ), 0 ≤ B → ∀ F : ℕ → ℂ → RHMatrix,
            (∀ N z, z ∈ Metric.sphere (0 : ℂ) r → ‖F N z‖ * ‖(F N z)⁻¹‖ ≤ B) →
            ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ N : ℕ, N₀ ≤ N →
              ∀ z ∈ Metric.sphere (0 : ℂ) r, jacobiLocalCoordinate N z ∈ rhDomain →
                ∀ x ∈ Ioc (0 : ℝ) ε,
                  ‖iteratedDeriv k (jacobiLeftMatchingRemainder
                    (F N z * jacobiMatchingQuarter (jacobiLocalCoordinate N z)) Ψ C
                    (jacobiLocalCoordinate N z)) x‖ ≤ K * rho a k x / (N : ℝ)^3 := by
  obtain ⟨ε, S₀, hε, hS₀, hRem⟩ := modelRH_uniform_spectral_time_jet_remainder ha hModel
  let S := max S₀ 1
  have hS : 1 ≤ S := le_max_right _ _
  obtain ⟨η, hη, hCoord⟩ := exists_jacobiLocalCoordinate_matching_circle
  refine ⟨ε, η, hε, hη, fun r hr hrη => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (S/(2*r)))
  have hN₀pos : 0 < N₀ := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN₀.le))
  have hLarge (N : ℕ) (hN : N₀ ≤ N) : S ≤ (2*r)*(N : ℝ)^2 := by
    have hn : 1 ≤ (N : ℝ) := (le_max_left _ _).trans (hN₀.le.trans (Nat.cast_le.mpr hN))
    have hb : S/(2*r) ≤ (N : ℝ) :=
      (le_max_right _ _).trans (hN₀.le.trans (Nat.cast_le.mpr hN))
    have hb' := (div_le_iff₀ (by positivity : 0 < 2*r)).mp hb
    nlinarith [sq_nonneg ((N : ℝ)-1)]
  refine ⟨N₀, hN₀pos, fun B hB F hF k => ?_⟩
  obtain ⟨K, hK, hKB⟩ := hRem k
  let D := (B+1)*Real.sqrt (6*r)
  have hD : 0 < D := mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨D*K/(2*r)^2, by positivity, fun N hN z hz hξ x hx => ?_⟩
  have hNp : 0 < N := hN₀pos.trans_le hN
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hNp
  obtain ⟨hlo, hhi⟩ := hCoord r hr hrη N z hz
  have hξS : S ≤ ‖jacobiLocalCoordinate N z‖ := (hLarge N hN).trans hlo
  have hξ1 : 1 ≤ ‖jacobiLocalCoordinate N z‖ := hS.trans hξS
  have hξ0 : 0 < ‖jacobiLocalCoordinate N z‖ := lt_of_lt_of_le zero_lt_one hξ1
  have he : ‖F N z * jacobiMatchingQuarter (jacobiLocalCoordinate N z)‖ *
      ‖(F N z * jacobiMatchingQuarter (jacobiLocalCoordinate N z))⁻¹‖ ≤ D*(N : ℝ) := by
    exact norm_jacobiMatchingPrefactor_condition_le_rank hr (by linarith : 0 ≤ B+1)
      (F N z) hξ1 hhi ((hF N z hz).trans (by linarith))
  rw [iteratedDeriv_jacobiLeftMatchingRemainder _ Ψ C _ k x
    ((contDiffAt_modelRH_remainder_exterior ha hModel hξ (by linarith) hx.1).of_le (by simp))]
  calc
    _ ≤ (‖F N z * jacobiMatchingQuarter (jacobiLocalCoordinate N z)‖ *
        ‖(F N z * jacobiMatchingQuarter (jacobiLocalCoordinate N z))⁻¹‖) *
        ‖iteratedDeriv k (fun y => modelNormalizationRemainder Ψ C y (jacobiLocalCoordinate N z)) x‖ := by
      exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans_eq (by ring)
    _ ≤ (D*(N : ℝ)) * (K * rho a k x / ‖jacobiLocalCoordinate N z‖^2) :=
      mul_le_mul he (hKB _ hξ ((le_max_left _ _).trans hξS) x hx) (norm_nonneg _) (by positivity)
    _ ≤ (D*(N : ℝ)) * (K * rho a k x / ((2*r)*(N : ℝ)^2)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity [rho_nonneg a k hx.1.le]) (by positivity)
        (pow_le_pow_left₀ (by positivity) hlo 2)
    _ = _ := by field_simp

/-- The time-independent part of the actual prefactor in (103). -/
def jacobiLeftFixedConjugator (N : ℕ) (a b : ℝ) (z : ℂ) : RHMatrix :=
  jacobiOuterParametrix a b z *
    jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z) * jacobiLocalMixMinus

/-- Exact separation of the fourth-root factor from the actual donor prefactor. -/
theorem jacobiLocalPrincipalPrefactor_eq_fixedConjugator (N : ℕ) (a b : ℝ) (z : ℂ) :
    jacobiLocalPrincipalPrefactor N a b z =
      jacobiLeftFixedConjugator N a b z * jacobiMatchingQuarter (jacobiLocalCoordinate N z) := by
  unfold jacobiLocalPrincipalPrefactor jacobiLeftFixedConjugator jacobiMatchingQuarter
  rw [show (-1/4 : ℂ) = -(1/4 : ℂ) by ring, Complex.cpow_neg]

/-- The literal left-circle symbol (103), in equivalent normalized-model form.
Its identification with `P⁽⁰⁾(P∞)⁻¹` is a separate local-parametrix theorem. -/
def jacobiLeftMatchingJump (N : ℕ) (a b : ℝ) (Ψ : ℝ → ℂ → RHMatrix)
    (x : ℝ) (z : ℂ) : RHMatrix :=
  jacobiLocalPrincipalPrefactor N a b z *
    (Ψ x (jacobiLocalCoordinate N z) * rhInfinityNormalizer (jacobiLocalCoordinate N z)) *
    (jacobiLocalPrincipalPrefactor N a b z)⁻¹

/-- The exact equation-(103) conjugation, with the fourth-root factors displayed. -/
theorem jacobiLeftMatchingJump_eq_quarter_conjugation
    (N : ℕ) (a b : ℝ) (Ψ : ℝ → ℂ → RHMatrix) (x : ℝ) (z : ℂ) :
    jacobiLeftMatchingJump N a b Ψ x z =
      jacobiLeftFixedConjugator N a b z *
        (jacobiMatchingQuarter (jacobiLocalCoordinate N z) *
          (Ψ x (jacobiLocalCoordinate N z) * rhInfinityNormalizer (jacobiLocalCoordinate N z)) *
          (jacobiMatchingQuarter (jacobiLocalCoordinate N z))⁻¹) *
        (jacobiLeftFixedConjugator N a b z)⁻¹ := by
  rw [jacobiLeftMatchingJump, jacobiLocalPrincipalPrefactor_eq_fixedConjugator,
    Matrix.mul_inv_rev]
  noncomm_ring

private theorem norm_matching_matrix_le_two_entryBound {A : RHMatrix} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A‖ ≤ 2*B := by
  rw [Matrix.linfty_opNorm_def]
  let b : NNReal := ⟨B, hB⟩
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖A i j‖₊)) : ℝ)) ≤ ((↑(2*b) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  calc
    (∑ j : Fin 2, ‖A i j‖₊) ≤ ∑ _j : Fin 2, b :=
      Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.mp (h i j)
    _ = _ := by simp [two_mul]

private theorem norm_matching_matrix_inv_le_two_entryBound {A : RHMatrix} {B : ℝ}
    (hdet : A.det = 1) (hB : 0 ≤ B) (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A⁻¹‖ ≤ 2*B := by
  rw [Matrix.inv_def, hdet]
  simp only [Ring.inverse_one, one_smul]
  apply norm_matching_matrix_le_two_entryBound hB
  intro i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · simpa using h 1 1
  · simpa using h 0 1
  · simpa using h 1 0
  · simpa using h 0 0

/-- Uniform outer-matrix and inverse bounds on a fixed small left circle,
including both sides of the branch cut and every real endpoint exponent. -/
theorem exists_jacobiOuterParametrix_left_circle_bound (a b : ℝ) {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1/2) :
    ∃ B > (0 : ℝ), ∀ z ∈ Metric.sphere (0 : ℂ) r, z ∈ jacobiOuterDomain →
      ‖jacobiOuterParametrix a b z‖ ≤ B ∧ ‖(jacobiOuterParametrix a b z)⁻¹‖ ≤ B := by
  obtain ⟨C, hC, hCB⟩ := jacobiOuterParametrix_left_growth a b
  let D := C*(r ^ (-(a/2)-1/4) + r ^ (a/2-1/4))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨2*D, by positivity, fun z hz hzo => ?_⟩
  have hzr : ‖z‖ = r := by simpa only [dist_eq_norm, sub_zero] using Metric.mem_sphere.mp hz
  have hEntry : ∀ i j, ‖jacobiOuterParametrix a b z i j‖ ≤ D := by
    intro i j
    obtain ⟨h₀, h₁⟩ := hCB z hzo (hzr ▸ hr₁) i
    rw [hzr] at h₀ h₁
    fin_cases j
    · exact h₀.trans (by dsimp [D]; nlinarith [Real.rpow_pos_of_pos hr (a/2-1/4)])
    · exact h₁.trans (by dsimp [D]; nlinarith [Real.rpow_pos_of_pos hr (-(a/2)-1/4)])
  exact ⟨norm_matching_matrix_le_two_entryBound hD.le hEntry,
    norm_matching_matrix_inv_le_two_entryBound (det_jacobiOuterParametrix a b hzo) hD.le hEntry⟩

/-- Branch-independent size of the actual left weight root. -/
theorem norm_jacobiLocalWeightRoot (a b : ℝ) (z : ℂ) :
    ‖jacobiLocalWeightRoot a b z‖ = ‖z‖ ^ (a/2) * ‖1-z‖ ^ (b/2) := by
  simp only [jacobiLocalWeightRoot, norm_mul,
    show (a : ℂ)/2 = ((a/2 : ℝ) : ℂ) by push_cast; rfl,
    show (b : ℂ)/2 = ((b/2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, norm_neg]

/-- The actual weight and its inverse are uniformly bounded on a fixed small
left circle for arbitrary real `a,b`. -/
theorem exists_jacobiLocalWeightRoot_left_circle_bound (a b : ℝ) {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1/2) :
    ∃ B > (0 : ℝ), ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖jacobiLocalWeightRoot a b z‖ ≤ B ∧ ‖(jacobiLocalWeightRoot a b z)⁻¹‖ ≤ B := by
  let B := (r^(a/2) + r^(-(a/2))) * (2:ℝ)^|b/2|
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun z hz => ?_⟩
  have hzr : ‖z‖ = r := by simpa only [dist_eq_norm, sub_zero] using Metric.mem_sphere.mp hz
  have hdist : (1/2:ℝ) ≤ ‖1-z‖ ∧ ‖1-z‖ ≤ 2 := by
    have hu := norm_sub_le (1:ℂ) z
    have hl := norm_sub_norm_le (1:ℂ) z
    simp only [norm_one, hzr] at hu hl
    constructor <;> linarith
  have hp := jacobiOuter_rpow_bound (b/2) hdist.1 hdist.2
  have hm := jacobiOuter_rpow_bound (-(b/2)) hdist.1 hdist.2
  rw [abs_neg] at hm
  constructor
  · rw [norm_jacobiLocalWeightRoot, hzr]
    calc
      _ ≤ r^(a/2) * (2:ℝ)^|b/2| := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ B := by dsimp [B]; nlinarith [Real.rpow_pos_of_pos hr (-(a/2)), Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) |b/2|]
  · rw [norm_inv, norm_jacobiLocalWeightRoot, hzr, mul_inv_rev,
      ← Real.rpow_neg (by positivity : 0 ≤ ‖1-z‖), ← Real.rpow_neg hr.le]
    calc
      _ ≤ (2:ℝ)^|b/2| * r^(-(a/2)) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ B := by dsimp [B]; nlinarith [Real.rpow_pos_of_pos hr (a/2), Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) |b/2|]

private theorem jacobiLocalMatchingDiagonal_entry_bound (N : ℕ) (W : ℂ) (i j : Fin 2) :
    ‖jacobiLocalMatchingDiagonal N W i j‖ ≤ ‖W‖ + ‖W⁻¹‖ := by
  fin_cases i <;> fin_cases j
  · change ‖(-1:ℂ)^N * W * I‖ ≤ _
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_I, mul_one]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · change ‖(0:ℂ)‖ ≤ _
    rw [norm_zero]; positivity
  · change ‖(0:ℂ)‖ ≤ _
    rw [norm_zero]; positivity
  · change ‖((-1:ℂ)^N * W * I)⁻¹‖ ≤ _
    simp only [norm_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_I, mul_one]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- The fixed outer/weight/mixing conjugator has a rank-independent condition
number on the actual left circle, for every real pair of endpoint exponents. -/
theorem exists_jacobiLeftFixedConjugator_circle_bound (a b : ℝ) {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1/2) :
    ∃ B > (0 : ℝ), ∀ N z, z ∈ Metric.sphere (0 : ℂ) r → z ∈ jacobiOuterDomain →
      ‖jacobiLeftFixedConjugator N a b z‖ *
        ‖(jacobiLeftFixedConjugator N a b z)⁻¹‖ ≤ B := by
  obtain ⟨P, hP, hPB⟩ := exists_jacobiOuterParametrix_left_circle_bound a b hr hr₁
  obtain ⟨W, hW, hWB⟩ := exists_jacobiLocalWeightRoot_left_circle_bound a b hr hr₁
  let D := 4*W
  let M := ‖jacobiLocalMixMinus‖
  let M' := ‖jacobiLocalMixMinus⁻¹‖
  refine ⟨(P*D*M)*(M'*D*P)+1, by dsimp [D,M,M']; positivity, fun N z hz hzo => ?_⟩
  obtain ⟨hPz,hPiz⟩ := hPB z hz hzo
  obtain ⟨hWz,hWiz⟩ := hWB z hz
  have hEntry : ∀ i j, ‖jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z) i j‖ ≤ 2*W :=
    fun i j => (jacobiLocalMatchingDiagonal_entry_bound N _ i j).trans (by linarith)
  have hD : ‖jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z)‖ ≤ D :=
    (norm_matching_matrix_le_two_entryBound (by positivity) hEntry).trans_eq (by dsimp [D]; ring)
  have hDi : ‖(jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z))⁻¹‖ ≤ D :=
    (norm_matching_matrix_inv_le_two_entryBound
      (det_jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot_ne_zero a b
        (jacobiOuterDomain_ne_zero hzo) (jacobiOuterDomain_ne_one hzo)))
      (by positivity) hEntry).trans_eq (by dsimp [D]; ring)
  have hF : ‖jacobiLeftFixedConjugator N a b z‖ ≤ P*D*M := by
    unfold jacobiLeftFixedConjugator
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul hPz hD (norm_nonneg _) hP.le)) (norm_nonneg _)))
  have hFi : ‖(jacobiLeftFixedConjugator N a b z)⁻¹‖ ≤ M'*D*P := by
    unfold jacobiLeftFixedConjugator
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      _ ≤ ‖jacobiLocalMixMinus⁻¹‖ *
          (‖(jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z))⁻¹‖ *
            ‖(jacobiOuterParametrix a b z)⁻¹‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ _ := by dsimp [M']; nlinarith [mul_le_mul hDi hPiz (norm_nonneg _) (by dsimp [D]; positivity), norm_nonneg (jacobiLocalMixMinus⁻¹)]
  exact (mul_le_mul hF hFi (norm_nonneg _) (by dsimp [D,M]; positivity)).trans (by linarith)

theorem det_jacobiLeftFixedConjugator (N : ℕ) (a b : ℝ) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) : (jacobiLeftFixedConjugator N a b z).det = 1 := by
  simp only [jacobiLeftFixedConjugator, Matrix.det_mul, det_jacobiOuterParametrix a b hz,
    det_jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot_ne_zero a b
      (jacobiOuterDomain_ne_zero hz) (jacobiOuterDomain_ne_one hz)), det_jacobiLocalMixMinus, one_mul]

theorem det_jacobiLocalPrincipalPrefactor_exterior (N : ℕ) (a b : ℝ) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) (hξ : jacobiLocalCoordinate N z ≠ 0) :
    (jacobiLocalPrincipalPrefactor N a b z).det = 1 := by
  rw [jacobiLocalPrincipalPrefactor_eq_fixedConjugator, Matrix.det_mul,
    det_jacobiLeftFixedConjugator N a b hz, det_jacobiMatchingQuarter hξ, one_mul]

/-- Exact perturbation identity for the actual symbol; no model equation or
parametrix construction is assumed by this matrix algebra. -/
theorem jacobiLeftMatchingJump_sub_one (N : ℕ) (a b : ℝ)
    (Ψ : ℝ → ℂ → RHMatrix) (x : ℝ) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) (hξ : jacobiLocalCoordinate N z ≠ 0) :
    jacobiLeftMatchingJump N a b Ψ x z - 1 =
      jacobiLeftMatchingPerturbation (jacobiLocalPrincipalPrefactor N a b z) Ψ
        (jacobiLocalCoordinate N z) x := by
  have hdet := det_jacobiLocalPrincipalPrefactor_exterior N a b hz hξ
  unfold jacobiLeftMatchingJump jacobiLeftMatchingPerturbation
  rw [mul_sub, sub_mul, mul_one, Matrix.mul_nonsing_inv _ (hdet ▸ isUnit_one)]

set_option maxHeartbeats 650000 in
/-- Actual left-circle jump bound (103), (111)–(112), at the faithful `N⁻¹`
rate. The time interval, disk and sufficient-rank cutoff are chosen before
`b`, so no dependence on the second endpoint exponent or the rank is hidden
in the small-time window. All time derivatives are native `iteratedDeriv`.
The statement concerns off-cut circle points; ray boundary traces are separate. -/
theorem jacobiLeftMatchingJump_time_jets {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      ∀ r : ℝ, 0 < r → r < η →
        ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ b : ℝ,
          ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ N : ℕ, N₀ ≤ N →
            ∀ z ∈ Metric.sphere (0 : ℂ) r, z ∈ jacobiOuterDomain →
              jacobiLocalCoordinate N z ∈ rhDomain → ∀ x ∈ Ioc (0 : ℝ) ε,
                ‖iteratedDeriv k (fun y => jacobiLeftMatchingJump N a b Ψ y z - 1) x‖ ≤
                  K * rho a k x / (N : ℝ) := by
  classical
  obtain ⟨ε, η, hε, hη, hGeneric⟩ := modelRH_jacobiLeftMatching_time_jets ha hModel
  refine ⟨ε, min η (1/2), hε, lt_min hη (by norm_num), fun r hr hrη => ?_⟩
  obtain ⟨N₀, hN₀, hNB⟩ := hGeneric r hr (hrη.trans_le (min_le_left _ _))
  refine ⟨N₀, hN₀, fun b => ?_⟩
  obtain ⟨B, hB, hFB⟩ := exists_jacobiLeftFixedConjugator_circle_bound a b hr
    ((hrη.trans_le (min_le_right _ _)).le)
  let F (N : ℕ) (z : ℂ) : RHMatrix :=
    if z ∈ jacobiOuterDomain then jacobiLeftFixedConjugator N a b z else 0
  have hF : ∀ N z, z ∈ Metric.sphere (0 : ℂ) r → ‖F N z‖ * ‖(F N z)⁻¹‖ ≤ B := by
    intro N z hz
    by_cases hzo : z ∈ jacobiOuterDomain
    · simpa only [F, ite_eq_left hzo] using hFB N z hz hzo
    · simp only [F, ite_eq_right hzo, norm_zero, zero_mul]; exact hB.le
  intro k
  obtain ⟨K, hK, hKB⟩ := hNB B hB.le F hF k
  refine ⟨K, hK, fun N hN z hz hzo hξ x hx => ?_⟩
  have hξ0 : jacobiLocalCoordinate N z ≠ 0 := hξ.1
  have hEq : (fun y => jacobiLeftMatchingJump N a b Ψ y z - 1) =
      jacobiLeftMatchingPerturbation (jacobiLocalPrincipalPrefactor N a b z) Ψ
        (jacobiLocalCoordinate N z) := by
    funext y; exact jacobiLeftMatchingJump_sub_one N a b Ψ y hzo hξ0
  rw [hEq, jacobiLocalPrincipalPrefactor_eq_fixedConjugator]
  simpa only [F, ite_eq_left hzo] using hKB N hN z hz hξ x hx

/-- Native differentiated form of (109), retaining the complete coefficient
matrix and avoiding divisions by any coefficient entry. -/
theorem iteratedDeriv_jacobiLeftMatchingJump_sub_one {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x))
    (N : ℕ) (b : ℝ) (k : ℕ) {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hξ : jacobiLocalCoordinate N z ∈ rhDomain)
    (hξr : 1/2 < ‖jacobiLocalCoordinate N z‖) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun y => jacobiLeftMatchingJump N a b Ψ y z - 1) x =
      jacobiLocalPrincipalPrefactor N a b z *
        ((jacobiLocalCoordinate N z)⁻¹ • iteratedDeriv k C x +
          iteratedDeriv k (fun y => modelNormalizationRemainder Ψ C y
            (jacobiLocalCoordinate N z)) x) * (jacobiLocalPrincipalPrefactor N a b z)⁻¹ := by
  have hc : ContDiffAt ℝ k C x := (contDiffAt_modelRH_coefficient ha hModel hx).of_le (by simp)
  have hn : ContDiffAt ℝ k (fun y => Ψ y (jacobiLocalCoordinate N z) *
      rhInfinityNormalizer (jacobiLocalCoordinate N z) - 1) x :=
    (contDiffAt_modelRH_normalized_exterior ha hModel hξ hξr hx).of_le (by simp)
  have hr : ContDiffAt ℝ k (fun y => modelNormalizationRemainder Ψ C y
      (jacobiLocalCoordinate N z)) x :=
    (contDiffAt_modelRH_remainder_exterior ha hModel hξ hξr hx).of_le (by simp)
  have hEq : (fun y => jacobiLeftMatchingJump N a b Ψ y z - 1) =
      jacobiLeftMatchingPerturbation (jacobiLocalPrincipalPrefactor N a b z) Ψ
        (jacobiLocalCoordinate N z) := by
    funext y; exact jacobiLeftMatchingJump_sub_one N a b Ψ y hz hξ.1
  rw [hEq, iteratedDeriv_jacobiLeftMatchingPerturbation _ Ψ _ k x hn]
  have hnEq : (fun y => Ψ y (jacobiLocalCoordinate N z) *
      rhInfinityNormalizer (jacobiLocalCoordinate N z) - 1) =
      (fun y => (jacobiLocalCoordinate N z)⁻¹ • C y +
        modelNormalizationRemainder Ψ C y (jacobiLocalCoordinate N z)) := by
    funext y; simp only [modelNormalizationRemainder]; module
  rw [hnEq, iteratedDeriv_fun_add (hc.const_smul _) hr, iteratedDeriv_fun_const_smul hc]

/-- The actual conjugated remainder on the left circle is `O(ρ/N³)`, with
one small-time window for every derivative order and every `b`. -/
theorem jacobiLeftMatchingRemainder_time_jets {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      ∀ r : ℝ, 0 < r → r < η →
        ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ b : ℝ,
          ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ N : ℕ, N₀ ≤ N →
            ∀ z ∈ Metric.sphere (0 : ℂ) r, z ∈ jacobiOuterDomain →
              jacobiLocalCoordinate N z ∈ rhDomain → ∀ x ∈ Ioc (0 : ℝ) ε,
                ‖iteratedDeriv k (jacobiLeftMatchingRemainder
                  (jacobiLocalPrincipalPrefactor N a b z) Ψ C (jacobiLocalCoordinate N z)) x‖ ≤
                  K * rho a k x / (N : ℝ)^3 := by
  classical
  obtain ⟨ε, η, hε, hη, hGeneric⟩ := modelRH_jacobiLeftMatching_remainder_time_jets ha hModel
  refine ⟨ε, min η (1/2), hε, lt_min hη (by norm_num), fun r hr hrη => ?_⟩
  obtain ⟨N₀, hN₀, hNB⟩ := hGeneric r hr (hrη.trans_le (min_le_left _ _))
  refine ⟨N₀, hN₀, fun b => ?_⟩
  obtain ⟨B, hB, hFB⟩ := exists_jacobiLeftFixedConjugator_circle_bound a b hr
    ((hrη.trans_le (min_le_right _ _)).le)
  let F (N : ℕ) (z : ℂ) : RHMatrix :=
    if z ∈ jacobiOuterDomain then jacobiLeftFixedConjugator N a b z else 0
  have hF : ∀ N z, z ∈ Metric.sphere (0 : ℂ) r → ‖F N z‖ * ‖(F N z)⁻¹‖ ≤ B := by
    intro N z hz
    by_cases hzo : z ∈ jacobiOuterDomain
    · simpa only [F, ite_eq_left hzo] using hFB N z hz hzo
    · simp only [F, ite_eq_right hzo, norm_zero, zero_mul]; exact hB.le
  intro k
  obtain ⟨K, hK, hKB⟩ := hNB B hB.le F hF k
  refine ⟨K, hK, fun N hN z hz hzo hξ x hx => ?_⟩
  rw [jacobiLocalPrincipalPrefactor_eq_fixedConjugator]
  simpa only [F, ite_eq_left hzo] using hKB N hN z hz hξ x hx

end PainleveOrthogonalSymplectic
