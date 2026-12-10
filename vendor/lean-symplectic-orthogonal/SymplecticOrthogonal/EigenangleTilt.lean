module

public import SymplecticOrthogonal.EigenangleJacobi
public import SymplecticOrthogonal.JacobiDerivativeProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The finite angular expectation factorization in Proposition 3.1. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The pure characteristic-polynomial power at the Jacobi points. -/
def jacobiCharacteristicPower {N : ℕ} (s : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ i, 4 * x i) ^ s

theorem measurable_jacobiCharacteristicPower (N : ℕ) (s : ℝ) :
    Measurable (@jacobiCharacteristicPower N s) := by
  exact (Finset.measurable_prod _ fun i _ => measurable_const.mul (measurable_pi_apply i)).pow_const s

theorem ae_eigenangleLaw_mem (N : ℕ) (w : ℝ → ℝ) :
    ∀ᵐ θ ∂eigenangleLaw N w, θ ∈ eigenangleChamber N := by
  unfold eigenangleLaw InverseWishart.normalize
  apply Measure.ae_smul_measure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_eigenangleChamber N))

private theorem normalize_cancel_mass {N : ℕ} (μ : Measure (Fin N → ℝ))
    (h : IsProbabilityMeasure (InverseWishart.normalize μ)) :
    μ univ • InverseWishart.normalize μ = μ := by
  have he : (μ univ)⁻¹ * μ univ = 1 := h.measure_univ
  have hz : μ univ ≠ 0 := by
    intro hzero
    simp [hzero] at he
  have ht : μ univ ≠ ∞ := by
    intro htop
    simp [htop] at he
  rw [InverseWishart.normalize, smul_smul, ENNReal.mul_inv_cancel hz ht, one_smul]

/-- Tilting the angular law by a pure characteristic power yields the same
weighted law as tilting each angle separately, with the pure moment as its
total mass. -/
theorem eigenangleLaw_withDensity_characteristicPower (N : ℕ) (s : ℝ) (w : ℝ → ℝ)
    (hw : Measurable w) (hw₀ : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ w θ)
    (ht : IsProbabilityMeasure (eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s * w θ))) :
    let T (θ : Fin N → ℝ) := jacobiCharacteristicPower s (eigenangleCoordinates θ)
    (eigenangleLaw N w).withDensity (fun θ => ENNReal.ofReal (T θ)) =
      (∫⁻ θ, ENNReal.ofReal (T θ) ∂eigenangleLaw N w) •
        eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s * w θ) := by
  let A := (volume : Measure (Fin N → ℝ)).restrict (eigenangleChamber N)
  let T (θ : Fin N → ℝ) := jacobiCharacteristicPower s (eigenangleCoordinates θ)
  let w₁ (θ : ℝ) := (4 * eigenangleToJacobi θ) ^ s * w θ
  let ρ (θ : Fin N → ℝ) := ENNReal.ofReal (realEigenangleDensity N w θ)
  let ρ₁ (θ : Fin N → ℝ) := ENNReal.ofReal (realEigenangleDensity N w₁ θ)
  let μ := A.withDensity ρ
  let μ₁ := A.withDensity ρ₁
  have hT : Measurable T := (measurable_jacobiCharacteristicPower N s).comp (measurable_eigenangleCoordinates N)
  have hr : μ.withDensity (fun θ => ENNReal.ofReal (T θ)) = μ₁ := by
    change (A.withDensity ρ).withDensity (fun θ => ENNReal.ofReal (T θ)) = A.withDensity ρ₁
    rw [← withDensity_mul _ (measurable_realEigenangleDensity N hw).ennreal_ofReal hT.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_eigenangleChamber N)] with θ hθ
    have hx (i : Fin N) : 0 < eigenangleCoordinates θ i := (mapsTo_eigenangleToJacobi (hθ.2 i)).1
    have hD : 0 ≤ realEigenangleDensity N w θ :=
      mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => hw₀ _ (hθ.2 i))
    change ENNReal.ofReal (realEigenangleDensity N w θ) * ENNReal.ofReal (T θ) =
      ENNReal.ofReal (realEigenangleDensity N w₁ θ)
    rw [← ENNReal.ofReal_mul hD]
    congr 1
    unfold realEigenangleDensity T jacobiCharacteristicPower w₁
    rw [← Real.finsetProd_rpow _ _ (fun i _ => by positivity [hx i]), Finset.prod_mul_distrib]
    simp only [eigenangleCoordinates]
    ring
  have hmeas : (eigenangleLaw N w).withDensity (fun θ => ENNReal.ofReal (T θ)) = (μ univ)⁻¹ • μ₁ := by
    change ((μ univ)⁻¹ • μ).withDensity (fun θ => ENNReal.ofReal (T θ)) = _
    rw [withDensity_smul_measure, hr]
  have hmass : (∫⁻ θ, ENNReal.ofReal (T θ) ∂eigenangleLaw N w) = (μ univ)⁻¹ * μ₁ univ := by
    simpa only [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, Measure.smul_apply, smul_eq_mul]
      using congrArg (fun m : Measure (Fin N → ℝ) => m univ) hmeas
  change (eigenangleLaw N w).withDensity (fun θ => ENNReal.ofReal (T θ)) =
    (∫⁻ θ, ENNReal.ofReal (T θ) ∂eigenangleLaw N w) • InverseWishart.normalize μ₁
  rw [hmeas, hmass, ← smul_smul, normalize_cancel_mass μ₁ ht]

private theorem probability_eigenangleLaw_of_map {N : ℕ} {w : ℝ → ℝ} {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b)
    (h : (eigenangleLaw N w).map eigenangleCoordinates = jacobiLaw N a b) :
    IsProbabilityMeasure (eigenangleLaw N w) := by
  have hJ := jacobi_isProbability N a b ha hb
  constructor
  have he := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ) h
  rw [Measure.map_apply (measurable_eigenangleCoordinates N) MeasurableSet.univ, preimage_univ] at he
  exact he.trans hJ.measure_univ

private theorem integral_eigenangle_tilt (N : ℕ) (s a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (w : ℝ → ℝ) (hw : Measurable w) (hw₀ : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ w θ)
    (h : (eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s * w θ)).map
      eigenangleCoordinates = jacobiLaw N a b)
    (f : (Fin N → ℝ) → ℝ) (hf : Measurable f) :
    (∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ) * f (eigenangleCoordinates θ)
      ∂eigenangleLaw N w) =
      (∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ) ∂eigenangleLaw N w) *
        ∫ x, f x ∂jacobiLaw N a b := by
  let T (θ : Fin N → ℝ) := jacobiCharacteristicPower s (eigenangleCoordinates θ)
  let μ := eigenangleLaw N w
  let μ₁ := eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s * w θ)
  have ht : IsProbabilityMeasure μ₁ := probability_eigenangleLaw_of_map ha hb h
  let D (θ : Fin N → ℝ) := ENNReal.ofReal (T θ)
  have hD : Measurable D :=
    ((measurable_jacobiCharacteristicPower N s).comp (measurable_eigenangleCoordinates N)).ennreal_ofReal
  have hT : ∀ᵐ θ ∂μ, (D θ).toReal = T θ := by
    filter_upwards [ae_eigenangleLaw_mem N w] with θ hθ
    have hx (i : Fin N) : 0 < eigenangleCoordinates θ i := (mapsTo_eigenangleToJacobi (hθ.2 i)).1
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => by positivity [hx i]) _)
  have hDtop : ∀ᵐ θ ∂μ, D θ < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hmeasure : μ.withDensity D = (∫⁻ θ, D θ ∂μ) • μ₁ :=
    eigenangleLaw_withDensity_characteristicPower N s w hw hw₀ ht
  have htest (g : (Fin N → ℝ) → ℝ) :
      (∫ θ, T θ * g θ ∂μ) = (∫⁻ θ, D θ ∂μ).toReal * ∫ θ, g θ ∂μ₁ := by
    calc
      _ = ∫ θ, (D θ).toReal • g θ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hT] with θ hθ
        rw [hθ, smul_eq_mul]
      _ = ∫ θ, g θ ∂μ.withDensity D := (integral_withDensity_eq_integral_toReal_smul hD hDtop g).symm
      _ = _ := by rw [hmeasure, integral_smul_measure, smul_eq_mul]
  have hmass : (∫ θ, T θ ∂μ) = (∫⁻ θ, D θ ∂μ).toReal := by
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using htest (fun _ => 1)
  have hmap := integral_map (measurable_eigenangleCoordinates N).aemeasurable (μ := μ₁)
    (f := f) hf.aestronglyMeasurable
  change μ₁.map eigenangleCoordinates = jacobiLaw N a b at h
  rw [h] at hmap
  change (∫ θ, T θ * f (eigenangleCoordinates θ) ∂μ) = (∫ θ, T θ ∂μ) * _
  rw [htest (fun θ => f (eigenangleCoordinates θ)), ← hmap, hmass]

/-- Factoring out the pure symplectic moment leaves the tilted Jacobi
expectation. -/
theorem integral_usp_eigenangle_tilt (N : ℕ) (s : ℝ) (hs : -1 < s + 1 / 2)
    (f : (Fin N → ℝ) → ℝ) (hf : Measurable f) :
    let μ := eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))
    (∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ) * f (eigenangleCoordinates θ) ∂μ) =
      (∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ) ∂μ) *
        ∫ x, f x ∂jacobiLaw N (s + 1 / 2) (1 / 2) :=
  integral_eigenangle_tilt N s _ _ hs (by norm_num) (fun θ => Real.sin θ ^ (2 : ℕ))
    (Real.continuous_sin.measurable.pow_const _) (fun θ _ => sq_nonneg _) (map_usp_eigenangleLaw_eq_jacobiLaw N s) f hf

/-- Factoring out the pure orthogonal moment leaves the tilted Jacobi
expectation. -/
theorem integral_so_eigenangle_tilt (N : ℕ) (s : ℝ) (hs : -1 < s - 1 / 2)
    (f : (Fin N → ℝ) → ℝ) (hf : Measurable f) :
    let μ := eigenangleLaw N (fun _ => 1)
    (∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ) * f (eigenangleCoordinates θ) ∂μ) =
      (∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ) ∂μ) *
        ∫ x, f x ∂jacobiLaw N (s - 1 / 2) (-1 / 2) := by
  refine integral_eigenangle_tilt N s _ _ hs (by norm_num) (fun _ => 1) measurable_const
    (fun _ _ => zero_le_one) ?_ f hf
  simpa only [mul_one] using map_so_eigenangleLaw_eq_jacobiLaw N s

/-- The joint characteristic-polynomial integrand evaluated on eigenangle pairs. -/
def torusAngularJointIntegrand {N m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ) (φ : Fin N → ℝ) : ℝ :=
  Real.rpow ‖∏ j, torusEigenvaluePair (φ j) 0‖ h₀ *
    ∏ k, Real.rpow ‖iteratedDeriv (k.val + 1) (fun θ => ∏ j, torusEigenvaluePair (φ j) θ) 0‖ (h k)

/-- The Jacobi derivative expectation after taking out the pure moment. -/
def jacobiAngularDerivativeMoment {N m : ℕ} (h : Fin m → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∏ k, Real.rpow (jacobiAngularProductAmplitude (List.ofFn x) (k.val + 1)) (h k)

theorem measurable_jacobiAngularProductAmplitude (N k : ℕ) :
    Measurable (fun x : Fin N → ℝ => jacobiAngularProductAmplitude (List.ofFn x) k) := by
  induction N generalizing k with
  | zero =>
      simp only [List.ofFn_zero, jacobiAngularProductAmplitude]
      exact measurable_const
  | succ N ih =>
      simp only [List.ofFn_succ, jacobiAngularProductAmplitude]
      refine Finset.measurable_sum _ fun j _ => ?_
      have hpair : Measurable (jacobiPairDerivativeAmplitude j) := by
        unfold jacobiPairDerivativeAmplitude
        split_ifs
        · exact measurable_const
        · fun_prop
      have hx : Measurable (fun x : Fin (N + 1) → ℝ => x 0) := measurable_pi_apply 0
      have htail : Measurable (fun x : Fin (N + 1) → ℝ => x ∘ Fin.succ) :=
        Measurable.of_eval fun i => measurable_pi_apply i.succ
      exact (measurable_const.mul (hpair.comp hx)).mul ((ih (k - j)).comp htail)

theorem measurable_jacobiAngularDerivativeMoment {N m : ℕ} (h : Fin m → ℝ) :
    Measurable (@jacobiAngularDerivativeMoment N m h) :=
  Finset.measurable_prod _ fun k _ => (measurable_jacobiAngularProductAmplitude N _).pow_const (h k)

theorem torusAngularJointIntegrand_eq_jacobi {N m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ)
    {φ : Fin N → ℝ} (hφ : φ ∈ eigenangleChamber N) :
    torusAngularJointIntegrand h₀ h φ =
      jacobiCharacteristicPower (h₀ + ∑ k, h k) (eigenangleCoordinates φ) *
        jacobiAngularDerivativeMoment h (eigenangleCoordinates φ) := by
  let x := eigenangleCoordinates φ
  let A (θ : ℝ) := ∏ j, torusEigenvaluePair (φ j) θ
  let q := ‖A 0‖
  have hx (j : Fin N) : 0 < x j := (mapsTo_eigenangleToJacobi (hφ.2 j)).1
  have hprod : A 0 = ∏ j, (4 * (x j : ℂ)) :=
    Finset.prod_congr rfl fun j _ => torusEigenvaluePair_zero (φ j) (hx j).ne' rfl
  have hq : q = ∏ j, 4 * x j := by
    change ‖A 0‖ = _
    rw [hprod, norm_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hx j)]
    norm_num
  have hq₀ : 0 < q := by
    rw [hq]
    exact Finset.prod_pos fun j _ => mul_pos (by norm_num) (hx j)
  have hxs (y : ℝ) (hy : y ∈ List.ofFn x) : 0 < y := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact hx j
  have hder (k : Fin m) : ‖iteratedDeriv (k.val + 1) A 0‖ =
      q * jacobiAngularProductAmplitude (List.ofFn x) (k.val + 1) := by
    rw [mul_comm]
    apply (div_eq_iff hq₀.ne').mp
    exact norm_iteratedDeriv_torusEigenvaluePair_product_ratio φ x hx (fun _ => rfl) _
  have hmoment : (∏ k, ‖iteratedDeriv (k.val + 1) A 0‖ ^ h k) =
      (∏ k, q ^ h k) * jacobiAngularDerivativeMoment h x := by
    unfold jacobiAngularDerivativeMoment
    change (∏ k, ‖iteratedDeriv (k.val + 1) A 0‖ ^ h k) =
      (∏ k, q ^ h k) * ∏ k, jacobiAngularProductAmplitude (List.ofFn x) (k.val + 1) ^ h k
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [hder, Real.mul_rpow hq₀.le (jacobiAngularProductAmplitude_nonneg hxs _)]
  change q ^ h₀ * (∏ k, ‖iteratedDeriv (k.val + 1) A 0‖ ^ h k) =
    jacobiCharacteristicPower (h₀ + ∑ k, h k) x * jacobiAngularDerivativeMoment h x
  unfold jacobiCharacteristicPower
  rw [hmoment, ← Real.rpow_sum_of_pos hq₀, ← hq, Real.rpow_add hq₀]
  ring

/-- The symplectic torus version of the finite joint-moment formula. -/
theorem integral_usp_torusAngularJointIntegrand {N m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ)
    (hs : -1 < h₀ + (∑ k, h k) + 1 / 2) :
    let s := h₀ + ∑ k, h k
    let μ := eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))
    (∫ φ, torusAngularJointIntegrand h₀ h φ ∂μ) =
      (∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ) ∂μ) *
        ∫ x, jacobiAngularDerivativeMoment h x ∂jacobiLaw N (s + 1 / 2) (1 / 2) := by
  dsimp only
  refine Eq.trans (integral_congr_ae ?_) (integral_usp_eigenangle_tilt N _ hs _
    (measurable_jacobiAngularDerivativeMoment h))
  filter_upwards [ae_eigenangleLaw_mem N (fun θ => Real.sin θ ^ (2 : ℕ))] with φ hφ
  exact torusAngularJointIntegrand_eq_jacobi h₀ h hφ

/-- The even orthogonal torus version of the finite joint-moment formula. -/
theorem integral_so_torusAngularJointIntegrand {N m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ)
    (hs : -1 < h₀ + (∑ k, h k) - 1 / 2) :
    let s := h₀ + ∑ k, h k
    let μ := eigenangleLaw N (fun _ => 1)
    (∫ φ, torusAngularJointIntegrand h₀ h φ ∂μ) =
      (∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ) ∂μ) *
        ∫ x, jacobiAngularDerivativeMoment h x ∂jacobiLaw N (s - 1 / 2) (-1 / 2) := by
  dsimp only
  refine Eq.trans (integral_congr_ae ?_) (integral_so_eigenangle_tilt N _ hs _
    (measurable_jacobiAngularDerivativeMoment h))
  filter_upwards [ae_eigenangleLaw_mem N (fun _ => 1)] with φ hφ
  exact torusAngularJointIntegrand_eq_jacobi h₀ h hφ

end SymplecticOrthogonal
