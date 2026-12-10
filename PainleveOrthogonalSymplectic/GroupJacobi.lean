import PainleveOrthogonalSymplectic.Statements
import SymplecticOrthogonal.HaarUSpPortfolio
import SymplecticOrthogonal.HaarSOPortfolio
import SymplecticOrthogonal.JacobiPureMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reduction of the complex characteristic-polynomial moments to the
Jacobi inverse sum in Lemma 1.6. -/

open MeasureTheory Polynomial Set SymplecticOrthogonal
open scoped BigOperators Classical ENNReal

namespace PainleveOrthogonalSymplectic

noncomputable section

private def angularNorms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ × ℝ :=
  (‖angularCharacteristic A 0‖, ‖iteratedDeriv 2 (angularCharacteristic A) 0‖)

private def coefficientAngularNorms {d : ℕ} (c : Fin (d + 1) → ℝ) : ℝ × ℝ :=
  (‖∑ j, (c j : ℂ)‖, ‖∑ j, (c j : ℂ) * (-(j.val : ℂ) * Complex.I) ^ 2‖)

private theorem continuous_coefficientAngularNorms (d : ℕ) :
    Continuous (@coefficientAngularNorms d) := by
  unfold coefficientAngularNorms
  fun_prop

private theorem angularNorms_eq_coefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (d : ℕ) (hd : Fintype.card ι ≤ d)
    (hA : ∀ j, ((A.charpolyRev.coeff j).re : ℂ) = A.charpolyRev.coeff j) :
    angularNorms A = coefficientAngularNorms (matrixRealCoefficients d A) := by
  let c := matrixRealCoefficients d A
  have hdeg : A.charpolyRev.natDegree < d + 1 := by
    rw [← Matrix.reverse_charpoly]
    exact Nat.lt_succ_of_le (A.charpoly.reverse_natDegree_le.trans (by simpa using hd))
  have he : angularCharacteristic A =
      fun θ => ∑ j : Fin (d + 1), (c j : ℂ) * jacobiLinearPhase (-(j.val : ℂ) * Complex.I) θ := by
    funext θ
    unfold angularCharacteristic
    rw [← eval_charpolyRev_eq_det, Polynomial.eval_eq_sum_range' hdeg,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (c j : ℂ) = A.charpolyRev.coeff j from hA j]
    rw [← Complex.exp_nat_mul, jacobiLinearPhase]
    ring_nf
  have hdiff (j : Fin (d + 1)) : ContDiffAt ℝ 2
      (fun θ => (c j : ℂ) * jacobiLinearPhase (-(j.val : ℂ) * Complex.I) θ) 0 :=
    contDiffAt_const.mul (contDiff_jacobiLinearPhase _ _).contDiffAt
  unfold angularNorms coefficientAngularNorms
  rw [he, iteratedDeriv_fun_sum fun j _ => hdiff j]
  congr 1
  · simp [jacobiLinearPhase, c]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_const_mul _ (contDiff_jacobiLinearPhase _ _).contDiffAt,
      iteratedDeriv_jacobiLinearPhase]
    simp [jacobiLinearPhase, c]

private theorem transfer_angular_test {G E ι : Type*} [MeasurableSpace G] [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (μ : Measure G) (w : ℝ → ℝ) (M : G → Matrix ι ι ℂ) (hM : Measurable M)
    (hd : Fintype.card ι ≤ 2 * N)
    (hreal : ∀ A j, (((M A).charpolyRev.coeff j).re : ℂ) = (M A).charpolyRev.coeff j)
    (hlaw : μ.map (matrixRealCoefficients (2 * N) ∘ M) =
      (eigenangleLaw N w).map (matrixRealCoefficients (2 * N) ∘ @diagonalEigenangleMatrix N))
    (g : ℝ × ℝ → E) (hg : Measurable g) :
    (Integrable (fun A => g (angularNorms (M A))) μ ↔
      Integrable (fun θ => g (angularNorms (diagonalEigenangleMatrix θ))) (eigenangleLaw N w)) ∧
    (∫ A, g (angularNorms (M A)) ∂μ) =
      ∫ θ, g (angularNorms (diagonalEigenangleMatrix θ)) ∂eigenangleLaw N w := by
  let f := matrixRealCoefficients (2 * N) ∘ M
  let q := matrixRealCoefficients (2 * N) ∘ @diagonalEigenangleMatrix N
  let F := g ∘ @coefficientAngularNorms (2 * N)
  have hf : Measurable f := (continuous_matrixRealCoefficients _).measurable.comp hM
  have hq : Measurable q :=
    (continuous_matrixRealCoefficients _).measurable.comp (continuous_diagonalEigenangleMatrix _).measurable
  have hF : Measurable F := hg.comp (continuous_coefficientAngularNorms _).measurable
  have htor (θ : Fin N → ℝ) :
      angularNorms (diagonalEigenangleMatrix θ) = coefficientAngularNorms (q θ) :=
    angularNorms_eq_coefficients _ _ (card_spIndex N).le (torus_charpolyRev_coeff_real θ)
  simp_rw [fun A => angularNorms_eq_coefficients (M A) (2 * N) hd (hreal A), htor]
  change (Integrable (F ∘ f) μ ↔ Integrable (F ∘ q) (eigenangleLaw N w)) ∧
    (∫ A, F (f A) ∂μ) = ∫ θ, F (q θ) ∂eigenangleLaw N w
  change μ.map f = (eigenangleLaw N w).map q at hlaw
  constructor
  · rw [← integrable_map_measure hF.aestronglyMeasurable hf.aemeasurable,
      ← integrable_map_measure hF.aestronglyMeasurable hq.aemeasurable, hlaw]
  · rw [← integral_map hf.aemeasurable hF.aestronglyMeasurable,
      ← integral_map hq.aemeasurable hF.aestronglyMeasurable, hlaw]

private theorem jacobiAngularProductAmplitude_two (xs : List ℝ) :
    jacobiAngularProductAmplitude xs 2 = (xs.length : ℝ) ^ 2 + (xs.map Inv.inv).sum / 2 := by
  induction xs with
  | nil => norm_num [jacobiAngularProductAmplitude]
  | cons x xs ih =>
    rw [jacobiAngularProductAmplitude]
    norm_num [Finset.sum_range_succ, jacobiPairDerivativeAmplitude, ih,
      div_eq_mul_inv, mul_inv_rev]
    ring

private theorem jacobiStatistic_eq_amplitude {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    jacobiAngularProductAmplitude (List.ofFn x) 2 = (N : ℝ) ^ 2 * jacobiStatistic x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [jacobiAngularProductAmplitude_two, List.length_ofFn, List.map_ofFn, List.sum_ofFn,
    jacobiStatistic, jacobiInverseSum, scaledJacobiPowerSum_eq]
  simp only [finitePowerSum, pow_one, Nat.mul_one, Function.comp_apply]
  field_simp

private theorem eigenangle_angularNorms {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ)
    (hθ : θ ∈ eigenangleChamber N) :
    let x := eigenangleCoordinates θ
    let q := ∏ j, 4 * x j
    0 < q ∧ 0 < jacobiStatistic x ∧
    angularNorms (diagonalEigenangleMatrix θ) = (q, q * ((N : ℝ) ^ 2 * jacobiStatistic x)) := by
  let x := eigenangleCoordinates θ
  let q := ∏ j, 4 * x j
  have hx (j : Fin N) : 0 < x j := (mapsTo_eigenangleToJacobi (hθ.2 j)).1
  have hq : 0 < q := Finset.prod_pos fun j _ => mul_pos (by norm_num) (hx j)
  have hstat : 0 < jacobiStatistic x := by
    have hsum := nonneg_finitePowerSum 1 x (fun j => (hx j).le)
    unfold jacobiStatistic jacobiInverseSum
    rw [scaledJacobiPowerSum_eq]
    positivity
  have hf : (∏ j, torusEigenvaluePair (θ j) 0) = (q : ℂ) := by
    dsimp [q]
    push_cast
    exact Finset.prod_congr rfl fun j _ => torusEigenvaluePair_zero (θ j) (hx j).ne' rfl
  have hb : ‖∏ j, torusEigenvaluePair (θ j) 0‖ = q := by
    rw [hf, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hd := norm_iteratedDeriv_torusEigenvaluePair_product_ratio θ x hx (fun _ => rfl) 2
  rw [hb, jacobiStatistic_eq_amplitude hN] at hd
  refine ⟨hq, hstat, ?_⟩
  unfold angularNorms
  rw [show angularCharacteristic (diagonalEigenangleMatrix θ) =
    (fun t => ∏ j, torusEigenvaluePair (θ j) t) from
      funext (angularCharacteristic_diagonalEigenangleMatrix θ), hb]
  exact congrArg (fun v => (q, v)) (((div_eq_iff hq.ne').mp hd).trans (mul_comm _ _))

private theorem positiveCpow_mul' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : ℂ) :
    positiveCpow (x * y) h = positiveCpow x h * positiveCpow y h := by
  simp only [positiveCpow, ite_eq_left hx, ite_eq_left hy, ite_eq_left (mul_pos hx hy), Real.log_mul hx.ne' hy.ne',
    Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem positiveCpow_add' {x : ℝ} (hx : 0 < x) (z w : ℂ) :
    positiveCpow x (z + w) = positiveCpow x z * positiveCpow x w := by
  simp only [positiveCpow, ite_eq_left hx, mul_add, Complex.exp_add]

private theorem positiveCpow_rpow' {x : ℝ} (hx : 0 < x) (s : ℝ) :
    positiveCpow x (s : ℂ) = (x ^ s : ℝ) := by
  rw [positiveCpow, ite_eq_left hx, Real.rpow_def_of_pos hx, Complex.ofReal_exp, Complex.ofReal_mul]

private theorem positiveCpow_sq' {x : ℝ} (hx : 0 < x) (h : ℂ) :
    positiveCpow (x ^ 2) h = positiveCpow x (2 * h) := by
  simp only [positiveCpow, ite_eq_left hx, ite_eq_left (pow_pos hx _), Real.log_pow, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, mul_left_comm, mul_assoc]

private theorem measurable_jacobiStatistic (N : ℕ) : Measurable (@jacobiStatistic N) := by
  change Measurable (fun x : Fin N → ℝ => 1 + scaledJacobiPowerSum 1 x / 2)
  simp only [scaledJacobiPowerSum_eq]
  exact measurable_const.add (((measurable_finitePowerSum N 1).div_const _).div_const 2)

private theorem eigenangle_pure_integrand {N : ℕ} (hN : 0 < N) (s : ℝ) (w : ℝ → ℝ) :
    (fun θ : Fin N → ℝ => ‖angularCharacteristic (diagonalEigenangleMatrix θ) 0‖ ^ s)
      =ᵐ[eigenangleLaw N w]
      fun θ => jacobiCharacteristicPower s (eigenangleCoordinates θ) := by
  filter_upwards [ae_eigenangleLaw_mem N w] with θ hθ
  obtain ⟨_, _, hnorm⟩ := eigenangle_angularNorms hN θ hθ
  change (angularNorms (diagonalEigenangleMatrix θ)).1 ^ s = _
  rw [hnorm]
  rfl

private theorem eigenangle_joint_integrand {N : ℕ} (hN : 0 < N) (s : ℝ) (h : ℂ) (w : ℝ → ℝ) :
    (fun θ => angularMomentIntegrand (diagonalEigenangleMatrix θ) s h)
      =ᵐ[eigenangleLaw N w] fun θ => (jacobiCharacteristicPower s (eigenangleCoordinates θ) : ℂ) *
        (positiveCpow N (2 * h) * positiveCpow (jacobiStatistic (eigenangleCoordinates θ)) h) := by
  filter_upwards [ae_eigenangleLaw_mem N w] with θ hθ
  let x := eigenangleCoordinates θ
  let q := ∏ j, 4 * x j
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hq, hstat, hnorm⟩ := eigenangle_angularNorms hN θ hθ
  change positiveCpow (angularNorms (diagonalEigenangleMatrix θ)).1 ((s : ℂ) - h) *
     positiveCpow (angularNorms (diagonalEigenangleMatrix θ)).2 h =
       (q ^ s : ℝ) * (positiveCpow N (2 * h) * positiveCpow (jacobiStatistic x) h)
  rw [hnorm]
  change positiveCpow q ((s : ℂ) - h) * positiveCpow (q * ((N : ℝ) ^ 2 * jacobiStatistic x)) h = _
  rw [positiveCpow_mul' hq (mul_pos (pow_pos hNr _) hstat),
    positiveCpow_mul' (pow_pos hNr _) hstat, positiveCpow_sq' hNr, ← mul_assoc,
    ← positiveCpow_add' hq, sub_add_cancel, positiveCpow_rpow' hq]

private theorem weighted_eigenangle_integral {N : ℕ} (s a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (w : ℝ → ℝ) (hw : Measurable w) (hw₀ : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ w θ)
    (hmap : (eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s * w θ)).map
      eigenangleCoordinates = jacobiLaw N a b)
    (hT : Integrable (fun θ => jacobiCharacteristicPower s (eigenangleCoordinates θ))
      (eigenangleLaw N w))
    (f : (Fin N → ℝ) → ℂ) (hf : Measurable f) (hfin : Integrable f (jacobiLaw N a b)) :
    let T (θ : Fin N → ℝ) := jacobiCharacteristicPower s (eigenangleCoordinates θ)
    let μ := eigenangleLaw N w
    Integrable (fun θ => (T θ : ℂ) * f (eigenangleCoordinates θ)) μ ∧
    (∫ θ, (T θ : ℂ) * f (eigenangleCoordinates θ) ∂μ) =
      ((∫ θ, T θ ∂μ : ℝ) : ℂ) * ∫ x, f x ∂jacobiLaw N a b := by
  let μ := eigenangleLaw N w
  let ν := eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s * w θ)
  let T (θ : Fin N → ℝ) := jacobiCharacteristicPower s (eigenangleCoordinates θ)
  let D (θ : Fin N → ℝ) := ENNReal.ofReal (T θ)
  let t := ∫ θ, T θ ∂μ
  let g : (Fin N → ℝ) → ℂ := f ∘ eigenangleCoordinates
  let x : (Fin N → ℝ) → Fin N → ℝ := eigenangleCoordinates
  have hx : Measurable x := measurable_eigenangleCoordinates N
  change ν.map x = jacobiLaw N a b at hmap
  have hP : IsProbabilityMeasure (ν.map x) := hmap ▸ jacobi_isProbability N a b ha hb
  have hPν := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mp hP
  have hD : Measurable D :=
    ((measurable_jacobiCharacteristicPower N s).comp hx).ennreal_ofReal
  have hDtop : ∀ᵐ θ ∂μ, D θ < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hT₀ : 0 ≤ᵐ[μ] T := by
    filter_upwards [ae_eigenangleLaw_mem N w] with θ hθ
    have hpos (j : Fin N) : 0 < x θ j := (mapsTo_eigenangleToJacobi (hθ.2 j)).1
    exact Real.rpow_nonneg (Finset.prod_nonneg fun j _ => by positivity [hpos j]) _
  have hMass : ENNReal.ofReal t = ∫⁻ θ, D θ ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (show Integrable T μ from hT) hT₀
  have hmeas : μ.withDensity D = ENNReal.ofReal t • ν := by
    rw [hMass]
    exact eigenangleLaw_withDensity_characteristicPower N s w hw hw₀ hPν
  have hInt : Integrable g ν :=
    Integrable.comp_measurable (by rwa [hmap]) hx
  have hWD : Integrable g (μ.withDensity D) :=
    hmeas ▸ hInt.smul_measure ENNReal.ofReal_ne_top
  have hae : (fun θ => (D θ).toReal • g θ) =ᵐ[μ] fun θ => (T θ : ℂ) * g θ := by
    filter_upwards [hT₀] with θ hθ
    rw [show (D θ).toReal = T θ from ENNReal.toReal_ofReal hθ, Complex.real_smul]
  refine ⟨((integrable_withDensity_iff_integrable_smul' hD hDtop).mp hWD).congr hae, ?_⟩
  calc
    _ = ∫ θ, (D θ).toReal • g θ ∂μ := (integral_congr_ae hae).symm
    _ = ∫ θ, g θ ∂μ.withDensity D :=
      (integral_withDensity_eq_integral_toReal_smul hD hDtop g).symm
    _ = (t : ℂ) * ∫ θ, g θ ∂ν := by
      rw [hmeas, integral_smul_measure, ENNReal.toReal_ofReal (integral_nonneg_of_ae hT₀),
        Complex.real_smul]
    _ = _ := by
      change (t : ℂ) * (∫ θ, f (x θ) ∂ν) = (t : ℂ) * ∫ u, f u ∂jacobiLaw N a b
      rw [← integral_map hx.aemeasurable hf.aestronglyMeasurable, hmap]

private theorem haar_jacobi_joint_moment {G ι : Type*} [MeasurableSpace G] [Fintype ι]
    [DecidableEq ι] {N : ℕ} (hN : 0 < N) (μ : Measure G)
    (M : G → Matrix ι ι ℂ) (hM : Measurable M)
    (hd : Fintype.card ι ≤ 2 * N)
    (hreal : ∀ A j, (((M A).charpolyRev.coeff j).re : ℂ) = (M A).charpolyRev.coeff j)
    (s a b : ℝ) (h : ℂ) (ha : -1 < a) (hb : -1 < b) (hh : h.re < a + 1)
    (w : ℝ → ℝ) (hw : Measurable w) (hw₀ : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ w θ)
    (hlaw : μ.map (matrixRealCoefficients (2 * N) ∘ M) =
      (eigenangleLaw N w).map (matrixRealCoefficients (2 * N) ∘ @diagonalEigenangleMatrix N))
    (hmap : (eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s * w θ)).map
      eigenangleCoordinates = jacobiLaw N a b)
    (hpos : 0 < ∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ) ∂eigenangleLaw N w) :
    Integrable (fun A => angularMomentIntegrand (M A) s h) μ ∧
    Integrable (fun A => ‖angularCharacteristic (M A) 0‖ ^ s) μ ∧
    Integrable (fun x => positiveCpow (jacobiStatistic x) h) (jacobiLaw N a b) ∧
    (∫ A, angularMomentIntegrand (M A) s h ∂μ) =
      ((∫ A, ‖angularCharacteristic (M A) 0‖ ^ s ∂μ : ℝ) : ℂ) *
        positiveCpow N (2 * h) * jacobiMoment N a b h := by
  let g : ℝ × ℝ → ℂ := fun p => positiveCpow p.1 ((s : ℂ) - h) * positiveCpow p.2 h
  let f : (Fin N → ℝ) → ℂ := fun x => positiveCpow (jacobiStatistic x) h
  let C := positiveCpow N (2 * h)
  have hgt : Measurable g := ((measurable_positiveCpow _).comp measurable_fst).mul
    ((measurable_positiveCpow _).comp measurable_snd)
  have hPureTransfer := transfer_angular_test μ w M hM hd hreal hlaw
    (fun p : ℝ × ℝ => p.1 ^ s)
      ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).pow_const s)
  have hJointTransfer := transfer_angular_test μ w M hM hd hreal hlaw g hgt
  have hPureEq := eigenangle_pure_integrand hN s w
  have hJointEq := eigenangle_joint_integrand hN s h w
  have hPureIntegral : (∫ A, ‖angularCharacteristic (M A) 0‖ ^ s ∂μ) =
      ∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ) ∂eigenangleLaw N w :=
    hPureTransfer.2.trans (integral_congr_ae hPureEq)
  have hT : Integrable (fun θ => jacobiCharacteristicPower s (eigenangleCoordinates θ))
      (eigenangleLaw N w) := by
    by_contra hi
    rw [integral_undef hi] at hpos
    exact (lt_irrefl _ hpos)
  have hf : Measurable f := (measurable_positiveCpow _).comp (measurable_jacobiStatistic N)
  have hF := integrable_jacobiStatistic_cpow N ha hb hh
  have hTilt := weighted_eigenangle_integral s a b ha hb w hw hw₀ hmap hT
    (fun x => C * f x) (hf.const_mul _) (hF.const_mul _)
  refine ⟨hJointTransfer.1.mpr (hTilt.1.congr hJointEq.symm),
    hPureTransfer.1.mpr (hT.congr hPureEq.symm), hF, ?_⟩
  calc
    _ = ∫ θ, angularMomentIntegrand (diagonalEigenangleMatrix θ) s h ∂eigenangleLaw N w :=
      hJointTransfer.2
    _ = ∫ θ, (jacobiCharacteristicPower s (eigenangleCoordinates θ) : ℂ) *
          (C * f (eigenangleCoordinates θ)) ∂eigenangleLaw N w := integral_congr_ae hJointEq
    _ = ((∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ) ∂eigenangleLaw N w : ℝ) : ℂ) *
          ∫ x, C * f x ∂jacobiLaw N a b := hTilt.2
    _ = _ := by
      rw [← hPureIntegral, integral_const_mul, mul_assoc]
      rfl

/-- Lemma 1.6 for the probability Haar law on the compact symplectic group. -/
theorem usp_lemma1_6 : USpLemma1_6 := by
  intro N s h hN hs hh
  have ha : -1 < s + 1 / 2 := by linarith
  have hmap := map_usp_eigenangleLaw_eq_jacobiLaw N s
  have hpos : 0 < ∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ)
      ∂eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ)) := by
    rw [integral_usp_torusCharacteristicPower_eq_normalization N s ha]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (jacobiNormalization_pos N ha (by norm_num)))
      (jacobiNormalization_pos N (by norm_num) (by norm_num))
  exact haar_jacobi_joint_moment hN (spHaar N) spMatrix (continuous_spMatrix N).measurable
    (card_spIndex N).le spMatrix_charpolyRev_coeff_real s (s + 1 / 2) (1 / 2) h ha (by norm_num)
    (by linarith) (fun θ => Real.sin θ ^ (2 : ℕ)) (Real.continuous_sin.measurable.pow_const _)
    (fun θ _ => sq_nonneg _) (uspCharacteristicCoefficients_map_eq_torus usp_characteristicProductTests N)
    hmap hpos

/-- Lemma 1.6 for the probability Haar law on the even special orthogonal group. -/
theorem so_lemma1_6 : SOLemma1_6 := by
  intro N s h hN hs hh
  have ha : -1 < s - 1 / 2 := by linarith
  have hmap : (eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s * 1)).map
      eigenangleCoordinates = jacobiLaw N (s - 1 / 2) (-1 / 2) := by
    simpa only [mul_one] using map_so_eigenangleLaw_eq_jacobiLaw N s
  have hpos : 0 < ∫ θ, jacobiCharacteristicPower s (eigenangleCoordinates θ)
      ∂eigenangleLaw N (fun _ => 1) := by
    rw [integral_so_torusCharacteristicPower_eq_normalization N s ha]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (jacobiNormalization_pos N ha (by norm_num)))
      (jacobiNormalization_pos N (by norm_num) (by norm_num))
  exact haar_jacobi_joint_moment hN (soHaar N) soComplexMatrix (continuous_soComplexMatrix N).measurable
    (card_soIndex N).le soMatrix_charpolyRev_coeff_real s (s - 1 / 2) (-1 / 2) h ha (by norm_num)
    (by linarith) (fun _ => 1) measurable_const (fun _ _ => zero_le_one)
    (soCharacteristicCoefficients_map_eq_torus so_characteristicProductTests N)
    hmap hpos


/-- The normalized Haar pure moment as a ratio of ordered Jacobi normalizers. -/
theorem uspPureMoment_eq_jacobiNormalization {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : -(3 / 2 : ℝ) < s) :
    uspPureMoment N s =
      (4 : ℝ) ^ ((N : ℝ) * s) *
        jacobiNormalization N (s + 1 / 2) (1 / 2) / jacobiNormalization N (1 / 2) (1 / 2) := by
  let w : ℝ → ℝ := fun θ => Real.sin θ ^ (2 : ℕ)
  have hTransport := transfer_angular_test (spHaar N) w spMatrix (continuous_spMatrix N).measurable
    (card_spIndex N).le spMatrix_charpolyRev_coeff_real
    (uspCharacteristicCoefficients_map_eq_torus usp_characteristicProductTests N)
    (fun p : ℝ × ℝ => p.1 ^ s)
    ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).pow_const s)
  exact hTransport.2.trans ((integral_congr_ae (eigenangle_pure_integrand hN s w)).trans
    (integral_usp_torusCharacteristicPower_eq_normalization N s (by linarith)))

/-- The normalized even-orthogonal Haar pure moment as a ratio of ordered Jacobi normalizers. -/
theorem soPureMoment_eq_jacobiNormalization {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) :
    soPureMoment N s =
      (4 : ℝ) ^ ((N : ℝ) * s) *
        jacobiNormalization N (s - 1 / 2) (-1 / 2) / jacobiNormalization N (-1 / 2) (-1 / 2) := by
  let w : ℝ → ℝ := fun _ => 1
  have hTransport := transfer_angular_test (soHaar N) w soComplexMatrix
    (continuous_soComplexMatrix N).measurable (card_soIndex N).le soMatrix_charpolyRev_coeff_real
    (soCharacteristicCoefficients_map_eq_torus so_characteristicProductTests N)
    (fun p : ℝ × ℝ => p.1 ^ s)
    ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).pow_const s)
  exact hTransport.2.trans ((integral_congr_ae (eigenangle_pure_integrand hN s w)).trans
    (integral_so_torusCharacteristicPower_eq_normalization N s (by linarith)))

end

end PainleveOrthogonalSymplectic
