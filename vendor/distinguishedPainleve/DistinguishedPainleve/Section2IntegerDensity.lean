import DistinguishedPainleve.Section2Cauchy
import DistinguishedPainleve.WinnEntry
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The determinant expansion, growth estimate, and Fourier density in
equations (63)–(66) of arXiv:2009.04760v3. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators ComplexConjugate FourierTransform Topology

namespace DistinguishedPainleve

noncomputable section

private def totalDegree {s : ℕ} (κ : Fin s → ℕ) : ℕ := ∑ i, κ i

private def densityCompositions (s k : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset (fun _ : Fin s => Finset.range (k + 1))).filter (fun κ => totalDegree κ = k)

private theorem mem_densityCompositions {s k : ℕ} {κ : Fin s → ℕ} :
    κ ∈ densityCompositions s k ↔ totalDegree κ = k := by
  rw [densityCompositions, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h => ⟨fun i => Finset.mem_range.mpr ?_, h⟩⟩
  have hi := Finset.single_le_sum (f := κ) (fun j _ => Nat.zero_le (κ j)) (Finset.mem_univ i)
  exact lt_of_le_of_lt (h ▸ hi) (Nat.lt_succ_self _)

private theorem densityCompositions_eq_piAntidiag (s k : ℕ) :
    densityCompositions s k = Finset.piAntidiag (Finset.univ : Finset (Fin s)) k := by
  ext κ
  simp [mem_densityCompositions, totalDegree]

private def factorialWeight {s : ℕ} (κ : Fin s → ℕ) : ℝ :=
  ∏ i, ((κ i).factorial : ℝ)⁻¹

private def factorialMatrix {s : ℕ} (κ : Fin s → ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of (fun i j => ((κ i + i.val + j.val + 1).factorial : ℝ)⁻¹)

private def determinantWeight {s : ℕ} (κ : Fin s → ℕ) : ℝ :=
  (factorialMatrix κ).det * factorialWeight κ

private theorem densityCoefficient_eq_ofReal (s k : ℕ) :
    densityCoefficient s k =
      ((∑ κ ∈ densityCompositions s k, determinantWeight κ : ℝ) : ℂ) := by
  unfold densityCoefficient
  push_cast
  apply Finset.sum_congr rfl
  intro κ _
  unfold determinantWeight factorialWeight
  push_cast
  rw [← Complex.ofRealHom_eq_coe, Complex.ofRealHom.map_det]
  congr 1
  congr 1
  ext i j
  simp [factorialMatrix]

private theorem abs_det_factorialMatrix_le {s : ℕ} (κ : Fin s → ℕ) :
    |(factorialMatrix κ).det| ≤ (s.factorial : ℝ) * factorialWeight κ := by
  rw [← (Matrix.det_transpose (factorialMatrix κ)), Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), factorialWeight κ := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
        rw [← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one], one_mul]
      rw [Finset.abs_prod]
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      simp only [factorialMatrix, Matrix.transpose_apply, Matrix.of_apply]
      rw [abs_of_nonneg (by positivity)]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast (Nat.factorial_le (by omega :
        κ i ≤ κ i + i.val + (σ i).val + 1))
    _ = _ := by simp [Fintype.card_perm]

private theorem factorialWeight_nonneg {s : ℕ} (κ : Fin s → ℕ) :
    0 ≤ factorialWeight κ := by
  exact Finset.prod_nonneg (fun _ _ => by positivity)

private theorem abs_determinantWeight_le {s : ℕ} (κ : Fin s → ℕ) :
    |determinantWeight κ| ≤ ((s.factorial : ℝ) * factorialWeight κ) * factorialWeight κ := by
  rw [determinantWeight, abs_mul, abs_of_nonneg (factorialWeight_nonneg κ)]
  exact mul_le_mul_of_nonneg_right (abs_det_factorialMatrix_le κ) (factorialWeight_nonneg κ)

private theorem scalar_factorialWeight_mul_pow {s k : ℕ} {κ : Fin s → ℕ}
    (hκ : κ ∈ densityCompositions s k) {q : ℝ} (hq : 0 ≤ q) :
    factorialWeight κ * q ^ k ≤ (Real.exp q) ^ s := by
  have hk := mem_densityCompositions.mp hκ
  rw [← hk, totalDegree, ← Finset.prod_pow_eq_pow_sum]
  unfold factorialWeight
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _i : Fin s, Real.exp q := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      rw [mul_comm, ← div_eq_mul_inv]
      exact Real.pow_div_factorial_le_exp q hq _
    _ = _ := by simp

private theorem factorialWeight_mul_factorial_sum (s k : ℕ) :
    (∑ κ ∈ densityCompositions s k, factorialWeight κ) * (k.factorial : ℝ) = (s : ℝ) ^ k := by
  rw [Finset.sum_mul]
  have hm := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℝ)) k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_pow, Finset.prod_const_one] at hm
  rw [densityCompositions_eq_piAntidiag, hm]
  apply Finset.sum_congr rfl
  intro κ hκ
  have hk := (Finset.mem_piAntidiag.mp hκ).1
  have hnat := Nat.multinomial_spec (Finset.univ : Finset (Fin s)) κ
  rw [hk] at hnat
  have hreal : (∏ i, ((κ i).factorial : ℝ)) *
      (Nat.multinomial Finset.univ κ : ℝ) = (k.factorial : ℝ) := by exact_mod_cast hnat
  rw [← hreal, factorialWeight, Finset.prod_inv_distrib, ← mul_assoc,
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)), one_mul]

/-- A coefficient bound for (65) at any chosen geometric ratio. -/
theorem norm_densityCoefficient_mul_factorial_le_of_pos {s : ℕ} (hs : 0 < s)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ‖densityCoefficient s k‖ * (k.factorial : ℝ) ≤
      ((s.factorial : ℝ) * Real.exp ((s : ℝ) / r) ^ s) * r ^ k := by
  let q : ℝ := (s : ℝ) / r
  have hspos : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hq : 0 < q := div_pos hspos hr
  have hfact : ‖densityCoefficient s k‖ * q ^ k ≤
      ((s.factorial : ℝ) * Real.exp q ^ s) *
        (∑ κ ∈ densityCompositions s k, factorialWeight κ) := by
    rw [densityCoefficient_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hq.le k)).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro κ hκ
    calc
      _ ≤ (((s.factorial : ℝ) * factorialWeight κ) * factorialWeight κ) * q ^ k :=
        mul_le_mul_of_nonneg_right (abs_determinantWeight_le κ) (pow_nonneg hq.le k)
      _ = ((s.factorial : ℝ) * factorialWeight κ) * (factorialWeight κ * q ^ k) := by ring
      _ ≤ ((s.factorial : ℝ) * factorialWeight κ) * Real.exp q ^ s :=
        mul_le_mul_of_nonneg_left (scalar_factorialWeight_mul_pow hκ hq.le)
          (mul_nonneg (by positivity) (factorialWeight_nonneg κ))
      _ = _ := by ring
  have hbound :
      ‖densityCoefficient s k‖ * (k.factorial : ℝ) * q ^ k ≤
        ((s.factorial : ℝ) * Real.exp q ^ s) * (s : ℝ) ^ k := by
    calc
      _ = (‖densityCoefficient s k‖ * q ^ k) * (k.factorial : ℝ) := by ring
      _ ≤ (((s.factorial : ℝ) * Real.exp q ^ s) *
          (∑ κ ∈ densityCompositions s k, factorialWeight κ)) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hfact (by positivity)
      _ = _ := by rw [mul_assoc, factorialWeight_mul_factorial_sum]
  calc
    _ ≤ (((s.factorial : ℝ) * Real.exp q ^ s) * (s : ℝ) ^ k) / q ^ k :=
      (le_div_iff₀ (pow_pos hq k)).mpr hbound
    _ = _ := by
      rw [mul_div_assoc, ← div_pow, show (s : ℝ) / q = r by
        dsimp [q]; field_simp [hspos.ne', hr.ne']]

/-- The ratio 1/4 leaves a geometric majorant after the Laplace scaling by 2. -/
theorem norm_densityCoefficient_mul_factorial_le {s : ℕ} (hs : 0 < s) (k : ℕ) :
    ‖densityCoefficient s k‖ * (k.factorial : ℝ) ≤
      ((s.factorial : ℝ) * Real.exp (4 * (s : ℝ)) ^ s) * (1 / 4 : ℝ) ^ k := by
  have h := norm_densityCoefficient_mul_factorial_le_of_pos hs (r := 1 / 4) (by norm_num) k
  rw [show (s : ℝ) / (1 / 4 : ℝ) = 4 * (s : ℝ) by ring] at h
  exact h

/-- Summability of the absolute Laplace monomial integrals in (66). -/
theorem summable_densityCoefficient_factorial_two {s : ℕ} (hs : 0 < s) :
    Summable (fun k => ‖densityCoefficient s k‖ * (k.factorial : ℝ) * (2 : ℝ) ^ k) := by
  let C : ℝ := (s.factorial : ℝ) * Real.exp (4 * (s : ℝ)) ^ s
  apply Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left C)
  intro k
  calc
    _ ≤ (C * (1 / 4 : ℝ) ^ k) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (norm_densityCoefficient_mul_factorial_le hs k) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]


private theorem summable_modifiedBesselSeries_abs (m : ℕ) (u : ℝ) :
    Summable (fun k : ℕ => ‖u ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (Real.summable_pow_div_factorial ‖u‖)
  intro k
  rw [norm_div, norm_mul, norm_pow]
  have hp : (0 : ℝ) < k.factorial := by positivity
  have hm : (1 : ℝ) ≤ (k + m).factorial := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + m))
  rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (zero_le_one.trans hm)]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) k) hp (le_mul_of_one_le_right hp.le hm)

private theorem tsum_prod_fin_nat {s : ℕ} (f : Fin s → ℕ → ℝ)
    (hf : ∀ i, Summable (fun k => ‖f i k‖)) :
    (Summable (fun κ : Fin s → ℕ => ‖∏ i, f i (κ i)‖)) ∧
    (∏ i, ∑' k, f i k) = ∑' κ : Fin s → ℕ, ∏ i, f i (κ i) := by
  induction s with
  | zero =>
    let : Unique (Fin 0 → ℕ) := ⟨⟨fun i => i.elim0⟩, fun g => funext fun i => i.elim0⟩
    let := Fintype.ofSubsingleton (default : Fin 0 → ℕ)
    exact ⟨Summable.of_finite, by simp [tsum_fintype]⟩
  | succ s ih =>
    obtain ⟨hs, hprod⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    let e := Fin.consEquiv (fun _ : Fin (s + 1) => ℕ)
    constructor
    · apply e.summable_iff.mp
      simpa [e, Function.comp_def, Fin.consEquiv, Fin.prod_univ_succ] using
        (summable_mul_of_summable_norm (hf 0) hs).norm
    · rw [Fin.prod_univ_succ, hprod, tsum_mul_tsum_of_summable_norm (hf 0) hs,
        ← e.tsum_eq]
      exact tsum_congr fun p => by simp [e, Fin.consEquiv, Fin.prod_univ_succ]

private def besselPermutationTerm {s : ℕ} (u : ℝ) (σ : Equiv.Perm (Fin s))
    (κ : Fin s → ℕ) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ i, u ^ κ i / (((κ i).factorial : ℝ) * ((κ i + (i.val + (σ i).val + 1)).factorial : ℝ))

private theorem summable_besselPermutationTerm_abs {s : ℕ} (u : ℝ)
    (σ : Equiv.Perm (Fin s)) : Summable (fun κ => ‖besselPermutationTerm u σ κ‖) := by
  unfold besselPermutationTerm
  simp only [norm_mul]
  exact (tsum_prod_fin_nat _ (fun i =>
    summable_modifiedBesselSeries_abs (i.val + (σ i).val + 1) u)).1.mul_left _

private theorem sum_besselPermutationTerm {s : ℕ} (u : ℝ) (κ : Fin s → ℕ) :
    (∑ σ : Equiv.Perm (Fin s), besselPermutationTerm u σ κ) =
      determinantWeight κ * u ^ totalDegree κ := by
  rw [determinantWeight, ← (Matrix.det_transpose (factorialMatrix κ)), Matrix.det_apply',
    Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [besselPermutationTerm, totalDegree, ← Finset.prod_pow_eq_pow_sum]
  simp only [factorialMatrix, Matrix.transpose_apply, Matrix.of_apply, factorialWeight]
  simp only [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [div_eq_mul_inv, mul_inv, show κ i + (i.val + (σ i).val + 1) =
      κ i + i.val + (σ i).val + 1 by omega]
  ring

/-- Equation (65), grouped by the total degree of the tuple of Bessel
series indices. The row and column powers are already canceled in
the definition of `modifiedBesselSeries`. -/
theorem modifiedBesselDet_eq_tsum_densityCoefficient (s : ℕ) (u : ℝ) :
    (Matrix.of (fun i j : Fin s => modifiedBesselSeries (i.val + j.val + 1) u)).det =
      ∑' k : ℕ, (densityCoefficient s k).re * u ^ k := by
  classical
  let g : (Fin s → ℕ) → ℝ := fun κ => determinantWeight κ * u ^ totalDegree κ
  have hσ (σ : Equiv.Perm (Fin s)) : Summable (besselPermutationTerm u σ) :=
    (summable_besselPermutationTerm_abs u σ).of_norm
  have hg : Summable g := by
    simpa only [g, sum_besselPermutationTerm] using
      (summable_sum (s := Finset.univ) (fun σ _ => hσ σ))
  let e : (Σ k : ℕ, ↥(densityCompositions s k)) ≃ (Fin s → ℕ) :=
    (Equiv.sigmaCongrRight fun k =>
      Equiv.subtypeEquivRight (fun _ => mem_densityCompositions (s := s) (k := k))).trans
        (Equiv.sigmaFiberEquiv totalDegree)
  have he (p : Σ k : ℕ, ↥(densityCompositions s k)) : e p = p.2.1 := rfl
  calc
    _ = ∑ σ : Equiv.Perm (Fin s), ∑' κ : Fin s → ℕ, besselPermutationTerm u σ κ := by
      rw [← Matrix.det_transpose, Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Matrix.transpose_apply, Matrix.of_apply, besselPermutationTerm, tsum_mul_left]
      congr 1
      exact (tsum_prod_fin_nat _ (fun i =>
        summable_modifiedBesselSeries_abs (i.val + (σ i).val + 1) u)).2
    _ = ∑' κ, g κ := by
      rw [← Summable.tsum_finsetSum (fun σ _ => hσ σ)]
      exact tsum_congr (sum_besselPermutationTerm u)
    _ = ∑' k : ℕ, ∑' κ : ↥(densityCompositions s k), g κ := by
      have hgroup := (e.summable_iff.mpr hg).tsum_sigma' (fun k => Summable.of_finite)
      simp only [Function.comp_def] at hgroup
      rw [← e.tsum_eq g, hgroup]
      exact tsum_congr fun k => tsum_congr fun κ => congrArg g (he ⟨k, κ⟩)
    _ = _ := by
      apply tsum_congr
      intro k
      rw [Finset.tsum_subtype (densityCompositions s k) g, densityCoefficient_eq_ofReal, Complex.ofReal_re, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro κ hκ
      simp [g, mem_densityCompositions.mp hκ]

/-- The coefficients of (66) are real. -/
theorem ofReal_re_densityCoefficient (s k : ℕ) :
    ((densityCoefficient s k).re : ℂ) = densityCoefficient s k := by
  rw [densityCoefficient_eq_ofReal, Complex.ofReal_re]



private def integerDensityPrefactor (s : ℕ) : ℝ :=
  (-1 : ℝ) ^ (s * (s - 1) / 2) / JointMoments.barnesConstant (s : ℝ)

private theorem integer_phi_eq_series (h : Proposition2_6) {s : ℕ} (hs : 0 < s) {t : ℝ}
    (ht : 0 ≤ t) :
    phi (s : ℝ) (naturalParameter_admissible s) (2 * t) =
      (integerDensityPrefactor s : ℂ) *
        ∑' k, densityCoefficient s k * ((2 * t : ℝ) : ℂ) ^ k * (Real.exp (-t) : ℂ) := by
  have habs : |(2 : ℝ) * t| = 2 * t := abs_of_nonneg (by positivity)
  have ha : -(2 * t) / 2 = -t := by ring
  rw [h s hs, habs, ha, modifiedBesselDet_eq_tsum_densityCoefficient]
  push_cast
  rw [tsum_mul_right]
  simp only [ofReal_re_densityCoefficient]
  unfold integerDensityPrefactor
  push_cast
  ring

private def laplaceRate (x : ℝ) : ℂ := 1 - Complex.I * (x : ℂ)

private theorem laplaceRate_re (x : ℝ) : (laplaceRate x).re = 1 := by
  simp [laplaceRate, Complex.mul_re]

private theorem laplaceRate_ne_zero (x : ℝ) : laplaceRate x ≠ 0 := by
  intro h
  simpa [h] using laplaceRate_re x

private def densityLaplaceTerm (s : ℕ) (x : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  densityCoefficient s k * ((2 * t : ℝ) : ℂ) ^ k * Complex.exp (-laplaceRate x * (t : ℂ))

private theorem norm_densityLaplaceTerm (s : ℕ) (x : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖densityLaplaceTerm s x k t‖ =
      (‖densityCoefficient s k‖ * (2 : ℝ) ^ k) * (t ^ k * Real.exp (-t)) := by
  unfold densityLaplaceTerm
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp]
  have hr : (-laplaceRate x * (t : ℂ)).re = -t := by
    simp [Complex.mul_re, laplaceRate_re]
  rw [hr, mul_pow]
  ring

private theorem integrableOn_laplace_monomial (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Ioi 0) := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine (Real.GammaIntegral_convergent ha).congr_fun (fun t ht => ?_) measurableSet_Ioi
  change Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1) = _
  rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast]
  ring

private theorem integral_laplace_monomial (k : ℕ) :
    ∫ t : ℝ in Ioi (0 : ℝ), t ^ k * Real.exp (-t) = (k.factorial : ℝ) := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := Real.Gamma_eq_integral ha
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change _ = Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1)
  rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast]
  ring

private theorem integrableOn_densityLaplaceTerm (s : ℕ) (x : ℝ) (k : ℕ) :
    IntegrableOn (densityLaplaceTerm s x k) (Ioi 0) := by
  have hc : Continuous (densityLaplaceTerm s x k) := by unfold densityLaplaceTerm; fun_prop
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  have h : IntegrableOn (fun t : ℝ =>
      (‖densityCoefficient s k‖ * (2 : ℝ) ^ k) * (t ^ k * Real.exp (-t))) (Ioi 0) :=
    (integrableOn_laplace_monomial k).const_mul _
  exact h.congr_fun (fun t ht => (norm_densityLaplaceTerm s x k ht).symm) measurableSet_Ioi

private theorem integral_norm_densityLaplaceTerm (s : ℕ) (x : ℝ) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖densityLaplaceTerm s x k t‖ =
      ‖densityCoefficient s k‖ * (k.factorial : ℝ) * (2 : ℝ) ^ k := by
  calc
    _ = ∫ t : ℝ in Ioi (0 : ℝ),
          (‖densityCoefficient s k‖ * (2 : ℝ) ^ k) * (t ^ k * Real.exp (-t)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => norm_densityLaplaceTerm s x k ht)
    _ = _ := by rw [integral_const_mul, integral_laplace_monomial]; ring

private theorem two_mul_integral_densityLaplaceTerm (s : ℕ) (x : ℝ) (k : ℕ) :
    (2 : ℂ) * (∫ t in Ioi (0 : ℝ), densityLaplaceTerm s x k t) = densitySeriesTerm s x k := by
  have ha : 0 < ((k : ℂ) + 1).re := by simp; positivity
  have hr : 0 < (laplaceRate x).re := by rw [laplaceRate_re]; norm_num
  have hg := gammaLaplace_complexRate ha hr
  rw [show (k : ℂ) + 1 - 1 = (k : ℂ) by ring] at hg
  rw [Complex.Gamma_nat_eq_factorial] at hg
  simp only [Complex.cpow_natCast, Complex.cpow_neg, ← Nat.cast_succ] at hg
  have hc :
      (∫ t in Ioi (0 : ℝ), densityLaplaceTerm s x k t) =
        (densityCoefficient s k * (2 : ℂ) ^ k) *
          ∫ t : ℝ in Ioi (0 : ℝ), (t : ℂ) ^ k * Complex.exp (-laplaceRate x * (t : ℂ)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold densityLaplaceTerm
    push_cast
    rw [mul_pow]
    ring
  rw [hc, hg, densitySeriesTerm, ← laplaceRate, div_pow, div_eq_mul_inv,
    pow_succ (2 : ℂ) k, ← inv_pow, pow_succ (laplaceRate x)⁻¹ k]
  ring

/-- The integral and infinite sum are exchangeable in (64)–(66).
The factor two comes from the scaling in `phi` and the power
`(2 / (1 - I * x)) ^ (k + 1)` in (66). -/
theorem two_mul_integer_phi_halfLine_of_proposition2_6 (h : Proposition2_6) {s : ℕ}
    (hs : 0 < s) (x : ℝ) :
    (2 : ℂ) * (∫ t : ℝ in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
          phi (s : ℝ) (naturalParameter_admissible s) (2 * t)) =
      (integerDensityPrefactor s : ℂ) * ∑' k, densitySeriesTerm s x k := by
  have hL : Summable (fun k => ∫ t in Ioi (0 : ℝ), ‖densityLaplaceTerm s x k t‖) := by
    simp_rw [integral_norm_densityLaplaceTerm]
    exact summable_densityCoefficient_factorial_two hs
  have hF := integral_tsum_of_summable_integral_norm (integrableOn_densityLaplaceTerm s x) hL
  have hsum :
      (∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
            phi (s : ℝ) (naturalParameter_admissible s) (2 * t)) =
        (integerDensityPrefactor s : ℂ) *
          ∫ t in Ioi (0 : ℝ), ∑' k, densityLaplaceTerm s x k t := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
      phi (s : ℝ) (naturalParameter_admissible s) (2 * t) =
        (integerDensityPrefactor s : ℂ) * ∑' k, densityLaplaceTerm s x k t
    rw [integer_phi_eq_series h hs ht.le, mul_left_comm, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro k
    rw [densityLaplaceTerm, mul_comm (Complex.exp _), mul_assoc]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    unfold laplaceRate
    push_cast
    ring
  rw [hsum, ← hF, mul_left_comm, ← tsum_mul_left]
  congr 1
  exact tsum_congr (two_mul_integral_densityLaplaceTerm s x)



private def coefficientGrowth (s : ℕ) : ℝ :=
  (s.factorial : ℝ) * Real.exp (4 * (s : ℝ)) ^ s

private theorem phi_norm_le_exp_of_nonneg (h : Proposition2_6) {s : ℕ} (hs : 0 < s)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖phi (s : ℝ) (naturalParameter_admissible s) (2 * t)‖ ≤
      (|integerDensityPrefactor s| * coefficientGrowth s) * Real.exp (-t / 2) := by
  let f : ℕ → ℂ := fun k => densityCoefficient s k * ((2 * t : ℝ) : ℂ) ^ k
  let g : ℕ → ℝ := fun k => coefficientGrowth s * ((t / 2) ^ k / (k.factorial : ℝ))
  have hle (k : ℕ) : ‖f k‖ ≤ g k := by
    rw [show ‖f k‖ = ‖densityCoefficient s k‖ * (2 * t) ^ k by
      rw [show f k = densityCoefficient s k * ((2 * t : ℝ) : ℂ) ^ k by rfl,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    have hk : (0 : ℝ) < k.factorial := by positivity
    change _ ≤ coefficientGrowth s * ((t / 2) ^ k / (k.factorial : ℝ))
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hk).mpr
    calc
      _ = (‖densityCoefficient s k‖ * (k.factorial : ℝ)) * (2 * t) ^ k := by ring
      _ ≤ (coefficientGrowth s * (1 / 4 : ℝ) ^ k) * (2 * t) ^ k :=
        mul_le_mul_of_nonneg_right (norm_densityCoefficient_mul_factorial_le hs k) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← mul_pow, show 1 / 4 * (2 * t) = t / 2 by ring]
  have hg : Summable g := (Real.summable_pow_div_factorial _).mul_left _
  have hf : Summable (fun k => ‖f k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  have hsumg : (∑' k, g k) = coefficientGrowth s * Real.exp (t / 2) := by
    rw [show g = fun k => coefficientGrowth s * ((t / 2) ^ k / (k.factorial : ℝ)) by rfl,
      tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hb : ‖∑' k, f k‖ ≤ coefficientGrowth s * Real.exp (t / 2) :=
    (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hle hg).trans_eq hsumg)
  rw [integer_phi_eq_series h hs ht, tsum_mul_right]
  change ‖(integerDensityPrefactor s : ℂ) * ((∑' k, f k) * (Real.exp (-t) : ℂ))‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ |integerDensityPrefactor s| * ((coefficientGrowth s * Real.exp (t / 2)) *
        Real.exp (-t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) (abs_nonneg _)
    _ = _ := by
      rw [mul_assoc (coefficientGrowth s), ← Real.exp_add, show t / 2 + -t = -t / 2 by ring]
      ring

private theorem continuous_scaled_phi (s : ℕ) :
    Continuous (fun t => phi (s : ℝ) (naturalParameter_admissible s) (2 * t)) := by
  simpa [phi_eq_charFun] using
    (continuous_charFun (μ := (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure))

/-- Absolute integrability of the characteristic function in (63). -/
theorem integrable_scaled_integer_phi_of_proposition2_6 (h : Proposition2_6) {s : ℕ}
    (hs : 0 < s) :
    Integrable (fun t => phi (s : ℝ) (naturalParameter_admissible s) (2 * t)) := by
  let f : ℝ → ℂ := fun t => phi (s : ℝ) (naturalParameter_admissible s) (2 * t)
  have hpos : IntegrableOn f (Ioi 0) := by
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (-t / 2)) (Ioi 0) := by
      rw [show (fun t : ℝ => Real.exp (-t / 2)) = (fun t : ℝ => Real.exp (-(1 / 2) * t)) by
        ext t
        congr 1
        ring]
      exact integrableOn_exp_mul_Ioi (by norm_num) 0
    have hint : Integrable (fun t : ℝ =>
        (|integerDensityPrefactor s| * coefficientGrowth s) * Real.exp (-t / 2))
        (volume.restrict (Ioi 0)) := hexp.const_mul _
    exact hint.mono' (continuous_scaled_phi s).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => phi_norm_le_exp_of_nonneg h hs ht.le)
  have hneg : IntegrableOn f (Iic 0) := by
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (t / 2)) (Iic 0) := by
      rw [show (fun t : ℝ => Real.exp (t / 2)) = (fun t : ℝ => Real.exp ((1 / 2) * t)) by
        ext t
        congr 1
        ring]
      exact integrableOn_exp_mul_Iic (by norm_num) 0
    have hint : Integrable (fun t : ℝ =>
        (|integerDensityPrefactor s| * coefficientGrowth s) * Real.exp (t / 2))
        (volume.restrict (Iic 0)) := hexp.const_mul _
    apply hint.mono' (continuous_scaled_phi s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have hb := phi_norm_le_exp_of_nonneg h hs (neg_nonneg.mpr (mem_Iic.mp ht))
    rw [mul_neg, phi_even, neg_neg] at hb
    exact hb
  have hu := hneg.union hpos
  rwa [Iic_union_Ioi, integrableOn_univ] at hu

private theorem laplaceRate_normSq (x : ℝ) :
    Complex.normSq (laplaceRate x) = 1 + x ^ 2 := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, laplaceRate]; ring

private theorem one_le_norm_laplaceRate (x : ℝ) : 1 ≤ ‖laplaceRate x‖ := by
  have h := Complex.sq_norm (laplaceRate x)
  rw [laplaceRate_normSq] at h
  nlinarith [sq_nonneg x, norm_nonneg (laplaceRate x)]

private theorem norm_densitySeriesTerm (s : ℕ) (x : ℝ) (k : ℕ) :
    ‖densitySeriesTerm s x k‖ =
      (2 * (‖densityCoefficient s k‖ * (k.factorial : ℝ) * (2 : ℝ) ^ k)) /
        ‖laplaceRate x‖ ^ (k + 1) := by
  rw [densitySeriesTerm, ← laplaceRate]
  simp only [norm_mul, Complex.norm_natCast, norm_pow,
    norm_div, Complex.norm_ofNat, div_pow, pow_succ (2 : ℝ) k, mul_div_assoc]
  ring

/-- Absolute convergence of the density series, independent of Proposition 2.6. -/
theorem summable_norm_densitySeriesTerm {s : ℕ} (hs : 0 < s) (x : ℝ) :
    Summable (fun k => ‖densitySeriesTerm s x k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_densityCoefficient_factorial_two hs).mul_left 2)
  intro k
  rw [norm_densitySeriesTerm]
  exact div_le_self (by positivity) (one_le_pow₀ (one_le_norm_laplaceRate x))

/-- A Cauchy-tail majorant for the real part of each term in (67).
At degree zero the real part of the reciprocal gives the square decay. -/
theorem abs_re_densitySeriesTerm_le (s : ℕ) (x : ℝ) (k : ℕ) :
    |(densitySeriesTerm s x k).re| ≤
      (2 * (‖densityCoefficient s k‖ * (k.factorial : ℝ) * (2 : ℝ) ^ k)) /
        (1 + x ^ 2) := by
  by_cases hk : k = 0
  · subst k
    have hcast := ofReal_re_densityCoefficient s 0
    rw [densitySeriesTerm, ← laplaceRate, ← hcast, Nat.factorial_zero]
    norm_num
    have hz : ((2 : ℂ) / laplaceRate x).re = 2 / (1 + x ^ 2) := by
      rw [div_eq_mul_inv, Complex.mul_re]
      simp [Complex.inv_re, laplaceRate_re, laplaceRate_normSq, div_eq_mul_inv]
    rw [hz, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) / (1 + x ^ 2))]
    ring_nf
    exact le_rfl
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_densitySeriesTerm]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← laplaceRate_normSq, ← Complex.sq_norm]
    exact pow_le_pow_right₀ (one_le_norm_laplaceRate x) (by omega)

private def coefficientLaplaceMass (s : ℕ) : ℝ :=
  ∑' k, 2 * (‖densityCoefficient s k‖ * (k.factorial : ℝ) * (2 : ℝ) ^ k)

private theorem abs_densitySeries_le {s : ℕ} (hs : 0 < s) (x : ℝ) :
    |densitySeries s x| ≤
      (|(-1 : ℝ) ^ (s * (s - 1) / 2) /
          (2 * Real.pi * JointMoments.barnesConstant (s : ℝ))| * coefficientLaplaceMass s) *
        (1 + x ^ 2)⁻¹ := by
  have hs₀ := summable_norm_densitySeriesTerm hs x
  have hs₁ : Summable (fun k => ‖(densitySeriesTerm s x k).re‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs₀
    intro k
    exact Complex.abs_re_le_norm _
  have h := Complex.reCLM.map_tsum hs₀.of_norm
  change (∑' k, densitySeriesTerm s x k).re = ∑' k, (densitySeriesTerm s x k).re at h
  have hbound : Summable (fun k => 2 * (‖densityCoefficient s k‖ * (k.factorial : ℝ) *
      (2 : ℝ) ^ k) / (1 + x ^ 2)) :=
    ((summable_densityCoefficient_factorial_two hs).mul_left 2).div_const _
  have hre : |(∑' k, densitySeriesTerm s x k).re| ≤
      coefficientLaplaceMass s * (1 + x ^ 2)⁻¹ := by
    rw [h]
    calc
      _ ≤ ∑' k, ‖(densitySeriesTerm s x k).re‖ := norm_tsum_le_tsum_norm hs₁
      _ ≤ ∑' k, 2 * (‖densityCoefficient s k‖ * (k.factorial : ℝ) * (2 : ℝ) ^ k) /
          (1 + x ^ 2) := hs₁.tsum_le_tsum (abs_re_densitySeriesTerm_le s x) hbound
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [tsum_mul_right]
        rfl
  rw [densitySeries, abs_mul]
  exact (mul_le_mul_of_nonneg_left hre (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm

/-- A uniform bound on the (66) density series, independent of Proposition 2.6. -/
theorem densitySeries_uniform_bound {s : ℕ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ x, |densitySeries s x| ≤ C := by
  let C := |(-1 : ℝ) ^ (s * (s - 1) / 2) /
      (2 * Real.pi * JointMoments.barnesConstant (s : ℝ))| * coefficientLaplaceMass s
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) (tsum_nonneg (fun _ => by positivity))
  refine ⟨C, fun x => (abs_densitySeries_le hs x).trans ?_⟩
  rw [← div_eq_mul_inv]
  exact div_le_self hC (le_add_of_nonneg_right (sq_nonneg x))


private def integerFourierInput (s : ℕ) (v : ℝ) : ℂ :=
  phi (s : ℝ) (naturalParameter_admissible s) (2 * (2 * Real.pi * v))

private theorem integerFourierInput_eq_charFun (s : ℕ) (v : ℝ) :
    integerFourierInput s v =
      charFun (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure (-(2 * Real.pi * v)) := by
  unfold integerFourierInput
  rw [show 2 * (2 * Real.pi * v) = - (-(2 * (2 * Real.pi * v))) by ring,
    phi_even, phi_eq_charFun]
  congr 1
  ring

private theorem integrable_integerFourierInput (h : Proposition2_6) {s : ℕ} (hs : 0 < s) :
    Integrable (integerFourierInput s) :=
  (integrable_scaled_integer_phi_of_proposition2_6 h hs).comp_mul_left'
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)

private theorem continuous_integerFourierInput (s : ℕ) : Continuous (integerFourierInput s) :=
  (continuous_scaled_phi s).comp (by fun_prop)

private def integerFourierIntegrand (s : ℕ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
    phi (s : ℝ) (naturalParameter_admissible s) (2 * t)

private theorem norm_integerFourierIntegrand (s : ℕ) (x t : ℝ) :
    ‖integerFourierIntegrand s x t‖ = ‖phi (s : ℝ) (naturalParameter_admissible s) (2 * t)‖ := by
  simp [integerFourierIntegrand, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem integrable_integerFourierIntegrand (h : Proposition2_6) {s : ℕ} (hs : 0 < s) (x : ℝ) :
    Integrable (integerFourierIntegrand s x) := by
  have hc : Continuous (integerFourierIntegrand s x) := by
    exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)))).mul
      (continuous_scaled_phi s)
  exact (integrable_scaled_integer_phi_of_proposition2_6 h hs).norm.mono'
    hc.aestronglyMeasurable (ae_of_all _ fun t => (norm_integerFourierIntegrand s x t).le)

private theorem integerFourierIntegrand_neg (s : ℕ) (x t : ℝ) :
    integerFourierIntegrand s x (-t) = conj (integerFourierIntegrand s x t) := by
  unfold integerFourierIntegrand
  rw [map_mul, ← Complex.exp_conj]
  have hphi : phi (s : ℝ) (naturalParameter_admissible s) (2 * -t) =
      conj (phi (s : ℝ) (naturalParameter_admissible s) (2 * t)) := by
    rw [mul_neg, phi_eq_charFun, phi_eq_charFun, neg_div, charFun_neg]
  rw [hphi]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private theorem integral_integerFourierIntegrand_eq_halfLine (h : Proposition2_6) {s : ℕ}
    (hs : 0 < s) (x : ℝ) :
    (∫ t, integerFourierIntegrand s x t) =
      (2 : ℂ) * ((∫ t in Ioi (0 : ℝ), integerFourierIntegrand s x t).re : ℂ) := by
  have hi := integrable_integerFourierIntegrand h hs x
  have hsplit :
      (∫ t, integerFourierIntegrand s x t) =
        (∫ t in Iic (0 : ℝ), integerFourierIntegrand s x t) +
          ∫ t in Ioi (0 : ℝ), integerFourierIntegrand s x t := by
    simpa using (setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.integrableOn (s := Iic 0)) (hi.integrableOn (s := Ioi 0)))
  have hneg :
      (∫ t in Iic (0 : ℝ), integerFourierIntegrand s x t) =
        conj (∫ t in Ioi (0 : ℝ), integerFourierIntegrand s x t) := by
    rw [← integral_conj]
    have hr := integral_comp_neg_Iic 0 (fun t => conj (integerFourierIntegrand s x t))
    simpa [integerFourierIntegrand_neg] using hr
  rw [hsplit, hneg]
  rw [add_comm, Complex.add_conj]
  push_cast
  rfl

private theorem fourierInv_integerFourierInput_eq_integral (s : ℕ) (x : ℝ) :
    𝓕⁻ (integerFourierInput s) x =
      (↑((2 * Real.pi)⁻¹) : ℂ) * ∫ t, integerFourierIntegrand s x t := by
  have hsub (v : ℝ) :
      Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) • integerFourierInput s v =
        integerFourierIntegrand s x (2 * Real.pi * v) := by
    unfold integerFourierIntegrand integerFourierInput
    rw [smul_eq_mul]
    congr 2
    simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [Real.fourierInv_eq']
  simp_rw [hsub]
  rw [Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos)), Complex.real_smul]

/-- The inverse Fourier transform in (64), with every term evaluated as in (66). -/
theorem fourierInv_integerFourierInput_eq_densitySeries (h : Proposition2_6) {s : ℕ}
    (hs : 0 < s) (x : ℝ) :
    𝓕⁻ (integerFourierInput s) x = (densitySeries s x : ℂ) := by
  have hL := congrArg Complex.re (two_mul_integer_phi_halfLine_of_proposition2_6 h hs x)
  change ((2 : ℂ) * ∫ t in Ioi (0 : ℝ), integerFourierIntegrand s x t).re = _ at hL
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hL
  rw [fourierInv_integerFourierInput_eq_integral, integral_integerFourierIntegrand_eq_halfLine h hs]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, hL, ← Complex.ofReal_mul]
  congr 1
  unfold densitySeries integerDensityPrefactor
  rw [← div_eq_inv_mul, div_mul_eq_mul_div, div_div]
  ring

private theorem continuous_densitySeries (h : Proposition2_6) {s : ℕ} (hs : 0 < s) :
    Continuous (densitySeries s) := by
  have hf := integrable_integerFourierInput h hs
  have hfourier : Continuous (𝓕 (integerFourierInput s)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hi : Continuous (𝓕⁻ (integerFourierInput s)) := by
    rw [funext (Real.fourierInv_eq_fourier_neg (integerFourierInput s))]
    exact hfourier.comp continuous_neg
  have hreal := Complex.continuous_re.comp hi
  simpa only [Function.comp_def, fourierInv_integerFourierInput_eq_densitySeries h hs,
    Complex.ofReal_re] using hreal

private theorem integrable_densitySeries (h : Proposition2_6) {s : ℕ} (hs : 0 < s) :
    Integrable (densitySeries s) :=
  (integrable_inv_one_add_sq.const_mul
    (|(-1 : ℝ) ^ (s * (s - 1) / 2) /
      (2 * Real.pi * JointMoments.barnesConstant (s : ℝ))| * coefficientLaplaceMass s)).mono'
    (continuous_densitySeries h hs).aestronglyMeasurable
      (ae_of_all _ fun x => abs_densitySeries_le hs x)

private theorem integerDensity_fourier_eq_characteristic (h : Proposition2_6) {s : ℕ}
    (hs : 0 < s) :
    𝓕 (fun x => (densitySeries s x : ℂ)) =
      fun v => charFun (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure (-(2 * Real.pi * v)) := by
  have hfun : 𝓕⁻ (integerFourierInput s) = fun x => (densitySeries s x : ℂ) :=
    funext (fourierInv_integerFourierInput_eq_densitySeries h hs)
  have hi : Integrable (fun x => (densitySeries s x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (integrable_densitySeries h hs)
  rw [← hfun] at hi ⊢
  have heven : (fun x => integerFourierInput s (-x)) = integerFourierInput s := by
    ext x
    simp only [integerFourierInput, mul_neg, phi_even]
  have hforward : Integrable (𝓕 (integerFourierInput s)) := by
    rwa [Real.fourierInv_eq_fourier_comp_neg, heven] at hi
  exact ((continuous_integerFourierInput s).fourier_fourierInv_eq
    (integrable_integerFourierInput h hs) hforward).trans (funext (integerFourierInput_eq_charFun s))



private theorem hasDensity_of_charFun_eq_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℝ → ℝ} (hc : Continuous p) (hi : Integrable p)
    (hChar : ∀ t : ℝ, charFun μ t = ∫ x : ℝ,
      (p x : ℂ) * Complex.exp (↑(t * x) * Complex.I)) :
    HasDensity μ p := by
  let pPos : ℝ → ℝ := fun x => max (p x) 0
  let pNeg : ℝ → ℝ := fun x => max (-(p x)) 0
  let μPos : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (p x))
  let μNeg : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (-(p x)))
  have hePos (x : ℝ) : ENNReal.ofReal (p x) = ENNReal.ofReal (pPos x) := by
    dsimp [pPos]
    by_cases hx : 0 ≤ p x
    · rw [max_eq_left hx]
    · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx),
        ENNReal.ofReal_zero]
  have heNeg (x : ℝ) : ENNReal.ofReal (-(p x)) = ENNReal.ofReal (pNeg x) := by
    dsimp [pNeg]
    by_cases hx : 0 ≤ -(p x)
    · rw [max_eq_left hx]
    · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx),
        ENNReal.ofReal_zero]
  let : IsFiniteMeasure μPos := isFiniteMeasure_withDensity (by
    simp_rw [hePos]
    rw [← ofReal_integral_eq_lintegral_ofReal hi.pos_part (ae_of_all _ fun _ => le_max_right _ _)]
    exact ENNReal.ofReal_ne_top)
  let : IsFiniteMeasure μNeg := isFiniteMeasure_withDensity (by
    simp_rw [heNeg]
    rw [← ofReal_integral_eq_lintegral_ofReal hi.neg_part (ae_of_all _ fun _ => le_max_right _ _)]
    exact ENNReal.ofReal_ne_top)
  have hEq : μ + μNeg = μPos := by
    apply Measure.ext_of_charFun
    ext t
    let f : ℝ → ℂ := fun x => Complex.exp (↑(t * x) * Complex.I)
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hnorm (x : ℝ) : ‖f x‖ = 1 := by
      simp [f, Complex.norm_exp, Complex.mul_re]
    have hfint (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable f ν :=
      (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
        (ae_of_all _ fun x => (hnorm x).le)
    have hsmall {q : ℝ → ℝ} (hq : Integrable q) (hqc : Continuous q)
        (hq' : ∀ x, 0 ≤ q x) : Integrable (fun x => (q x : ℂ) * f x) := by
      refine hq.mono' (Complex.continuous_ofReal.comp hqc |>.mul hf).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      simp [hnorm x, Complex.norm_real, Real.norm_of_nonneg (hq' x)]
    have hfNeg : Integrable (fun x => (pNeg x : ℂ) * f x) :=
      hsmall hi.neg_part (hc.neg.max continuous_const) (fun _ => le_max_right _ _)
    have hfp : Integrable (fun x => (p x : ℂ) * f x) := by
      refine hi.norm.mono' (Complex.continuous_ofReal.comp hc |>.mul hf).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      simp [hnorm x, Complex.norm_real]
    rw [charFun_apply_real]
    simp only [← Complex.ofReal_mul]
    change (∫ x, f x ∂(μ + μNeg)) = charFun μPos t
    rw [integral_add_measure (hfint μ) (hfint μNeg)]
    have hF (ν : Measure ℝ) : (∫ x, f x ∂ν) = charFun ν t := by
      rw [charFun_apply_real]
      simp only [f, Complex.ofReal_mul]
    rw [hF μ, hChar t, ← hF μPos]
    have hnegMeas : Measurable (fun x => ENNReal.ofReal (-(p x))) :=
      hc.neg.measurable.ennreal_ofReal
    have hposMeas : Measurable (fun x => ENNReal.ofReal (p x)) :=
      hc.measurable.ennreal_ofReal
    rw [show μNeg = volume.withDensity (fun x => ENNReal.ofReal (-(p x))) by rfl,
      show μPos = volume.withDensity (fun x => ENNReal.ofReal (p x)) by rfl,
      integral_withDensity_eq_integral_toReal_smul hnegMeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f,
      integral_withDensity_eq_integral_toReal_smul hposMeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
    simp only [ENNReal.toReal_ofReal', Complex.real_smul]
    rw [← integral_add hfp hfNeg]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change (p x : ℂ) * f x + (pNeg x : ℂ) * f x = (pPos x : ℂ) * f x
    rw [← add_mul, ← Complex.ofReal_add]
    congr 2
    dsimp [pPos, pNeg]
    rcases le_total 0 (p x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), add_neg_cancel]
  let U : Set ℝ := {x | p x < 0}
  have hU : IsOpen U := isOpen_lt hc continuous_const
  have hdisj : {x | ENNReal.ofReal (p x) ≠ 0} ∩ U = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, hx'⟩
    exact hx (ENNReal.ofReal_eq_zero.mpr hx'.le)
  have hposZero : μPos U = 0 := by
    apply (withDensity_apply_eq_zero hc.measurable.ennreal_ofReal).mpr
    rw [hdisj, measure_empty]
  have hnegZero : μNeg U = 0 := by
    have h := congrArg (fun ν : Measure ℝ => ν U) hEq
    change (μ + μNeg) U = μPos U at h
    rw [Measure.add_apply, hposZero] at h
    exact (add_eq_zero.mp h).2
  have hnegSet : {x | ENNReal.ofReal (-(p x)) ≠ 0} ∩ U = U := by
    apply Set.inter_eq_right.mpr
    intro x hx
    exact (ENNReal.ofReal_pos.mpr (neg_pos.mpr hx)).ne'
  have hnull := (withDensity_apply_eq_zero hc.neg.measurable.ennreal_ofReal).mp hnegZero
  change volume ({x | ENNReal.ofReal (-(p x)) ≠ 0} ∩ U) = 0 at hnull
  rw [hnegSet] at hnull
  have hnonneg (x : ℝ) : 0 ≤ p x := by
    by_contra! hx
    exact (hU.measure_pos volume ⟨x, hx⟩).ne' hnull
  have hmNeg : μNeg = 0 := (withDensity_eq_zero_iff hc.neg.measurable.ennreal_ofReal.aemeasurable).mpr
    (ae_of_all _ fun x => ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hnonneg x)))
  exact ⟨hc.measurable, hi, hnonneg, by simpa only [hmNeg, add_zero] using hEq⟩

/-- The density conclusion of Theorem 1.5, following (63)–(66) from Proposition 2.6. -/
theorem integer_density_of_proposition2_6 (h : Proposition2_6) {s : ℕ} (hs : 0 < s) :
    HasDensity (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure (densitySeries s) := by
  apply hasDensity_of_charFun_eq_integral (continuous_densitySeries h hs) (integrable_densitySeries h hs)
  intro t
  have hF := congrFun (integerDensity_fourier_eq_characteristic h hs) (-t / (2 * Real.pi))
  have hsc : -(2 * Real.pi * (-t / (2 * Real.pi))) = t := by field_simp [Real.pi_ne_zero]
  rw [hsc] at hF
  rw [← hF, Real.fourier_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change Complex.exp (↑(-2 * Real.pi * inner ℝ x (-t / (2 * Real.pi))) * Complex.I) •
      (densitySeries s x : ℂ) = _
  rw [smul_eq_mul, mul_comm (Complex.exp _)]
  congr 3
  rw [Real.inner_apply]
  field_simp [Real.pi_ne_zero]

end

end DistinguishedPainleve
