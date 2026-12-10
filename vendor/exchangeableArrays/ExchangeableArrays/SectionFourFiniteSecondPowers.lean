import ExchangeableArrays.SectionFourSecondMoments

/-! The unshifted finite second-power Fourier moments following (72).
The conversion from the shifted formulas uses the exact affine change of
each eigenvalue, and one justified time differentiation for the mixed term. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace ExchangeableArrays

/-- The finite Fourier moment of the `r`th power of the unshifted statistic
`p₂/N²`, in the paper's time convention. -/
def finiteSecondPowerFourier (N : ℕ) (s : ℂ) (r : ℕ) (t : ℝ) : ℂ :=
  Proposal.finiteExpectation N s (fun x =>
    Proposal.fourierPhase t (JointMoments.normalizedTrace x) *
      ((∑ i : Fin N, (x i : ℂ)^2)/(N : ℂ)^2)^r)

private def traceMultiplier {N : ℕ} (x : Fin N → ℝ) : ℂ :=
  -Complex.I * (normalizedRowTrace x : ℂ)

private def shiftedSecondPower {N : ℕ} (x : Fin N → ℝ) : ℂ :=
  (-2*Complex.I)⁻¹ ^ (2 : ℕ) / (N : ℂ) * ∑ i : Fin N, ((x i : ℂ)-Complex.I)^2

private def unshiftedSecondPower {N : ℕ} (x : Fin N → ℝ) : ℂ :=
  (∑ i : Fin N, (x i : ℂ)^2)/(N : ℂ)^2

private def weightedFourier (N : ℕ) (s : ℂ) (f : (Fin N → ℝ) → ℂ) (t : ℝ) : ℂ :=
  (∫ x : Fin N → ℝ, Proposal.fourierPhase t (normalizedRowTrace x) *
    (f x * complexCauchyDensityWeight N s x)) / complexCauchyNormalizer N s

private theorem finiteSecondPowerFourier_eq_weightedFourier (N : ℕ) (s : ℂ) (r : ℕ) :
    finiteSecondPowerFourier N s r = weightedFourier N s (fun x => unshiftedSecondPower x ^ r) := by
  funext t
  unfold finiteSecondPowerFourier Proposal.finiteExpectation weightedFourier unshiftedSecondPower
  rw [proposal_weight_eq_complexDensity]
  simp only [mul_assoc]
  rfl

private theorem weightedFourier_one (N : ℕ) (s : ℂ) (t : ℝ) :
    weightedFourier N s (fun _ => 1) t = Proposal.finitePhi N s t := by
  rw [proposal_finitePhi_eq_normalizedFourierTrace]
  simp only [weightedFourier, one_mul, Proposal.fourierPhase, normalizedFourierTrace, fourierTraceIntegral]

private def rowBracket {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ‖(x i : ℂ)-Complex.I‖

private theorem rowBracket_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ rowBracket x :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

private theorem norm_shiftedCoordinate_le_rowBracket {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    ‖(x i : ℂ)-Complex.I‖ ≤ rowBracket x := by
  simpa only [rowBracket, Finset.prod_singleton] using
    (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
      (fun j _ => norm_nonneg ((x j : ℂ)-Complex.I)) (fun j _ _ => by
        rw [norm_ofReal_sub_I]
        exact Real.one_le_rpow (by nlinarith [sq_nonneg (x j)]) (by norm_num)))

private theorem norm_unshiftedCoordinate_le_rowBracket {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    ‖(x i : ℂ)‖ ≤ rowBracket x := by
  refine (le_trans ?_ (norm_shiftedCoordinate_le_rowBracket x i))
  rw [Complex.norm_real, Real.norm_eq_abs]
  simpa only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero] using
    Complex.abs_re_le_norm ((x i : ℂ)-Complex.I)

private theorem norm_traceMultiplier_le_rowBracket {N : ℕ} (x : Fin N → ℝ) :
    ‖traceMultiplier x‖ ≤ rowBracket x := by
  simpa only [traceMultiplier, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul, rowBracket] using abs_normalizedRowTrace_le x

private theorem norm_squareSum_le_rowBracket {N : ℕ} (x : Fin N → ℝ)
    (f : Fin N → ℂ) (hf : ∀ i, ‖f i‖ ≤ rowBracket x) :
    ‖∑ i, f i^2‖ ≤ (N : ℝ)*rowBracket x^2 := by
  calc
    _ ≤ ∑ i, ‖f i^2‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin N, rowBracket x^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
    _ = _ := by simp

private theorem norm_shiftedSecondPower_le_rowBracket {N : ℕ} (x : Fin N → ℝ) :
    ‖shiftedSecondPower x‖ ≤
      (‖(-2*Complex.I : ℂ)⁻¹ ^ (2 : ℕ) / (N : ℂ)‖*(N : ℝ))*rowBracket x^2 := by
  rw [shiftedSecondPower, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_squareSum_le_rowBracket x _ (norm_shiftedCoordinate_le_rowBracket x)) (norm_nonneg _)

private theorem norm_unshiftedSecondPower_le_rowBracket {N : ℕ} (x : Fin N → ℝ) :
    ‖unshiftedSecondPower x‖ ≤ (‖((N : ℂ)^2)⁻¹‖*(N : ℝ))*rowBracket x^2 := by
  rw [unshiftedSecondPower, div_eq_inv_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_squareSum_le_rowBracket x _ (norm_unshiftedCoordinate_le_rowBracket x)) (norm_nonneg _)

private theorem rowBracket_pow_eq {N : ℕ} (x : Fin N → ℝ) (m : ℕ) :
    rowBracket x^m = ∏ i, (1+x i^2)^((m : ℝ)/2) := by
  rw [rowBracket, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_ofReal_sub_I, ← Real.rpow_natCast _ m,
    ← Real.rpow_mul (by positivity : 0 ≤ 1+x i^2)]
  congr 1
  ring

private theorem integrable_weighted_shiftedTraceMonomial (N : ℕ) (s : ℂ) (k r : ℕ)
    (h : ((k+2*r : ℕ) : ℝ) < 2*s.re+1) :
    Integrable (fun x : Fin N → ℝ =>
      (traceMultiplier x^k * shiftedSecondPower x^r)*complexCauchyDensityWeight N s x) := by
  let A : ℝ := ‖(-2*Complex.I : ℂ)⁻¹ ^ (2 : ℕ) / (N : ℂ)‖*(N : ℝ)
  refine integrable_complexCauchyWeight_mul_of_bracket_bound N s h _ ?_ (A^r) ?_
  · unfold traceMultiplier shiftedSecondPower normalizedRowTrace
    fun_prop
  intro x
  rw [← rowBracket_pow_eq, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ rowBracket x^k * (A*rowBracket x^2)^r := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (norm_nonneg _) (norm_traceMultiplier_le_rowBracket x) _
      · exact pow_le_pow_left₀ (norm_nonneg _) (norm_shiftedSecondPower_le_rowBracket x) _
      · positivity
      · exact pow_nonneg (rowBracket_nonneg x) _
    _ = _ := by rw [mul_pow, ← pow_mul, mul_left_comm, ← pow_add]

private theorem integrable_weighted_unshiftedSecondPower (N : ℕ) (s : ℂ) (r : ℕ)
    (h : ((2*r : ℕ) : ℝ) < 2*s.re+1) :
    Integrable (fun x : Fin N → ℝ => unshiftedSecondPower x^r*complexCauchyDensityWeight N s x) := by
  let A : ℝ := ‖((N : ℂ)^2)⁻¹‖*(N : ℝ)
  refine integrable_complexCauchyWeight_mul_of_bracket_bound N s h _ ?_ (A^r) ?_
  · unfold unshiftedSecondPower
    fun_prop
  intro x
  rw [← rowBracket_pow_eq, norm_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_unshiftedSecondPower_le_rowBracket x) _

private theorem continuous_finiteSecondPowerFourier (N : ℕ) (s : ℂ) (r : ℕ)
    (h : ((2*r : ℕ) : ℝ) < 2*s.re+1) :
    Continuous (finiteSecondPowerFourier N s r) := by
  rw [finiteSecondPowerFourier_eq_weightedFourier]
  exact (continuous_integral_fourier_mul (measurable_normalizedRowTrace N)
    (integrable_weighted_unshiftedSecondPower N s r h)).div_const _

private theorem measurable_phase (N : ℕ) (t : ℝ) :
    Measurable (fun x : Fin N → ℝ => Proposal.fourierPhase t (normalizedRowTrace x)) := by
  unfold Proposal.fourierPhase
  fun_prop

private theorem integrable_phase_mul (N : ℕ) (t : ℝ) {f : (Fin N → ℝ) → ℂ}
    (hf : Integrable f) :
    Integrable (fun x => Proposal.fourierPhase t (normalizedRowTrace x) * f x) :=
  hf.bdd_mul (measurable_phase N t).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_fourierPhase t (normalizedRowTrace x)).le)

private theorem weightedFourier_const_mul (N : ℕ) (s c : ℂ)
    (f : (Fin N → ℝ) → ℂ) (t : ℝ) :
    weightedFourier N s (fun x => c*f x) t = c*weightedFourier N s f t := by
  have h (x : Fin N → ℝ) : Proposal.fourierPhase t (normalizedRowTrace x) *
        (c*f x*complexCauchyDensityWeight N s x) =
      c*(Proposal.fourierPhase t (normalizedRowTrace x) *
        (f x*complexCauchyDensityWeight N s x)) := by ring
  simp_rw [weightedFourier, h, integral_const_mul, mul_div_assoc]

private theorem weightedFourier_sum {J : Type*} [Fintype J] (N : ℕ) (s : ℂ) (t : ℝ)
    (f : J → (Fin N → ℝ) → ℂ)
    (hf : ∀ j, Integrable (fun x => f j x*complexCauchyDensityWeight N s x)) :
    weightedFourier N s (fun x => ∑ j, f j x) t = ∑ j, weightedFourier N s (f j) t := by
  classical
  simp_rw [weightedFourier, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_phase_mul N t (hf j)), Finset.sum_div]

private theorem hasDerivAt_weightedFourier (N : ℕ) (s : ℂ) (f : (Fin N → ℝ) → ℂ)
    (hf : Integrable (fun x => f x*complexCauchyDensityWeight N s x))
    (hf' : Integrable (fun x => (traceMultiplier x*f x)*complexCauchyDensityWeight N s x))
    (t : ℝ) :
    HasDerivAt (weightedFourier N s f)
      (weightedFourier N s (fun x => traceMultiplier x*f x) t) t := by
  let F (u : ℝ) (x : Fin N → ℝ) := Proposal.fourierPhase u (normalizedRowTrace x) *
    (f x*complexCauchyDensityWeight N s x)
  let F' (u : ℝ) (x : Fin N → ℝ) := Proposal.fourierPhase u (normalizedRowTrace x) *
    ((traceMultiplier x*f x)*complexCauchyDensityWeight N s x)
  have hmeas (u : ℝ) : AEStronglyMeasurable (F u) volume :=
    (measurable_phase N u).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' t) volume :=
    (measurable_phase N t).aestronglyMeasurable.mul hf'.aestronglyMeasurable
  have hbnd : ∀ᵐ x, ∀ u ∈ (Set.univ : Set ℝ),
      ‖F' u x‖ ≤ ‖(traceMultiplier x*f x)*complexCauchyDensityWeight N s x‖ := by
    apply ae_of_all
    intro x u _
    dsimp only [F', Proposal.fourierPhase]
    rw [norm_mul, norm_fourierPhase, one_mul]
  have hdiff : ∀ᵐ x, ∀ u ∈ (Set.univ : Set ℝ), HasDerivAt (fun v => F v x) (F' u x) u := by
    apply ae_of_all
    intro x u _
    have hphase := ((((hasDerivAt_id u).ofReal_comp.const_mul (-Complex.I)).mul_const
      (normalizedRowTrace x : ℂ)).cexp)
    have h := hphase.mul_const (f x*complexCauchyDensityWeight N s x)
    convert h using 1 <;> dsimp [F, F', Proposal.fourierPhase, traceMultiplier]
    all_goals ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun x => ‖(traceMultiplier x*f x)*complexCauchyDensityWeight N s x‖)
    (s := Set.univ) Filter.univ_mem (Eventually.of_forall hmeas)
    (integrable_phase_mul N t hf) hmeas' hbnd hf'.norm hdiff).2
  exact h.div_const _

private theorem weightedFourier_tracePower (N : ℕ) (s : ℂ) (k : ℕ)
    (h : (k : ℝ) < 2*s.re+1) (t : ℝ) :
    weightedFourier N s (fun x => traceMultiplier x^k) t =
      iteratedDeriv k (Proposal.finitePhi N s) t := by
  rw [show Proposal.finitePhi N s = normalizedFourierTrace N s from
    funext (proposal_finitePhi_eq_normalizedFourierTrace N s),
    iteratedDeriv_normalizedFourierTrace, iteratedDeriv_fourierTraceIntegral N s k h]
  unfold weightedFourier fourierTraceDerivativeMoment fourierTraceDerivativeObservable
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  unfold Proposal.fourierPhase traceMultiplier
  ring

private theorem weightedFourier_shiftedSecondPower (N : ℕ) (s : ℂ) (r : ℕ) (t : ℝ) :
    weightedFourier N s (fun x => shiftedSecondPower x^r) t =
      Proposal.shiftedFiniteMoment (secondPowerOrders r) N s t := by
  have h (x : Fin N → ℝ) : shiftedSecondPower x^r =
      ((-2*Complex.I)⁻¹ ^ shiftedWeightedDegree (secondPowerOrders r) /
        (N : ℂ)^shiftedTotalMultiplicity (secondPowerOrders r)) *
        shiftedPowerProduct (secondPowerOrders r) x := by
    simp [shiftedSecondPower, secondPowerOrders, shiftedWeightedDegree, shiftedTotalMultiplicity,
      shiftedPowerProduct, mul_pow, div_pow, pow_mul]
  simp_rw [h, weightedFourier_const_mul]
  rw [proposal_shiftedFiniteMoment_eq_normalizedShiftedFourier]
  unfold normalizedShiftedFourier shiftedFourierMoment shiftedFourierObservable weightedFourier
  simp only [Proposal.fourierPhase, mul_assoc]

private theorem weightedFourier_mixed_eq_deriv (N : ℕ) (s : ℂ)
    (h : (3 : ℝ) < 2*s.re+1) (t : ℝ) :
    weightedFourier N s (fun x => traceMultiplier x*shiftedSecondPower x) t =
      deriv (Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s) t := by
  have hQ : Integrable (fun x : Fin N → ℝ =>
      shiftedSecondPower x*complexCauchyDensityWeight N s x) := by
    simpa only [pow_zero, one_mul, pow_one] using
      integrable_weighted_shiftedTraceMonomial N s 0 1 (by norm_num; linarith)
  have hZQ : Integrable (fun x : Fin N → ℝ =>
      (traceMultiplier x*shiftedSecondPower x)*complexCauchyDensityWeight N s x) := by
    simpa only [pow_one] using integrable_weighted_shiftedTraceMonomial N s 1 1 (by simpa using h)
  have hf : weightedFourier N s shiftedSecondPower =
      Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s := by
    funext u
    simpa only [pow_one] using weightedFourier_shiftedSecondPower N s 1 u
  exact (hf ▸ hasDerivAt_weightedFourier N s shiftedSecondPower hQ hZQ t).deriv.symm

private theorem unshiftedSecondPower_eq_affine {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    unshiftedSecondPower x = ((N : ℂ)⁻¹)*(1-2*traceMultiplier x-4*shiftedSecondPower x) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : ((-2*Complex.I : ℂ)⁻¹)^2 = -1/4 := by
    rw [inv_pow, mul_pow, Complex.I_sq]
    norm_num
  have hsum : (∑ i : Fin N, ((x i : ℂ)-Complex.I)^2) =
      (∑ i : Fin N, (x i : ℂ)^2) + (-2*Complex.I)*(∑ i : Fin N, (x i : ℂ)) - (N : ℂ) := by
    calc
      _ = ∑ i : Fin N, ((x i : ℂ)^2 + (-2*Complex.I)*(x i : ℂ)-1) := by
        apply Finset.sum_congr rfl
        intro i _
        linear_combination Complex.I_sq
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  unfold unshiftedSecondPower traceMultiplier shiftedSecondPower normalizedRowTrace
  rw [hc, hsum, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  field_simp
  ring

private theorem weightedFourier_linearCombination {J : Type*} [Fintype J]
    (N : ℕ) (s : ℂ) (t : ℝ) (a : J → ℂ) (f : J → (Fin N → ℝ) → ℂ)
    (hf : ∀ j, Integrable (fun x => f j x*complexCauchyDensityWeight N s x)) :
    weightedFourier N s (fun x => ∑ j, a j*f j x) t =
      ∑ j, a j*weightedFourier N s (f j) t := by
  rw [weightedFourier_sum N s t (fun j x => a j*f j x) (fun j => by
    simpa only [mul_assoc] using (hf j).const_mul (a j))]
  simp_rw [weightedFourier_const_mul]

private theorem finiteSecondPowerFourier_unshift (N : ℕ) (hN : 0 < N) (s : ℂ)
    (h : (2 : ℝ) < 2*s.re+1) (t : ℝ) :
    finiteSecondPowerFourier N s 1 t =
      (N : ℂ)⁻¹ * (Proposal.finitePhi N s t - 2*deriv (Proposal.finitePhi N s) t -
        4*Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s t) := by
  let a : Fin 3 → ℂ := ![1, -2, -4]
  let f : Fin 3 → (Fin N → ℝ) → ℂ := ![fun _ => 1, traceMultiplier, shiftedSecondPower]
  have hF (j : Fin 3) : Integrable (fun x => f j x*complexCauchyDensityWeight N s x) := by
    fin_cases j
    · simpa [f] using integrable_weighted_shiftedTraceMonomial N s 0 0 (by norm_num; linarith)
    · simpa [f] using integrable_weighted_shiftedTraceMonomial N s 1 0 (by norm_num; linarith)
    · simpa [f] using integrable_weighted_shiftedTraceMonomial N s 0 1 (by simpa using h)
  have hPoint (x : Fin N → ℝ) : unshiftedSecondPower x^1 = (N : ℂ)⁻¹*(∑ j, a j*f j x) := by
    rw [pow_one, unshiftedSecondPower_eq_affine hN, Fin.sum_univ_three]
    simp [a, f, hN.ne']
    ring
  rw [finiteSecondPowerFourier_eq_weightedFourier]
  simp_rw [hPoint, weightedFourier_const_mul]
  rw [weightedFourier_linearCombination N s t a f hF, Fin.sum_univ_three]
  simp [a, f, hN.ne', weightedFourier_one,
    show weightedFourier N s traceMultiplier t = deriv (Proposal.finitePhi N s) t by
      simpa only [pow_one, iteratedDeriv_one] using
        weightedFourier_tracePower N s 1 (by norm_num; linarith) t,
    show weightedFourier N s shiftedSecondPower t =
      Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s t by
      simpa only [pow_one] using weightedFourier_shiftedSecondPower N s 1 t]
  ring

private theorem finiteSecondPowerSqFourier_unshift (N : ℕ) (hN : 0 < N) (s : ℂ)
    (h : (4 : ℝ) < 2*s.re+1) (t : ℝ) :
    finiteSecondPowerFourier N s 2 t =
      ((N : ℂ)^2)⁻¹ * (Proposal.finitePhi N s t - 4*deriv (Proposal.finitePhi N s) t +
        4*iteratedDeriv 2 (Proposal.finitePhi N s) t -
        8*Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s t +
        16*deriv (Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s) t +
        16*Proposal.shiftedFiniteMoment (secondPowerOrders 2) N s t) := by
  let a : Fin 6 → ℂ := ![1, -4, 4, -8, 16, 16]
  let f : Fin 6 → (Fin N → ℝ) → ℂ :=
    ![fun _ => 1, traceMultiplier, fun x => traceMultiplier x^2, shiftedSecondPower,
      fun x => traceMultiplier x*shiftedSecondPower x, fun x => shiftedSecondPower x^2]
  have hF (j : Fin 6) : Integrable (fun x => f j x*complexCauchyDensityWeight N s x) := by
    fin_cases j
    · simpa [f] using integrable_weighted_shiftedTraceMonomial N s 0 0 (by norm_num; linarith)
    · simpa [f] using integrable_weighted_shiftedTraceMonomial N s 1 0 (by norm_num; linarith)
    · simpa [f] using integrable_weighted_shiftedTraceMonomial N s 2 0 (by norm_num; linarith)
    · simpa [f] using integrable_weighted_shiftedTraceMonomial N s 0 1 (by norm_num; linarith)
    · simpa [f] using integrable_weighted_shiftedTraceMonomial N s 1 1 (by norm_num; linarith)
    · simpa [f] using integrable_weighted_shiftedTraceMonomial N s 0 2 (by simpa using h)
  have hPoint (x : Fin N → ℝ) : unshiftedSecondPower x^2 =
      ((N : ℂ)^2)⁻¹*(∑ j, a j*f j x) := by
    rw [unshiftedSecondPower_eq_affine hN, mul_pow, inv_pow]
    simp [Fin.sum_univ_succ, a, f, hN.ne']
    ring
  rw [finiteSecondPowerFourier_eq_weightedFourier]
  simp_rw [hPoint, weightedFourier_const_mul]
  rw [weightedFourier_linearCombination N s t a f hF]
  simp [Fin.sum_univ_succ, a, f, hN.ne', weightedFourier_one,
    show weightedFourier N s traceMultiplier t = deriv (Proposal.finitePhi N s) t by
      simpa only [pow_one, iteratedDeriv_one] using
        weightedFourier_tracePower N s 1 (by norm_num; linarith) t,
    weightedFourier_tracePower N s 2 (by norm_num; linarith) t,
    show weightedFourier N s shiftedSecondPower t =
      Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s t by
      simpa only [pow_one] using weightedFourier_shiftedSecondPower N s 1 t,
    weightedFourier_mixed_eq_deriv N s (by linarith) t,
    weightedFourier_shiftedSecondPower N s 2 t]
  ring

private theorem hasDerivAt_iteratedDeriv_finitePhi (N : ℕ) (s : ℂ) (j : ℕ)
    (h : ((j+1 : ℕ) : ℝ) < 2*s.re+1) (t : ℝ) :
    HasDerivAt (iteratedDeriv j (Proposal.finitePhi N s))
      (iteratedDeriv (j+1) (Proposal.finitePhi N s) t) t := by
  have hΦ : Proposal.finitePhi N s = normalizedFourierTrace N s :=
    funext (proposal_finitePhi_eq_normalizedFourierTrace N s)
  have hF (m : ℕ) (hm : (m : ℝ) < 2*s.re+1) :
      iteratedDeriv m (Proposal.finitePhi N s) = fun u =>
        fourierTraceDerivativeMoment N s m u / complexCauchyNormalizer N s := by
    funext u
    rw [hΦ, iteratedDeriv_normalizedFourierTrace,
      iteratedDeriv_fourierTraceIntegral N s m hm]
  rw [hF j (by push_cast at h; linarith), hF (j+1) h]
  exact (hasDerivAt_fourierTraceDerivativeMoment N s j h t).div_const _

private theorem deriv_shiftedSecondPowerMoment_eq (N : ℕ) (hN : 0 < N) (s : ℂ)
    (hs : (3/2 : ℝ) < s.re) (t : ℝ) (ht : 0 < t) :
    deriv (Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s) t =
      (1/2 - (N : ℂ)*s/(2*(t : ℂ)^2))*deriv (Proposal.finitePhi N s) t +
      ((N : ℂ)*s/(t : ℂ)-1)/2*iteratedDeriv 2 (Proposal.finitePhi N s) t := by
  let Φ := Proposal.finitePhi N s
  let a (u : ℝ) : ℂ := ((N : ℂ)*s/(u : ℂ)-1)/2
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hΦ : HasDerivAt Φ (deriv Φ t) t := by
    simpa only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_finitePhi N s 0 (by norm_num; linarith) t
  have hd : HasDerivAt (deriv Φ) (iteratedDeriv 2 Φ t) t := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_finitePhi N s 1 (by norm_num; linarith) t
  have ha : HasDerivAt a (-((N : ℂ)*s)/(2*(t : ℂ)^2)) t := by
    have h := (((hasDerivAt_const t ((N : ℂ)*s)).div
      (hasDerivAt_id t).ofReal_comp hz).sub_const 1).div_const 2
    convert h using 1
    all_goals dsimp [a]
    ring
  have he : Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s =ᶠ[𝓝 t]
      fun u => Φ u/2 + a u*deriv Φ u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact shiftedSecondPowerMoment_eq N hN s (by linarith) u hu
  have hR := ((hΦ.div_const 2).add (ha.mul hd)).deriv
  change deriv (fun u => Φ u/2 + a u*deriv Φ u) t = _ at hR
  rw [he.deriv_eq, hR]
  dsimp only [a, Φ]
  ring

/-- The first unshifted finite formula after (72), with the exact rank
normalization and negative Fourier phase. -/
theorem finiteSecondPowerFourier_eq (N : ℕ) (hN : 0 < N) (s : ℂ)
    (hs : (1/2 : ℝ) < s.re) (t : ℝ) (ht : 0 < t) :
    finiteSecondPowerFourier N s 1 t =
      -(2*s)/(t : ℂ)*deriv (Proposal.finitePhi N s) t - Proposal.finitePhi N s t/(N : ℂ) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [finiteSecondPowerFourier_unshift N hN s (by linarith) t,
    shiftedSecondPowerMoment_eq N hN s hs t ht]
  field_simp
  ring

/-- The squared unshifted finite formula after (72), including all
finite-rank correction terms. -/
theorem finiteSecondPowerSqFourier_eq (N : ℕ) (hN : 0 < N) (s : ℂ)
    (hs : (3/2 : ℝ) < s.re) (t : ℝ) (ht : 0 < t) :
    finiteSecondPowerFourier N s 2 t =
      (4*s^2+2)/(t : ℂ)^2*iteratedDeriv 2 (Proposal.finitePhi N s) t +
      (4*s/((N : ℂ)*(t : ℂ))-12*s^2/(t : ℂ)^3)*deriv (Proposal.finitePhi N s) t +
      (1/(N : ℂ)^2-2/(t : ℂ)^2-4*s/((N : ℂ)*(t : ℂ)^2))*Proposal.finitePhi N s t := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [finiteSecondPowerSqFourier_unshift N hN s (by linarith) t,
    deriv_shiftedSecondPowerMoment_eq N hN s hs t ht,
    shiftedSecondPowerMoment_eq N hN s (by linarith) t ht,
    shiftedSecondPowerSqMoment_eq N hN s hs t ht]
  unfold shiftedSqCoeffZero shiftedSqCoeffOne shiftedSqCoeffTwo
  field_simp
  ring

/-- The finite first formula extends from positive time to its ordinary
unshifted second-power moment. -/
theorem finiteSecondPowerFourier_representsFromRight (N : ℕ) (hN : 0 < N) (s : ℂ)
    (hs : (1/2 : ℝ) < s.re) :
    Proposal.RepresentsFromRight (finiteSecondPowerFourier N s 1)
      (fun t => -(2*s)/(t : ℂ)*deriv (Proposal.finitePhi N s) t - Proposal.finitePhi N s t/(N : ℂ)) := by
  have hC := continuous_finiteSecondPowerFourier N s 1 (by norm_num; linarith)
  have he t ht := (finiteSecondPowerFourier_eq N hN s hs t ht).symm
  exact ⟨he, tendsto_from_right_of_eqOn hC.continuousAt he⟩

/-- The finite squared formula has the ordinary unshifted squared moment
as its right limit at zero. -/
theorem finiteSecondPowerSqFourier_representsFromRight (N : ℕ) (hN : 0 < N) (s : ℂ)
    (hs : (3/2 : ℝ) < s.re) :
    Proposal.RepresentsFromRight (finiteSecondPowerFourier N s 2)
      (fun t => (4*s^2+2)/(t : ℂ)^2*iteratedDeriv 2 (Proposal.finitePhi N s) t +
        (4*s/((N : ℂ)*(t : ℂ))-12*s^2/(t : ℂ)^3)*deriv (Proposal.finitePhi N s) t +
        (1/(N : ℂ)^2-2/(t : ℂ)^2-4*s/((N : ℂ)*(t : ℂ)^2))*Proposal.finitePhi N s t) := by
  have hC := continuous_finiteSecondPowerFourier N s 2 (by norm_num; linarith)
  have he t ht := (finiteSecondPowerSqFourier_eq N hN s hs t ht).symm
  exact ⟨he, tendsto_from_right_of_eqOn hC.continuousAt he⟩

/-- At real parameters this is the corresponding expectation for the
actual labelled finite Cauchy law. -/
theorem finiteSecondPowerFourier_eq_integral_finiteLaw (N : ℕ) (s : ℝ)
    (hs : -(1/2 : ℝ) < s) (r : ℕ) (t : ℝ) :
    finiteSecondPowerFourier N (s : ℂ) r t =
      ∫ x, Proposal.fourierPhase t (JointMoments.normalizedTrace x) *
        (((∑ i : Fin N, (x i)^2)/(N : ℝ)^2)^r : ℝ)
        ∂Proposal.finiteLaw N s := by
  unfold finiteSecondPowerFourier
  rw [proposal_finiteExpectation_eq_integral_finiteLaw N s hs]
  simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

end ExchangeableArrays
