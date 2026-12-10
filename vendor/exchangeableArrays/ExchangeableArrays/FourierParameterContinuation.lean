module

public import ExchangeableArrays.ShiftedFourierIntegrals
public import ExchangeableArrays.HalfPlaneContinuation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Fintype.BigOperators

/-! Fourier derivative moments and parameter continuation on the strict
Cauchy moment half-planes. The real-time trace is rank-normalized. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace ExchangeableArrays

/-- The unnormalized characteristic integral of the normalized row trace. -/
def fourierTraceIntegral (N : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  ∫ x : Fin N → ℝ, Complex.exp (-Complex.I * (t : ℂ) * (normalizedRowTrace x : ℂ)) *
    complexCauchyDensityWeight N s x

/-- The explicit observable for the mth real-time derivative. -/
def fourierTraceDerivativeObservable {N : ℕ} (m : ℕ) (t : ℝ) (x : Fin N → ℝ) : ℂ :=
  (-Complex.I * (normalizedRowTrace x : ℂ)) ^ m *
    Complex.exp (-Complex.I * (t : ℂ) * (normalizedRowTrace x : ℂ))

/-- The unnormalized Fourier derivative moment. -/
def fourierTraceDerivativeMoment (N : ℕ) (s : ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  ∫ x : Fin N → ℝ, fourierTraceDerivativeObservable m t x * complexCauchyDensityWeight N s x

private theorem abs_coordinate_le_bracketProduct {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    |x i| ≤ ∏ j, ‖(x j : ℂ) - Complex.I‖ := by
  have hcoord : |x i| ≤ ‖(x i : ℂ) - Complex.I‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero] using
      Complex.abs_re_le_norm ((x i : ℂ) - Complex.I)
  apply hcoord.trans
  simpa only [Finset.prod_singleton] using
    (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
      (fun j _ => norm_nonneg ((x j : ℂ) - Complex.I)) (fun j _ _ => by
        rw [norm_ofReal_sub_I]
        exact Real.one_le_rpow (by nlinarith [sq_nonneg (x j)]) (by norm_num)))

/-- Normalizing the trace removes the rank factor from its bracket bound. -/
theorem abs_normalizedRowTrace_le {N : ℕ} (x : Fin N → ℝ) :
    |normalizedRowTrace x| ≤ ∏ i, ‖(x i : ℂ) - Complex.I‖ := by
  by_cases hN : N = 0
  · subst N
    simp [normalizedRowTrace]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [normalizedRowTrace, abs_div, abs_of_pos hNpos]
  apply (div_le_iff₀ hNpos).mpr
  calc
    _ ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, ∏ i, ‖(x i : ℂ) - Complex.I‖ :=
      Finset.sum_le_sum (fun i _ => abs_coordinate_le_bracketProduct x i)
    _ = _ := by simp [mul_comm]

theorem norm_fourierTraceDerivativeObservable {N : ℕ} (m : ℕ) (t : ℝ) (x : Fin N → ℝ) :
    ‖fourierTraceDerivativeObservable m t x‖ = |normalizedRowTrace x| ^ m := by
  rw [fourierTraceDerivativeObservable, norm_mul, norm_fourierPhase, mul_one, norm_pow, norm_mul]
  simp only [norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]

/-- The mth derivative observable has exactly the coordinate bracket budget m. -/
theorem norm_fourierTraceDerivativeObservable_le {N : ℕ} (m : ℕ) (t : ℝ) (x : Fin N → ℝ) :
    ‖fourierTraceDerivativeObservable m t x‖ ≤ ∏ i, (1 + x i ^ 2) ^ ((m : ℝ) / 2) := by
  rw [norm_fourierTraceDerivativeObservable]
  calc
    _ ≤ (∏ i, ‖(x i : ℂ) - Complex.I‖) ^ m :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_normalizedRowTrace_le x) m
    _ = _ := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [norm_ofReal_sub_I, ← Real.rpow_natCast _ m,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + x i ^ 2)]
      congr 1
      ring

@[fun_prop]
theorem measurable_fourierTraceDerivativeObservable (N m : ℕ) (t : ℝ) :
    Measurable (fourierTraceDerivativeObservable (N := N) m t) := by
  unfold fourierTraceDerivativeObservable
  fun_prop

/-- An observable with a coordinate bracket bound is integrable against the
complex Cauchy weight in its strict domain. -/
theorem integrable_complexCauchyWeight_mul_of_bracket_bound (N : ℕ) {p : ℝ}
    (s : ℂ) (hp : p < 2 * s.re + 1) (f : (Fin N → ℝ) → ℂ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ x, ‖f x‖ ≤ C * ∏ i, (1 + x i ^ 2) ^ (p / 2)) :
    Integrable (fun x => f x * complexCauchyDensityWeight N s x) := by
  apply ((integrable_bracket_cauchyDensityWeight N hp).const_mul C).mono'
  · exact (hf.mul (measurable_complexCauchyDensityWeight N s)).aestronglyMeasurable
  · exact ae_of_all _ (fun x => by
      rw [norm_mul, norm_complexCauchyDensityWeight]
      have h := mul_le_mul_of_nonneg_right (hbound x) (cauchyDensityWeight_nonneg N s.re x)
      simpa only [mul_assoc] using h)

theorem integrable_fourierTraceDerivativeMoment (N : ℕ) (s : ℂ) (m : ℕ)
    (hm : (m : ℝ) < 2 * s.re + 1) (t : ℝ) :
    Integrable (fun x : Fin N → ℝ =>
      fourierTraceDerivativeObservable m t x * complexCauchyDensityWeight N s x) :=
  integrable_complexCauchyWeight_mul_of_bracket_bound N s hm _
    (measurable_fourierTraceDerivativeObservable N m t) 1
    (by simpa only [one_mul] using norm_fourierTraceDerivativeObservable_le (N := N) m t)

/-- Each Fourier derivative moment is holomorphic on its exact moment half-plane. -/
theorem differentiableOn_fourierTraceDerivativeMoment (N m : ℕ) (t : ℝ) :
    DifferentiableOn ℂ (fun s => fourierTraceDerivativeMoment N s m t)
      {s | ((m : ℝ) - 1) / 2 < s.re} :=
  differentiableOn_integral_complexCauchyDensityWeight N (m : ℝ)
    (fourierTraceDerivativeObservable m t) (measurable_fourierTraceDerivativeObservable N m t) 1
    (by simpa only [one_mul] using norm_fourierTraceDerivativeObservable_le (N := N) m t)

/-- One real-time differentiation moves to the next explicit moment. -/
theorem hasDerivAt_fourierTraceDerivativeMoment (N : ℕ) (s : ℂ) (m : ℕ)
    (hm : ((m+1 : ℕ) : ℝ) < 2 * s.re + 1) (t : ℝ) :
    HasDerivAt (fourierTraceDerivativeMoment N s m)
      (fourierTraceDerivativeMoment N s (m+1) t) t := by
  let F (u : ℝ) (x : Fin N → ℝ) :=
    fourierTraceDerivativeObservable m u x * complexCauchyDensityWeight N s x
  let F' (u : ℝ) (x : Fin N → ℝ) :=
    fourierTraceDerivativeObservable (m+1) u x * complexCauchyDensityWeight N s x
  have hmeas (u : ℝ) : Measurable (F u) :=
    (measurable_fourierTraceDerivativeObservable N m u).mul
      (measurable_complexCauchyDensityWeight N s)
  have hmeas' (u : ℝ) : Measurable (F' u) :=
    (measurable_fourierTraceDerivativeObservable N (m+1) u).mul
      (measurable_complexCauchyDensityWeight N s)
  have hi : Integrable (F t) := integrable_fourierTraceDerivativeMoment N s m
    (by push_cast at hm; linarith) t
  have hi' : Integrable (F' 0) := integrable_fourierTraceDerivativeMoment N s (m+1) hm 0
  have hbnd : ∀ᵐ x, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u x‖ ≤ ‖F' 0 x‖ := by
    exact ae_of_all _ (fun x u _ => by
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_fourierTraceDerivativeObservable,
        norm_fourierTraceDerivativeObservable])
  have hdiff : ∀ᵐ x, ∀ u ∈ (Set.univ : Set ℝ), HasDerivAt (fun v => F v x) (F' u x) u := by
    apply ae_of_all
    intro x u _
    have hphase := ((((hasDerivAt_id u).ofReal_comp.const_mul (-Complex.I)).mul_const
      (normalizedRowTrace x : ℂ)).cexp)
    have h := (hphase.const_mul ((-Complex.I * (normalizedRowTrace x : ℂ)) ^ m)).mul_const
      (complexCauchyDensityWeight N s x)
    convert h using 1 <;> dsimp [F, F', fourierTraceDerivativeObservable]
    all_goals ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun x => ‖F' 0 x‖) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall (fun u => (hmeas u).aestronglyMeasurable)) hi
    (hmeas' t).aestronglyMeasurable hbnd hi'.norm hdiff).2

/-- Exact real-time iterated derivatives, with precisely the moment hypothesis
needed for their literal integral representation. -/
theorem iteratedDeriv_fourierTraceIntegral (N : ℕ) (s : ℂ) (m : ℕ)
    (hm : (m : ℝ) < 2 * s.re + 1) :
    iteratedDeriv m (fourierTraceIntegral N s) = fourierTraceDerivativeMoment N s m := by
  induction m with
  | zero =>
    funext t
    simp only [iteratedDeriv_zero, fourierTraceDerivativeMoment,
      fourierTraceDerivativeObservable, fourierTraceIntegral, pow_zero, one_mul]
  | succ m ih =>
    have hm' : (m : ℝ) < 2 * s.re + 1 := by push_cast at hm; linarith
    rw [iteratedDeriv_succ, ih hm']
    funext t
    exact (hasDerivAt_fourierTraceDerivativeMoment N s m hm t).deriv


/-- Moving to the right decreases the absolute Cauchy density. -/
theorem cauchyDensityWeight_antitone (N : ℕ) (x : Fin N → ℝ) :
    Antitone (fun b : ℝ => cauchyDensityWeight N b x) := by
  intro a b hab
  unfold cauchyDensityWeight
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.prod_le_prod₀
  · intro i _
    exact Real.rpow_nonneg (by positivity) _
  · intro i _
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (x i)]) (by linarith)

/-- Uniform bound on a closed half-plane strictly inside the moment domain. -/
theorem norm_cauchyIntegral_le_of_bracket_bound (N : ℕ) {p b : ℝ} (hp : p < 2 * b + 1)
    (s : ℂ) (hs : b ≤ s.re) (f : (Fin N → ℝ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C * ∏ i, (1 + x i ^ 2) ^ (p / 2)) :
    ‖∫ x, f x * complexCauchyDensityWeight N s x‖ ≤
      C * ∫ x : Fin N → ℝ,
        (∏ i, (1 + x i ^ 2) ^ (p / 2)) * cauchyDensityWeight N b x := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_bracket_cauchyDensityWeight N hp).const_mul C)
  exact ae_of_all _ (fun x => by
    rw [norm_mul, norm_complexCauchyDensityWeight]
    calc
      _ ≤ (C * ∏ i, (1 + x i ^ 2) ^ (p / 2)) * cauchyDensityWeight N s.re x :=
        mul_le_mul_of_nonneg_right (hf x) (cauchyDensityWeight_nonneg N s.re x)
      _ ≤ (C * ∏ i, (1 + x i ^ 2) ^ (p / 2)) * cauchyDensityWeight N b x :=
        mul_le_mul_of_nonneg_left (cauchyDensityWeight_antitone N x hs)
          (mul_nonneg hC (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (by positivity) _)))
      _ = _ := mul_assoc _ _ _)

theorem norm_fourierTraceDerivativeMoment_le (N m : ℕ) (t : ℝ) {b : ℝ}
    (hm : (m : ℝ) < 2 * b + 1) (s : ℂ) (hs : b ≤ s.re) :
    ‖fourierTraceDerivativeMoment N s m t‖ ≤
      ∫ x : Fin N → ℝ, (∏ i, (1 + x i ^ 2) ^ ((m : ℝ) / 2)) * cauchyDensityWeight N b x := by
  change ‖∫ x, fourierTraceDerivativeObservable m t x * complexCauchyDensityWeight N s x‖ ≤ _
  simpa only [one_mul] using norm_cauchyIntegral_le_of_bracket_bound N hm s hs
    (fourierTraceDerivativeObservable m t) 1 zero_le_one
    (by simpa only [one_mul] using norm_fourierTraceDerivativeObservable_le (N := N) m t)

theorem norm_shiftedFourierMoment_le {l : ℕ} (n : Fin l → ℕ) (N : ℕ) (t : ℝ) {b : ℝ}
    (hn : (shiftedWeightedDegree n : ℝ) < 2 * b + 1) (s : ℂ) (hs : b ≤ s.re) :
    ‖shiftedFourierMoment n N s t‖ ≤ (N : ℝ) ^ shiftedTotalMultiplicity n *
      ∫ x : Fin N → ℝ,
        (∏ i, (1 + x i ^ 2) ^ ((shiftedWeightedDegree n : ℝ) / 2)) * cauchyDensityWeight N b x :=
  norm_cauchyIntegral_le_of_bracket_bound N hn s hs (shiftedFourierObservable n t)
    _ (by positivity) (norm_shiftedFourierObservable_le n t)

private def RightPolynomialGrowth (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ d

private theorem rightGrowth_bounded {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C) : RightPolynomialGrowth f :=
  ⟨C, hC, 0, by simpa only [pow_zero, mul_one] using hf⟩

private theorem rightGrowth_add {f g : ℂ → ℂ} (hf : RightPolynomialGrowth f)
    (hg : RightPolynomialGrowth g) : RightPolynomialGrowth (fun z => f z + g z) := by
  obtain ⟨C, hC, d, hf⟩ := hf
  obtain ⟨D, hD, e, hg⟩ := hg
  refine ⟨C+D, add_nonneg hC hD, d+e, fun z hz => ?_⟩
  have hbase : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  calc
    _ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C * (1+‖z‖)^d + D * (1+‖z‖)^e := add_le_add (hf z hz) (hg z hz)
    _ ≤ C * (1+‖z‖)^(d+e) + D * (1+‖z‖)^(d+e) := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (Nat.le_add_right d e)) hC)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (Nat.le_add_left e d)) hD)
    _ = _ := by ring

private theorem rightGrowth_neg {f : ℂ → ℂ} (hf : RightPolynomialGrowth f) :
    RightPolynomialGrowth (fun z => -f z) := by
  simpa only [RightPolynomialGrowth, norm_neg] using hf

private theorem rightGrowth_mul {f g : ℂ → ℂ} (hf : RightPolynomialGrowth f)
    (hg : RightPolynomialGrowth g) : RightPolynomialGrowth (fun z => f z * g z) := by
  obtain ⟨C, hC, d, hf⟩ := hf
  obtain ⟨D, hD, e, hg⟩ := hg
  refine ⟨C*D, mul_nonneg hC hD, d+e, fun z hz => ?_⟩
  rw [norm_mul]
  calc
    _ ≤ (C*(1+‖z‖)^d) * (D*(1+‖z‖)^e) :=
      mul_le_mul (hf z hz) (hg z hz) (norm_nonneg _) (mul_nonneg hC (by positivity))
    _ = _ := by rw [pow_add]; ring

private theorem rightGrowth_pow {f : ℂ → ℂ} (hf : RightPolynomialGrowth f) (d : ℕ) :
    RightPolynomialGrowth (fun z => f z ^ d) := by
  induction d with
  | zero => exact rightGrowth_bounded zero_le_one (by simp)
  | succ d ih => simpa only [pow_succ] using rightGrowth_mul ih hf

private theorem rightGrowth_finsetSum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, RightPolynomialGrowth (f i)) :
    RightPolynomialGrowth (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact rightGrowth_bounded le_rfl (by simp)
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using rightGrowth_add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem rightGrowth_polynomial (P : Polynomial ℂ) (b : ℂ) :
    RightPolynomialGrowth (fun z => P.eval (b+z)) := by
  have hconst (c : ℂ) : RightPolynomialGrowth (fun _ : ℂ => c) :=
    rightGrowth_bounded (norm_nonneg c) (fun _ _ => le_rfl)
  have hid : RightPolynomialGrowth (fun z : ℂ => z) :=
    ⟨1, zero_le_one, 1, fun z _ => by simpa only [pow_one, one_mul] using
      (le_add_of_nonneg_left zero_le_one : ‖z‖ ≤ 1+‖z‖)⟩
  have harg := rightGrowth_add (hconst b) hid
  have hsum := rightGrowth_finsetSum (Finset.range (P.natDegree+1))
    (fun k z => P.coeff k * (b+z)^k)
    (fun k _ => rightGrowth_mul (hconst (P.coeff k)) (rightGrowth_pow harg k))
  convert hsum using 1
  funext z
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Fixed polynomial coefficients preserve the Carlson continuation argument
for any finite family of bounded holomorphic moment integrals. -/
theorem polynomialCombination_eq_zero_of_integer_tail {ι : Type*} [Fintype ι]
    (a : ℝ) (b : ℕ) (hab : a < b) (F : ι → ℂ → ℂ) (P : ι → Polynomial ℂ)
    (hDiff : ∀ i, DifferentiableOn ℂ (F i) {s : ℂ | a < s.re})
    (hBound : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, (b : ℝ) ≤ s.re → ‖F i s‖ ≤ C)
    (hInteger : ∀ n : ℕ, b ≤ n → ∑ i, (P i).eval (n : ℂ) * F i (n : ℂ) = 0) :
    ∀ s : ℂ, a < s.re → ∑ i, (P i).eval s * F i s = 0 := by
  have hd : DifferentiableOn ℂ (fun s => ∑ i, (P i).eval s * F i s) {s : ℂ | a < s.re} :=
    DifferentiableOn.fun_sum (fun i _ => (P i).differentiableOn.mul (hDiff i))
  have hg : RightPolynomialGrowth (fun z => ∑ i, (P i).eval ((b : ℂ)+z) * F i ((b : ℂ)+z)) := by
    apply rightGrowth_finsetSum
    intro i _
    apply rightGrowth_mul (rightGrowth_polynomial (P i) b)
    obtain ⟨C, hC, hi⟩ := hBound i
    apply rightGrowth_bounded hC
    intro z hz
    apply hi
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  obtain ⟨C, _, d, hg⟩ := hg
  exact eq_zero_on_halfPlane_of_integer_tail hab hd hg hInteger


/-- An identity with fixed polynomial coefficients in `s`, verified on an
integer tail, holds on the full strict weighted-degree half-plane. The
Fourier derivatives on the right are literal real-time iterated derivatives. -/
theorem shiftedFourierMoment_eq_derivativePolynomial_of_integer_tail {l : ℕ}
    (n : Fin l → ℕ) (N D : ℕ) (t : ℝ) (P : Fin (D+1) → Polynomial ℂ)
    (hD : D ≤ shiftedWeightedDegree n) (b : ℕ)
    (hb : ((shiftedWeightedDegree n : ℝ) - 1) / 2 < b)
    (hInteger : ∀ k : ℕ, b ≤ k → shiftedFourierMoment n N (k : ℂ) t =
      ∑ m : Fin (D+1), (P m).eval (k : ℂ) *
        iteratedDeriv m.val (fourierTraceIntegral N (k : ℂ)) t) :
    ∀ s : ℂ, ((shiftedWeightedDegree n : ℝ) - 1) / 2 < s.re →
      shiftedFourierMoment n N s t = ∑ m : Fin (D+1), (P m).eval s *
        iteratedDeriv m.val (fourierTraceIntegral N s) t := by
  let a : ℝ := ((shiftedWeightedDegree n : ℝ) - 1) / 2
  have hm (m : Fin (D+1)) (s : ℂ) (hs : a < s.re) : (m.val : ℝ) < 2 * s.re + 1 := by
    have hle : (m.val : ℝ) ≤ (shiftedWeightedDegree n : ℝ) := by
      exact_mod_cast (Nat.le_of_lt_succ m.isLt).trans hD
    dsimp [a] at hs
    linarith
  have hnb : (shiftedWeightedDegree n : ℝ) < 2 * (b : ℝ) + 1 := by linarith
  have hmb (m : Fin (D+1)) : (m.val : ℝ) < 2 * (b : ℝ) + 1 := by
    simpa only [Complex.natCast_re] using hm m (b : ℂ) hb
  let F : Option (Fin (D+1)) → ℂ → ℂ := fun i s =>
    match i with
    | none => shiftedFourierMoment n N s t
    | some m => fourierTraceDerivativeMoment N s m.val t
  let Q : Option (Fin (D+1)) → Polynomial ℂ := fun i =>
    match i with
    | none => 1
    | some m => -(P m)
  have hDiff (i : Option (Fin (D+1))) : DifferentiableOn ℂ (F i) {s : ℂ | a < s.re} := by
    cases i with
    | none => exact differentiableOn_shiftedFourierMoment n N t
    | some m =>
      apply (differentiableOn_fourierTraceDerivativeMoment N m.val t).mono
      intro s hs
      change ((m.val : ℝ) - 1) / 2 < s.re
      have h := hm m s hs
      linarith
  have hBound (i : Option (Fin (D+1))) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, (b : ℝ) ≤ s.re → ‖F i s‖ ≤ C := by
    cases i with
    | none =>
      let C : ℝ := (N : ℝ) ^ shiftedTotalMultiplicity n *
        ∫ x : Fin N → ℝ, (∏ i, (1+x i^2)^((shiftedWeightedDegree n : ℝ)/2)) *
          cauchyDensityWeight N (b : ℝ) x
      refine ⟨C, ?_, fun s hs => norm_shiftedFourierMoment_le n N t hnb s hs⟩
      exact (norm_nonneg _).trans (norm_shiftedFourierMoment_le n N t hnb (b : ℂ) (by simp))
    | some m =>
      let C : ℝ := ∫ x : Fin N → ℝ, (∏ i, (1+x i^2)^((m.val : ℝ)/2)) *
        cauchyDensityWeight N (b : ℝ) x
      refine ⟨C, ?_, fun s hs => norm_fourierTraceDerivativeMoment_le N m.val t (hmb m) s hs⟩
      exact (norm_nonneg _).trans
        (norm_fourierTraceDerivativeMoment_le N m.val t (hmb m) (b : ℂ) (by simp))
  have hsum (s : ℂ) : (∑ i, (Q i).eval s * F i s) =
      shiftedFourierMoment n N s t -
        ∑ m : Fin (D+1), (P m).eval s * fourierTraceDerivativeMoment N s m.val t := by
    rw [Fintype.sum_option]
    simp only [Q, F, Polynomial.eval_one, one_mul, Polynomial.eval_neg, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hZeros : ∀ k : ℕ, b ≤ k → ∑ i, (Q i).eval (k : ℂ) * F i (k : ℂ) = 0 := by
    intro k hk
    have hsk : a < (k : ℂ).re := by
      rw [Complex.natCast_re]
      exact hb.trans_le (by exact_mod_cast hk)
    have hder (m : Fin (D+1)) := congrFun
      (iteratedDeriv_fourierTraceIntegral N (k : ℂ) m.val (hm m k hsk)) t
    rw [hsum]
    apply sub_eq_zero.mpr
    simpa only [hder] using hInteger k hk
  have hContinue := polynomialCombination_eq_zero_of_integer_tail a b hb F Q hDiff hBound hZeros
  intro s hs
  have hder (m : Fin (D+1)) := congrFun (iteratedDeriv_fourierTraceIntegral N s m.val (hm m s hs)) t
  have h := hContinue s hs
  rw [hsum] at h
  simpa only [hder] using sub_eq_zero.mp h


/-- The derivative-moment representation remains continuous at every real
time, even when the next derivative is outside the moment domain. -/
theorem continuous_fourierTraceDerivativeMoment (N : ℕ) (s : ℂ) (m : ℕ)
    (hm : (m : ℝ) < 2 * s.re + 1) : Continuous (fourierTraceDerivativeMoment N s m) := by
  have hi : Integrable (fun x : Fin N → ℝ =>
      (-Complex.I * (normalizedRowTrace x : ℂ)) ^ m * complexCauchyDensityWeight N s x) := by
    simpa only [fourierTraceDerivativeObservable, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one] using integrable_fourierTraceDerivativeMoment N s m hm 0
  have hc := continuous_integral_fourier_mul (measurable_normalizedRowTrace N) hi
  convert hc using 1
  funext t
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by dsimp [fourierTraceDerivativeObservable]; ring)

end ExchangeableArrays
