import DistinguishedPainleve.WinnEntry
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
The finite ladder calculation for Proposition 2.3. Equation numbers in the
proof below refer to Chen and McKay (2012), Appendix C, cited as [21] in
arXiv:2009.04760v3. The next input needed here is the sum rule for the
monic orthogonal polynomials of the deformed Laguerre weight.
-/

open Filter Finset MeasureTheory Polynomial Set
open scoped Topology BigOperators

namespace DistinguishedPainleve

noncomputable section

def laguerreLadderA (t R z : ℝ) : ℝ :=
  (1 - R) / z + R / (z + t)

def laguerreLadderB (n t r z : ℝ) : ℝ :=
  -(n + r) / z + r / (z + t)

def laguerrePotentialDeriv (α tilt t z : ℝ) : ℝ :=
  1 - α / z - tilt / (z + t)

/-- The supplementary sum rule (S₂′) with the Laguerre rational functions
(219)–(220) and the sum of the lower-degree functions (A_j). -/
def DeformedLaguerreLadderSumRule (n α tilt t r β R Rprev Rsum : ℝ) : Prop :=
  ∀ z : ℝ, z ≠ 0 → z + t ≠ 0 →
    laguerreLadderB n t r z ^ 2 +
      laguerrePotentialDeriv α tilt t z * laguerreLadderB n t r z +
      (n - Rsum) / z + Rsum / (z + t) =
    β * laguerreLadderA t R z * laguerreLadderA t Rprev z

theorem sum_laguerreLadderA {N : ℕ} (t z : ℝ) (R : Fin N → ℝ) :
    (∑ j, laguerreLadderA t (R j) z) =
      ((N : ℝ) - ∑ j, R j) / z + (∑ j, R j) / (z + t) := by
  simp only [laguerreLadderA, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- The two double-pole identities (226), (229) and the sum relation
(232) from (S₂′). After denominator clearance the polynomial is quadratic.
The values at (t,2t,3t) determine its top coefficient and its values
at (0) and (-t), which encode the double poles. -/
theorem laguerreLadder_residues {n α tilt t r β R Rprev Rsum : ℝ} (ht : 0 < t)
    (h : DeformedLaguerreLadderSumRule n α tilt t r β R Rprev Rsum) :
    β * (1 - R) * (1 - Rprev) = (n + r) * (n + r + α) ∧
    β * R * Rprev = r * (r - tilt) ∧
    t * Rsum = n * (n + α + tilt) - β - t * r := by
  let a (q z : ℝ) := z + t * (1 - q)
  let b (z : ℝ) := -n * z - (n + r) * t
  let v (z : ℝ) := z * (z + t) - α * (z + t) - tilt * z
  let c (z : ℝ) := n * z + (n - Rsum) * t
  let F (z : ℝ) := b z ^ 2 + v z * b z + c z * (z * (z + t)) - β * a R z * a Rprev z
  have hF (z : ℝ) (hz : z ≠ 0) (hzt : z + t ≠ 0) : F z = 0 := by
    have hd : z * (z + t) ≠ 0 := mul_ne_zero hz hzt
    have hA (q : ℝ) : laguerreLadderA t q z = a q z / (z * (z + t)) := by
      unfold laguerreLadderA
      dsimp only [a]
      field_simp
      ring
    have hB : laguerreLadderB n t r z = b z / (z * (z + t)) := by
      unfold laguerreLadderB
      dsimp only [b]
      field_simp
      ring
    have hv : laguerrePotentialDeriv α tilt t z = v z / (z * (z + t)) := by
      unfold laguerrePotentialDeriv
      dsimp only [v]
      field_simp
    have hc : (n - Rsum) / z + Rsum / (z + t) = c z / (z * (z + t)) := by
      dsimp only [c]
      field_simp
      ring
    have hzEq : laguerreLadderB n t r z ^ 2 +
          laguerrePotentialDeriv α tilt t z * laguerreLadderB n t r z +
          ((n - Rsum) / z + Rsum / (z + t)) =
        β * laguerreLadderA t R z * laguerreLadderA t Rprev z := by
      rw [← add_assoc]
      exact h z hz hzt
    rw [hB, hv, hc, hA, hA] at hzEq
    field_simp [hd] at hzEq
    dsimp only [F]
    linear_combination hzEq
  have h1 := hF t ht.ne' (by linarith)
  have h2 := hF (2 * t) (by linarith) (by linarith)
  have h3 := hF (3 * t) (by linarith) (by linarith)
  have h0 : F 0 = 0 := by
    have hInterp : F 0 = 3 * F t - 3 * F (2 * t) + F (3 * t) := by
      dsimp [F, a, b, v, c]
      ring
    rw [hInterp, h1, h2, h3]
    ring
  have hneg : F (-t) = 0 := by
    have hInterp : F (-t) = 6 * F t - 8 * F (2 * t) + 3 * F (3 * t) := by
      dsimp [F, a, b, v, c]
      ring
    rw [hInterp, h1, h2, h3]
    ring
  have hCoeff : F t - 2 * F (2 * t) + F (3 * t) =
      2 * t ^ 2 * (n * (n + α + tilt) - β - t * r - t * Rsum) := by
    dsimp [F, a, b, v, c]
    ring
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero _ ht.ne'
  constructor
  · have h0Eq : t ^ 2 * ((n + r) * (n + r + α) - β * (1 - R) * (1 - Rprev)) = 0 := by
      calc
        _ = F 0 := by dsimp [F, a, b, v, c]; ring
        _ = _ := h0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0Eq).resolve_left ht2)).symm
  constructor
  · have hnegEq : t ^ 2 * (r * (r - tilt) - β * R * Rprev) = 0 := by
      calc
        _ = F (-t) := by dsimp [F, a, b, v, c]; ring
        _ = _ := hneg
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hnegEq).resolve_left ht2)).symm
  · have hLead : 2 * t ^ 2 * (n * (n + α + tilt) - β - t * r - t * Rsum) = 0 := by
      rw [← hCoeff, h1, h2, h3]
      ring
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hLead).resolve_left
      (mul_ne_zero (by norm_num) ht2))).symm

/-- The denominator-free form of (246)–(248). The sum and difference of
(eta R_n) and (eta R_{n-1}) give the square in the sigma equation.
This form applies at values where either ladder residue vanishes. -/
theorem deformedLaguerre_sigma_polynomial_of_residues {n α tilt t H p q β R Rprev : ℝ}
    (hzero : β * (1 - R) * (1 - Rprev) = (n - p) * (n - p + α))
    (hshift : β * R * Rprev = p * (p + tilt))
    (hβ : β = n * (n + α + tilt) + t * p - H)
    (hβ' : β * (R - Rprev) = t * q) :
    (t * q) ^ 2 =
      (t * p - H + p * (2 * n + α + tilt) + n * tilt) ^ 2 -
        4 * p * (t * p - H + n * (n + α + tilt)) * (p + tilt) := by
  have hsum : β * (R + Rprev) = t * p - H + p * (2 * n + α + tilt) + n * tilt := by
    linear_combination -hzero + hshift + hβ
  calc
    (t * q) ^ 2 = (β * (R - Rprev)) ^ 2 := by rw [hβ']
    _ = (β * (R + Rprev)) ^ 2 - 4 * β * (β * R * Rprev) := by ring
    _ = _ := by rw [hsum, hshift, hβ]; ring

/-- The differential elimination for Proposition 2.3. The local hypotheses
are (S₂′), the log-norm sum (238), (242), and the evolutions (239), (245).
The latter follows by differentiating the subleading coefficient as in
(241), (243). All hypotheses refer to the supplied functions in a neighborhood
of the positive deformation parameter. -/
theorem deformedLaguerre_sigma_of_ladder (N : ℕ) (α tilt : ℝ) {t : ℝ} (ht : 0 < t)
    (r β R Rprev Rsum : ℝ → ℝ)
    (hsumRule : ∀ᶠ u in 𝓝 t,
      DeformedLaguerreLadderSumRule (N : ℝ) α tilt u (r u) (β u) (R u) (Rprev u) (Rsum u))
    (hlogNorm : ∀ᶠ u in 𝓝 t, deformedLaguerreSigma N α tilt u = u * Rsum u)
    (hH' : ∀ᶠ u in 𝓝 t, HasDerivAt (deformedLaguerreSigma N α tilt) (-r u) u)
    (hH'' : DifferentiableAt ℝ (deriv (deformedLaguerreSigma N α tilt)) t)
    (hβ' : HasDerivAt β (β t * (R t - Rprev t)) t) :
    let H := deformedLaguerreSigma N α tilt
    let p := deriv H t
    let u := t * p - H t
    (t * deriv (deriv H) t) ^ 2 =
      (u + p * (2 * (N : ℝ) + α + tilt) + (N : ℝ) * tilt) ^ 2 -
        4 * p * (u + (N : ℝ) * ((N : ℝ) + α + tilt)) * (p + tilt) := by
  let H := deformedLaguerreSigma N α tilt
  let K : ℝ := (N : ℝ) * ((N : ℝ) + α + tilt)
  have hp : ∀ᶠ u in 𝓝 t, deriv H u = -r u := hH'.mono fun _ hu => hu.deriv
  have hβ : β =ᶠ[𝓝 t] fun u => K + u * deriv H u - H u := by
    filter_upwards [hsumRule, hlogNorm, hp, eventually_gt_nhds ht] with u hsum hlog hu hu0
    obtain ⟨_, _, heq⟩ := laguerreLadder_residues hu0 hsum
    dsimp only [K] at *
    change H u = u * Rsum u at hlog
    rw [hu, hlog]
    linarith
  have hHd : HasDerivAt H (deriv H t) t := by
    have h := hH'.self_of_nhds
    simpa only [hp.self_of_nhds] using h
  have hD : HasDerivAt (fun u => K + u * deriv H u - H u)
      (t * deriv (deriv H) t) t := by
    have h2 : HasDerivAt (deriv H) (deriv (deriv H) t) t := hH''.hasDerivAt
    convert ((hasDerivAt_const t K).add ((hasDerivAt_id t).mul h2)).sub hHd using 1
    · rfl
    · simp only [one_mul, zero_add, id_eq]
      ring
  have hdiff := hβ'.unique (hD.congr_of_eventuallyEq hβ)
  obtain ⟨hz, hs, _⟩ := laguerreLadder_residues ht hsumRule.self_of_nhds
  have hr : r t = -(deriv H t) := by linarith [hp.self_of_nhds]
  have hshift : β t * R t * Rprev t = deriv H t * (deriv H t + tilt) := by
    rw [hs, hr]
    ring
  exact deformedLaguerre_sigma_polynomial_of_residues
    (by simpa only [hr, sub_eq_add_neg] using hz)
    hshift
    hβ.self_of_nhds hdiff

/-- The weight (w(y;t,\alpha)) in (48), with the tilt as a separate parameter. -/
def deformedLaguerreWeight (α tilt t y : ℝ) : ℝ :=
  (y + t) ^ tilt * y ^ α * Real.exp (-y)

theorem deformedLaguerreWeight_pos (α tilt : ℝ) {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    0 < deformedLaguerreWeight α tilt t y := by
  unfold deformedLaguerreWeight
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (add_pos hy ht) _)
    (Real.rpow_pos_of_pos hy _)) (Real.exp_pos _)

theorem integrableOn_deformedLaguerreWeight_monomial (k : ℕ) {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) :
    IntegrableOn (fun y => y ^ k * deformedLaguerreWeight α tilt t y) (Ioi 0) := by
  let a : ℂ := (tilt : ℂ) + 1
  let b : ℂ := (α : ℂ) + (k : ℂ) + 1
  have hb : 0 < b.re := by
    simp only [b, Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hI := winnLaguerreEntry_integrableOn a hb (half_pos ht)
  apply hI.re.congr_fun _ measurableSet_Ioi
  intro y hy
  have hprod : (y : ℂ) + 2 * ((t / 2 : ℝ) : ℂ) = ((y + t : ℝ) : ℂ) := by
    push_cast
    ring
  have hy' : 0 < y := hy
  simp only [a, b, add_sub_cancel_right, hprod, ← Complex.ofReal_natCast,
    ← Complex.ofReal_add, ← Complex.ofReal_cpow (add_pos hy' ht).le,
    ← Complex.ofReal_cpow hy'.le, Real.rpow_add hy', Real.rpow_natCast,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    RCLike.re_to_complex, Complex.ofReal_re, deformedLaguerreWeight]
  ring

/-- The polynomial pairing for the monic orthogonal polynomials of (48). -/
def deformedLaguerrePairing (α tilt t : ℝ) (P Q : ℝ[X]) : ℝ :=
  ∫ y in Ioi (0 : ℝ), P.eval y * Q.eval y * deformedLaguerreWeight α tilt t y

theorem integrableOn_deformedLaguerrePairing {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (P Q : ℝ[X]) :
    IntegrableOn (fun y => P.eval y * Q.eval y * deformedLaguerreWeight α tilt t y) (Ioi 0) := by
  have he (y : ℝ) : P.eval y * Q.eval y * deformedLaguerreWeight α tilt t y =
      ∑ i ∈ Finset.range ((P * Q).natDegree + 1),
        (P * Q).coeff i * (y ^ i * deformedLaguerreWeight α tilt t y) := by
    rw [← Polynomial.eval_mul, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ =>
    (integrableOn_deformedLaguerreWeight_monomial i hα ht).const_mul ((P * Q).coeff i)

private theorem deformedLaguerrePairing_self_nonneg {α tilt t : ℝ} (ht : 0 < t) (P : ℝ[X]) :
    0 ≤ deformedLaguerrePairing α tilt t P P := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  exact mul_nonneg (mul_self_nonneg _) (deformedLaguerreWeight_pos α tilt ht hy).le

private theorem deformedLaguerrePairing_self_pos {α tilt t : ℝ} (hα : -1 < α)
    (ht : 0 < t) {P : ℝ[X]} (hP : P ≠ 0) :
    0 < deformedLaguerrePairing α tilt t P P := by
  let f (y : ℝ) := P.eval y * P.eval y * deformedLaguerreWeight α tilt t y
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    exact mul_nonneg (mul_self_nonneg _) (deformedLaguerreWeight_pos α tilt ht hy).le
  change 0 < ∫ y in Ioi (0 : ℝ), f y
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    (integrableOn_deformedLaguerrePairing hα ht P P)]
  let U := {y : ℝ | P.eval y ≠ 0} ∩ Ioi 0
  have hU : IsOpen U := (isOpen_ne_fun P.continuous continuous_const).inter isOpen_Ioi
  have hUn : U.Nonempty := by
    by_contra h
    apply (Set.Ioi_infinite (0 : ℝ)).not_finite
    refine (Polynomial.finite_setOfPred_isRoot hP).subset ?_
    intro y hy
    by_contra hroot
    exact h ⟨y, hroot, hy⟩
  have hsub : U ⊆ Function.support f ∩ Ioi 0 := by
    intro y hy
    exact ⟨mul_ne_zero (mul_ne_zero hy.1 hy.1)
      (deformedLaguerreWeight_pos α tilt ht hy.2).ne', hy.2⟩
  exact (hU.measure_pos volume hUn).trans_le (measure_mono hsub)

@[instance_reducible]
private def deformedLaguerrePolynomialCore {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) : InnerProductSpace.Core ℝ ℝ[X] where
  inner := deformedLaguerrePairing α tilt t
  conj_inner_symm P Q := by
    change deformedLaguerrePairing α tilt t Q P = deformedLaguerrePairing α tilt t P Q
    simp only [deformedLaguerrePairing, mul_comm (Q.eval _) (P.eval _)]
  re_inner_nonneg P := deformedLaguerrePairing_self_nonneg ht P
  add_left P Q R := by
    simp only [deformedLaguerrePairing, Polynomial.eval_add, add_mul]
    exact integral_add (integrableOn_deformedLaguerrePairing hα ht P R)
      (integrableOn_deformedLaguerrePairing hα ht Q R)
  smul_left P Q c := by
    change deformedLaguerrePairing α tilt t (c • P) Q = c * deformedLaguerrePairing α tilt t P Q
    simp only [deformedLaguerrePairing, Polynomial.eval_smul, smul_eq_mul, mul_assoc,
      integral_const_mul]
  definite P hP := by
    by_contra hp
    exact (deformedLaguerrePairing_self_pos hα ht hp).ne' hP

/-- The actual orthogonal polynomials used in Chen–McKay (221)–(222),
obtained by Gram–Schmidt on the monomials in their weight. -/
def deformedLaguerrePolynomial {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) (n : ℕ) :
    ℝ[X] := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := deformedLaguerrePolynomialCore (tilt := tilt) hα ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  exact InnerProductSpace.gramSchmidt ℝ (fun i : ℕ => X ^ i) n

set_option maxHeartbeats 600000 in
theorem deformedLaguerrePolynomial_monic_natDegree {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (n : ℕ) :
    (deformedLaguerrePolynomial (tilt := tilt) hα ht n).Monic ∧
      (deformedLaguerrePolynomial (tilt := tilt) hα ht n).natDegree = n := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := deformedLaguerrePolynomialCore (tilt := tilt) hα ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  let f (j : ℕ) : ℝ[X] := X ^ j
  let P := InnerProductSpace.gramSchmidt ℝ f
  change (P n).Monic ∧ (P n).natDegree = n
  have hle (i : ℕ) : (P i).natDegree ≤ i := by
    have hspan : Submodule.span ℝ (f '' Set.Iic i) ≤ Polynomial.degreeLE ℝ i := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change f j ∈ Polynomial.degreeLE ℝ i
      apply Polynomial.mem_degreeLE.mpr
      rw [show f j = X ^ j from rfl, Polynomial.degree_X_pow]
      exact_mod_cast (show j ≤ i from hj)
    have hmem : P i ∈ Submodule.span ℝ (f '' Set.Iic i) :=
      InnerProductSpace.gramSchmidt_mem_span ℝ f (show i ≤ i from le_rfl)
    exact natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (hspan hmem))
  have hc : (P n).coeff n = 1 := by
    have he := congrArg (fun p : ℝ[X] => p.coeff n)
      (InnerProductSpace.gramSchmidt_def'' ℝ f n)
    change (X ^ n : ℝ[X]).coeff n =
      (P n + ∑ j ∈ Finset.Iio n, (inner ℝ (P j) (f n) / ‖P j‖ ^ 2) • P j).coeff n at he
    rw [coeff_X_pow_self, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero (fun j hj => by
        rw [Polynomial.coeff_smul, coeff_eq_zero_of_natDegree_lt
          ((hle j).trans_lt (Finset.mem_Iio.mp hj)), smul_zero]), add_zero] at he
    exact he.symm
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n (hle n) hc,
    natDegree_eq_of_le_of_coeff_ne_zero (hle n) (hc ▸ one_ne_zero)⟩

theorem deformedLaguerrePolynomial_orthogonal {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t)
    {i j : ℕ} (hij : i ≠ j) :
    deformedLaguerrePairing α tilt t (deformedLaguerrePolynomial (tilt := tilt) hα ht i)
      (deformedLaguerrePolynomial (tilt := tilt) hα ht j) = 0 := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := deformedLaguerrePolynomialCore (tilt := tilt) hα ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  exact InnerProductSpace.gramSchmidt_orthogonal ℝ (fun k : ℕ => (X : ℝ[X]) ^ k) hij

/-- The positive squared norm (h_n) of the deformed monic polynomial. -/
def deformedLaguerreNorm {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) (n : ℕ) : ℝ :=
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht n
  deformedLaguerrePairing α tilt t P P

theorem deformedLaguerreNorm_pos {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) (n : ℕ) :
    0 < deformedLaguerreNorm (tilt := tilt) hα ht n :=
  deformedLaguerrePairing_self_pos hα ht
    (deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα ht n).1.ne_zero

/-- A monic degree-graded basis gives the same Gram determinant as the monomials.
The basis may be frozen at one value of the deformation while the weight varies. -/
theorem deformedLaguerreHankel_eq_det_pairing (N : ℕ) {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (P : Fin N → ℝ[X])
    (hdegree : ∀ i, (P i).natDegree = i.val) (hmonic : ∀ i, (P i).Monic) :
    deformedLaguerreHankel N α tilt t =
      (Matrix.of (fun i j => deformedLaguerrePairing α tilt t (P i) (P j))).det := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := deformedLaguerrePolynomialCore (tilt := tilt) hα ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  let f (i : Fin N) : ℝ[X] := X ^ i.val
  let W : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j => (P j).coeff i.val)
  let H := Matrix.gram ℝ f
  have hH : H.det = deformedLaguerreHankel N α tilt t := by
    unfold deformedLaguerreHankel
    congr 1
    ext i j
    change deformedLaguerrePairing α tilt t (X ^ i.val) (X ^ j.val) = _
    simp only [deformedLaguerrePairing, deformedLaguerreWeight, Polynomial.eval_pow,
      Polynomial.eval_X, Matrix.of_apply, pow_add, mul_assoc]
  have hW : W.det = 1 := Matrix.det_matrixOfPolynomials P hdegree hmonic
  have hP (j : Fin N) : (∑ i, W i j • f i) = P j := by
    change (∑ i : Fin N, (P j).coeff i.val • X ^ i.val) = P j
    have h := (P j).as_sum_range_C_mul_X_pow' (hdegree j ▸ j.isLt)
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa only [Polynomial.smul_eq_C_mul] using h.symm
  have hG : W.transpose * H * W = Matrix.of (fun i j =>
      deformedLaguerrePairing α tilt t (P i) (P j)) := by
    ext i j
    have he : (W.transpose * H * W) i j =
        dotProduct (star (fun k => W k i)) (H.mulVec (fun k => W k j)) := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Pi.star_apply, star_trivial]
    rw [he]
    change dotProduct (star (fun k => W k i)) ((Matrix.gram ℝ f).mulVec (fun k => W k j)) = _
    rw [Matrix.star_dotProduct_gram_mulVec, hP, hP]
    rfl
  have he := congrArg Matrix.det hG
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hW, one_mul, mul_one, hH] at he
  exact he

/-- The determinant in (46) as the product of monic norms, used in
Chen–McKay (242). -/
theorem deformedLaguerreHankel_eq_prod_norm (N : ℕ) {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) :
    deformedLaguerreHankel N α tilt t =
      ∏ i : Fin N, deformedLaguerreNorm (tilt := tilt) hα ht i.val := by
  let P (i : Fin N) := deformedLaguerrePolynomial (tilt := tilt) hα ht i.val
  let d (i : Fin N) := deformedLaguerreNorm (tilt := tilt) hα ht i.val
  rw [deformedLaguerreHankel_eq_det_pairing N hα ht P
    (fun i => (deformedLaguerrePolynomial_monic_natDegree hα ht i.val).2)
    (fun i => (deformedLaguerrePolynomial_monic_natDegree hα ht i.val).1)]
  have hG : Matrix.of (fun i j : Fin N => deformedLaguerrePairing α tilt t (P i) (P j)) =
      Matrix.diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      rfl
    · rw [Matrix.diagonal_apply_ne _ h]
      exact deformedLaguerrePolynomial_orthogonal hα ht (Fin.val_injective.ne h)
  rw [hG, Matrix.det_diagonal]

/-- Positivity (51), for every real base parameter above (-1). -/
theorem deformedLaguerreHankel_pos (N : ℕ) {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    0 < deformedLaguerreHankel N α tilt t := by
  rw [deformedLaguerreHankel_eq_prod_norm N hα ht]
  exact Finset.prod_pos (fun i _ => deformedLaguerreNorm_pos hα ht i.val)

/-- A deformed monic orthogonal polynomial pairs to zero with every strictly
lower-degree polynomial in its weight. -/
theorem deformedLaguerrePolynomial_orthogonal_of_degree_lt {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (n : ℕ) (Q : ℝ[X]) (hdegree : Q.degree < (n : WithBot ℕ)) :
    deformedLaguerrePairing α tilt t (deformedLaguerrePolynomial (tilt := tilt) hα ht n) Q = 0 := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := deformedLaguerrePolynomialCore (tilt := tilt) hα ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
  have hm (j : ℕ) : (P j).Monic := (deformedLaguerrePolynomial_monic_natDegree hα ht j).1
  have hd (j : ℕ) : (P j).degree = (j : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (hm j).ne_zero,
      (deformedLaguerrePolynomial_monic_natDegree hα ht j).2]
  let S : Polynomial.Sequence ℝ := ⟨P, hd⟩
  have hs : Submodule.span ℝ (P '' Set.Iio n) ≤ (Submodule.span ℝ {P n}).orthogonal := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (deformedLaguerrePolynomial_orthogonal hα ht (show j < n from hj).ne')
  have hQ : Q ∈ Submodule.span ℝ (P '' Set.Iio n) := by
    have hSpan : Submodule.span ℝ (P '' Set.Iio n) = Polynomial.degreeLT ℝ n :=
      Polynomial.Sequence.span_degreeLT S (fun j _ => (hm j).symm ▸ isUnit_one)
    rw [hSpan]
    exact Polynomial.mem_degreeLT.mpr hdegree
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hQ)

theorem deformedLaguerrePolynomial_orthogonal_of_natDegree_lt {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (n : ℕ) (Q : ℝ[X]) (hdegree : Q.natDegree < n) :
    deformedLaguerrePairing α tilt t (deformedLaguerrePolynomial (tilt := tilt) hα ht n) Q = 0 :=
  deformedLaguerrePolynomial_orthogonal_of_degree_lt hα ht n Q
    (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hdegree))

/-- The monic Gram–Schmidt relation with coefficients given by the actual
weighted pairing and positive squared norms. -/
theorem deformedLaguerrePolynomial_gramSchmidt {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (n : ℕ) :
    let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
    let h := deformedLaguerreNorm (tilt := tilt) hα ht
    P n = X ^ n - ∑ j ∈ Finset.range n,
      (deformedLaguerrePairing α tilt t (P j) (X ^ n) / h j) • P j := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := deformedLaguerrePolynomialCore (tilt := tilt) hα ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
  let h := deformedLaguerreNorm (tilt := tilt) hα ht
  have hn (j : ℕ) : ‖P j‖ ^ 2 = h j := (real_inner_self_eq_norm_sq (P j)).symm
  have hGS := InnerProductSpace.gramSchmidt_def'' ℝ (fun j : ℕ => (X : ℝ[X]) ^ j) n
  change (X : ℝ[X]) ^ n = P n + ∑ j ∈ Finset.Iio n,
      (deformedLaguerrePairing α tilt t (P j) (X ^ n) / ‖P j‖ ^ 2) • P j at hGS
  simp_rw [hn, Nat.Iio_eq_range] at hGS
  exact eq_sub_of_add_eq hGS.symm


/-- The diagonal recurrence coefficient of the deformed monic polynomials. -/
def deformedLaguerreRecurrenceAlpha {α tilt t : ℝ} (hα : -1 < α) (ht : 0 < t) (n : ℕ) : ℝ :=
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht n
  deformedLaguerrePairing α tilt t (X * P) P /
    deformedLaguerreNorm (tilt := tilt) hα ht n

set_option maxHeartbeats 1200000 in
/-- The three-term recurrence of the deformed polynomials and the norm ratio
for its subdiagonal coefficient, as used in Chen–McKay (63) and Appendix C. -/
theorem deformedLaguerrePolynomial_recurrence {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (n : ℕ) :
    let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
    let h := deformedLaguerreNorm (tilt := tilt) hα ht
    let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα ht
    X * P (n + 1) = P (n + 2) + a (n + 1) • P (n + 1) + (h (n + 1) / h n) • P n := by
  letI : InnerProductSpace.Core ℝ ℝ[X] := deformedLaguerrePolynomialCore (tilt := tilt) hα ht
  letI : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ ℝ[X] :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
  let h := deformedLaguerreNorm (tilt := tilt) hα ht
  let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα ht
  let b := h (n + 1) / h n
  let Q := X * P (n + 1) - P (n + 2) - a (n + 1) • P (n + 1) - b • P n
  have hm (j : ℕ) : (P j).Monic :=
    (deformedLaguerrePolynomial_monic_natDegree hα ht j).1
  have hd (j : ℕ) : (P j).degree = (j : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (hm j).ne_zero,
      (deformedLaguerrePolynomial_monic_natDegree hα ht j).2]
  have hdegX (j : ℕ) : (X * P j).degree = ((j + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_mul, Polynomial.degree_X, hd]
    norm_cast
    omega
  have hdegSub (j : ℕ) : (X * P j - P (j + 1)).degree < ((j + 1 : ℕ) : WithBot ℕ) := by
    have hmonic : (X * P j).Monic := Polynomial.monic_X.mul (hm j)
    rw [← hdegX j]
    exact Polynomial.degree_sub_lt_left ((hdegX j).trans (hd (j + 1)).symm) hmonic.ne_zero
      (hmonic.trans (hm (j + 1)).symm)
  have hdegreeQ : Q.degree < ((n + 2 : ℕ) : WithBot ℕ) := by
    dsimp only [Q]
    apply (Polynomial.degree_sub_le _ _).trans_lt
    refine max_lt_iff.mpr ⟨(Polynomial.degree_sub_le _ _).trans_lt ?_, ?_⟩
    · refine max_lt_iff.mpr ⟨hdegSub (n + 1), ?_⟩
      exact (Polynomial.degree_smul_le _ _).trans_lt (by rw [hd]; exact_mod_cast Nat.lt_succ_self (n + 1))
    · exact (Polynomial.degree_smul_le _ _).trans_lt (by rw [hd]; exact_mod_cast (by omega : n < n + 2))
  let S : Polynomial.Sequence ℝ := ⟨P, hd⟩
  have hspan (m : ℕ) : Submodule.span ℝ (P '' Set.Iio m) = Polynomial.degreeLT ℝ m :=
    Polynomial.Sequence.span_degreeLT S (fun j _ => (hm j).symm ▸ isUnit_one)
  have hOrth (i j : ℕ) (hij : i ≠ j) : inner ℝ (P i) (P j) = 0 :=
    deformedLaguerrePolynomial_orthogonal hα ht hij
  have hLower (m : ℕ) (q : ℝ[X]) (hdeg : q.degree < (m : WithBot ℕ)) : inner ℝ (P m) q = 0 :=
    deformedLaguerrePolynomial_orthogonal_of_degree_lt hα ht m q hdeg
  have hTransfer (p q : ℝ[X]) : inner ℝ (X * p) q = inner ℝ p (X * q) := by
    change deformedLaguerrePairing α tilt t (X * p) q =
      deformedLaguerrePairing α tilt t p (X * q)
    unfold deformedLaguerrePairing
    apply integral_congr_ae
    filter_upwards with y
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have hNorm (j : ℕ) : inner ℝ (P j) (P j) = h j := rfl
  have hNorm0 (j : ℕ) : h j ≠ 0 := (deformedLaguerreNorm_pos hα ht j).ne'
  have hpair (j : ℕ) (hj : j < n + 2) : inner ℝ Q (P j) = 0 := by
    dsimp only [Q]
    rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, hOrth _ _ hj.ne']
    by_cases hj1 : j = n + 1
    · subst j
      rw [hNorm, hOrth _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))]
      have ha : a (n + 1) = inner ℝ (X * P (n + 1)) (P (n + 1)) / h (n + 1) := rfl
      rw [ha, div_mul_cancel₀ _ (hNorm0 _)]
      ring
    by_cases hj0 : j = n
    · subst j
      rw [hTransfer, hOrth _ _ (Nat.ne_of_gt (Nat.lt_succ_self n)), hNorm]
      have he := hLower (n + 1) (X * P n - P (n + 1)) (hdegSub n)
      rw [inner_sub_right, hNorm] at he
      rw [sub_eq_zero.mp he]
      dsimp only [b]
      rw [div_mul_cancel₀ _ (hNorm0 _)]
      ring
    have hlt : j + 1 < n + 1 := by omega
    rw [hTransfer, hLower (n + 1) (X * P j) (by rw [hdegX]; exact_mod_cast hlt),
      hOrth _ _ (Ne.symm hj1), hOrth _ _ (Ne.symm hj0)]
    ring
  have hQmem : Q ∈ Submodule.span ℝ (P '' Set.Iio (n + 2)) := by
    rw [hspan]
    exact Polynomial.mem_degreeLT.mpr hdegreeQ
  have hQorth : Submodule.span ℝ (P '' Set.Iio (n + 2)) ≤ (Submodule.span ℝ {Q}).orthogonal := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (hpair j (show j < n + 2 from hj))
  have hQ0 : Q = 0 := inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hQorth hQmem))
  change X * P (n + 1) = P (n + 2) + a (n + 1) • P (n + 1) + b • P n
  simpa only [Q, sub_sub, sub_eq_zero, add_assoc] using hQ0


/-- The supplementary conditions (S₁) and (S₂) telescope to the sum rule
(S₂′) at a fixed spectral point. This algebra also applies to the
singularly deformed weight in Proposition 3.2. -/
theorem orthogonalLadder_sumRule (A B a β : ℕ → ℝ) (z V : ℝ)
    (hB0 : B 0 = 0) (hβ0 : β 0 = 0)
    (h₁ : ∀ n, B (n + 1) + B n = (z - a n) * A n - V)
    (h₂ : ∀ n, 1 + (z - a n) * (B (n + 1) - B n) =
      β (n + 1) * A (n + 1) - β n * A (n - 1)) (n : ℕ) :
    B n ^ 2 + V * B n + ∑ j ∈ Finset.range n, A j = β n * A n * A (n - 1) := by
  induction n with
  | zero => simp [hB0, hβ0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.succ_sub_one]
    linear_combination ih + A n * h₂ n + (B (n + 1) - B n) * h₁ n

/-- The spatial logarithmic derivative of (48), the potential derivative in
Chen–McKay Appendix C before (219). -/
theorem deformedLaguerreWeight_hasDerivAt {α tilt t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (deformedLaguerreWeight α tilt t)
      (-laguerrePotentialDeriv α tilt t y * deformedLaguerreWeight α tilt t y) y := by
  have hpos := add_pos hy ht
  have hTilt := ((hasDerivAt_id y).add_const t).rpow_const (p := tilt) (Or.inl hpos.ne')
  have hBase := Real.hasDerivAt_rpow_const (p := α) (Or.inl hy.ne')
  have hE := (hasDerivAt_id y).neg.exp
  convert (hTilt.mul hBase).mul hE using 1
  · rfl
  · simp only [laguerrePotentialDeriv, deformedLaguerreWeight, id_eq,
      Pi.neg_apply, Pi.mul_apply, Real.rpow_sub_one hpos.ne', Real.rpow_sub_one hy.ne',
      one_mul]
    ring

/-- The rational difference quotient in the ladder integrals. -/
theorem deformedLaguerrePotential_difference_quotient {α tilt t z y : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hz : z ≠ 0) (hzt : z + t ≠ 0) (hzy : z ≠ y) :
    (laguerrePotentialDeriv α tilt t z - laguerrePotentialDeriv α tilt t y) / (z - y) =
      α / (z * y) + tilt / ((z + t) * (y + t)) := by
  have hy0 := hy.ne'
  have hyt := (add_pos hy ht).ne'
  have hzmy := sub_ne_zero.mpr hzy
  unfold laguerrePotentialDeriv
  field_simp
  ring


/-- The off-diagonal Christoffel–Darboux identity for the deformed weight.
The three-term recurrence makes the weighted kernel sum telescope. -/
theorem deformedLaguerre_christoffelDarboux {α tilt t : ℝ}
    (hα : -1 < α) (ht : 0 < t) (n : ℕ) (x y : ℝ) :
    let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
    let h := deformedLaguerreNorm (tilt := tilt) hα ht
    (x - y) * (∑ j ∈ Finset.range (n + 1), (P j).eval x * (P j).eval y / h j) =
      ((P (n + 1)).eval x * (P n).eval y -
        (P n).eval x * (P (n + 1)).eval y) / h n := by
  let P := deformedLaguerrePolynomial (tilt := tilt) hα ht
  let h := deformedLaguerreNorm (tilt := tilt) hα ht
  let a := deformedLaguerreRecurrenceAlpha (tilt := tilt) hα ht
  change (x - y) * (∑ j ∈ Finset.range (n + 1), (P j).eval x * (P j).eval y / h j) =
    ((P (n + 1)).eval x * (P n).eval y - (P n).eval x * (P (n + 1)).eval y) / h n
  have hNorm (j : ℕ) : h j ≠ 0 := (deformedLaguerreNorm_pos hα ht j).ne'
  have hP0 : P 0 = 1 := by
    obtain ⟨hm, hd⟩ := deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα ht 0
    exact Polynomial.eq_one_of_monic_natDegree_zero hm hd
  have hP1 : P 1 = X + C ((P 1).coeff 0) := by
    obtain ⟨hm, hd⟩ := deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα ht 1
    exact hm.eq_X_add_C hd
  have hP1eval (z : ℝ) : (P 1).eval z = z + (P 1).coeff 0 := by
    calc
      _ = (X + C ((P 1).coeff 0)).eval z := congrArg (fun p : ℝ[X] => p.eval z) hP1
      _ = _ := by simp
  have hRec (j : ℕ) (z : ℝ) :
      (P (j + 2)).eval z = z * (P (j + 1)).eval z -
        a (j + 1) * (P (j + 1)).eval z - (h (j + 1) / h j) * (P j).eval z := by
    have he : X * P (j + 1) =
        P (j + 2) + a (j + 1) • P (j + 1) + (h (j + 1) / h j) • P j :=
      deformedLaguerrePolynomial_recurrence hα ht j
    have hEval := congrArg (fun p : ℝ[X] => p.eval z) he
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_smul, smul_eq_mul] at hEval
    linarith
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, hP0, Polynomial.eval_one, one_mul, mul_one]
    rw [hP1eval x, hP1eval y]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    change _ = ((P (n + 2)).eval x * (P (n + 1)).eval y -
      (P (n + 1)).eval x * (P (n + 2)).eval y) / h (n + 1)
    rw [hRec n x, hRec n y]
    field_simp [hNorm n, hNorm (n + 1)]
    ring


private theorem tendsto_polynomial_mul_exp_third (P : ℝ[X]) :
    Tendsto (fun x : ℝ => P.eval x * Real.exp (-(1 / 3 : ℝ) * x)) atTop (𝓝 0) := by
  let Q := P.comp (C 3 * X)
  have hshift : Tendsto (fun x : ℝ => (1 / 3 : ℝ) * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h := (Q.tendsto_div_exp_atTop).comp hshift
  simpa only [Q, Function.comp_def, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc, one_div, show 3 * (3 : ℝ)⁻¹ = 1 by norm_num,
    one_mul, div_eq_mul_inv, ← Real.exp_neg, neg_mul] using h

private theorem tendsto_shift_pow_mul_exp_third (tilt t : ℝ) :
    Tendsto (fun x : ℝ => (x + t) ^ tilt * Real.exp (-(1 / 3 : ℝ) * x)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun x : ℝ => x + t) atTop atTop :=
    tendsto_atTop_add_const_right atTop t tendsto_id
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero tilt (1 / 3)
    (by norm_num : (0 : ℝ) < 1 / 3)).comp hshift).const_mul (Real.exp (1 / 3 * t))
  have heq : (fun x : ℝ => Real.exp (1 / 3 * t) *
      ((x + t) ^ tilt * Real.exp (-(1 / 3 : ℝ) * (x + t)))) =
      (fun x : ℝ => (x + t) ^ tilt * Real.exp (-(1 / 3 : ℝ) * x)) := by
    funext x
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  simpa only [Function.comp_def, heq, mul_zero] using h

private theorem tendsto_deformedLaguerre_polynomialWeight (α tilt t : ℝ) (P Q : ℝ[X]) :
    Tendsto (fun x : ℝ => P.eval x * Q.eval x * deformedLaguerreWeight α tilt t x)
      atTop (𝓝 0) := by
  have ht := tendsto_polynomial_mul_exp_third (P * Q)
  have hs := tendsto_shift_pow_mul_exp_third tilt t
  have hb := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α (1 / 3)
    (by norm_num : (0 : ℝ) < 1 / 3)
  have hf := ht.mul (hs.mul hb)
  have heq : (fun x : ℝ => ((P * Q).eval x * Real.exp (-(1 / 3 : ℝ) * x)) *
      (((x + t) ^ tilt * Real.exp (-(1 / 3 : ℝ) * x)) *
        (x ^ α * Real.exp (-(1 / 3 : ℝ) * x)))) =
      (fun x : ℝ => P.eval x * Q.eval x * deformedLaguerreWeight α tilt t x) := by
    funext x
    simp only [deformedLaguerreWeight, Polynomial.eval_mul]
    have hexp : Real.exp (-(1 / 3 : ℝ) * x) *
        (Real.exp (-(1 / 3 : ℝ) * x) * Real.exp (-(1 / 3 : ℝ) * x)) =
        Real.exp (-x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← hexp]
    ring
  simpa only [heq, zero_mul] using hf

/-- The integration-by-parts relation that fixes the (1/z) coefficient
of the ladder expressions (219)–(220). Positive (alpha) is used at 0. -/
theorem deformedLaguerrePairing_spatial_deriv {α tilt t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (P Q : ℝ[X]) :
    deformedLaguerrePairing α tilt t P.derivative Q +
      deformedLaguerrePairing α tilt t P Q.derivative =
    deformedLaguerrePairing α tilt t P Q -
      α * deformedLaguerrePairing (α - 1) tilt t P Q -
      tilt * deformedLaguerrePairing α (tilt - 1) t P Q := by
  let F (x : ℝ) := P.eval x * Q.eval x * deformedLaguerreWeight α tilt t x
  let D₁ (x : ℝ) := P.derivative.eval x * Q.eval x * deformedLaguerreWeight α tilt t x
  let D₂ (x : ℝ) := P.eval x * Q.derivative.eval x * deformedLaguerreWeight α tilt t x
  let Dα (x : ℝ) := P.eval x * Q.eval x * deformedLaguerreWeight (α - 1) tilt t x
  let Dtilt (x : ℝ) := P.eval x * Q.eval x * deformedLaguerreWeight α (tilt - 1) t x
  let D (x : ℝ) := D₁ x + D₂ x - F x + α * Dα x + tilt * Dtilt x
  have hα0 : -1 < α := by linarith
  have hα1 : -1 < α - 1 := by linarith
  have hiF : IntegrableOn F (Ioi 0) := integrableOn_deformedLaguerrePairing hα0 ht P Q
  have hi₁ : IntegrableOn D₁ (Ioi 0) := integrableOn_deformedLaguerrePairing hα0 ht P.derivative Q
  have hi₂ : IntegrableOn D₂ (Ioi 0) := integrableOn_deformedLaguerrePairing hα0 ht P Q.derivative
  have hiα : IntegrableOn (fun x => α * Dα x) (Ioi 0) :=
    (integrableOn_deformedLaguerrePairing hα1 ht P Q).const_mul α
  have hitilt : IntegrableOn (fun x => tilt * Dtilt x) (Ioi 0) :=
    (integrableOn_deformedLaguerrePairing hα0 ht P Q).const_mul tilt
  have hiD : IntegrableOn D (Ioi 0) :=
    ((((hi₁.add hi₂).sub hiF).add hiα).add hitilt)
  have hAt0 : ContinuousAt F 0 := by
    have hs : ContinuousAt (fun x : ℝ => (x + t) ^ tilt) 0 :=
      (show ContinuousAt (fun x : ℝ => x + t) 0 by fun_prop).rpow_const
        (Or.inl (by simpa using ht.ne'))
    have hx : ContinuousAt (fun x : ℝ => x ^ α) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr hα.le)
    exact (P.continuous.continuousAt.mul Q.continuous.continuousAt).mul
      ((hs.mul hx).mul (by fun_prop))
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt F (D x) x := by
    have hx0 : x ≠ 0 := (show 0 < x from hx).ne'
    have hxt : x + t ≠ 0 := (add_pos hx ht).ne'
    convert ((P.hasDerivAt x).mul (Q.hasDerivAt x)).mul (deformedLaguerreWeight_hasDerivAt ht hx) using 1
    simp only [D, D₁, D₂, F, Dα, Dtilt, deformedLaguerreWeight, laguerrePotentialDeriv,
      Pi.mul_apply, Real.rpow_sub_one hx0, Real.rpow_sub_one hxt]
    ring
  have h0 : F 0 = 0 := by
    simp [F, deformedLaguerreWeight, Real.zero_rpow hα.ne']
  have hIntegral := integral_Ioi_of_hasDerivAt_of_tendsto hAt0.continuousWithinAt hd hiD
    (tendsto_deformedLaguerre_polynomialWeight α tilt t P Q)
  have hsum : (∫ x in Ioi (0 : ℝ), D₁ x + D₂ x) =
      (∫ x in Ioi (0 : ℝ), D₁ x) + (∫ x in Ioi (0 : ℝ), D₂ x) := integral_add hi₁ hi₂
  have hsub : (∫ x in Ioi (0 : ℝ), D₁ x + D₂ x - F x) =
      (∫ x in Ioi (0 : ℝ), D₁ x + D₂ x) - (∫ x in Ioi (0 : ℝ), F x) :=
    integral_sub (hi₁.add hi₂) hiF
  have hAddBase : (∫ x in Ioi (0 : ℝ), D₁ x + D₂ x - F x + α * Dα x) =
      (∫ x in Ioi (0 : ℝ), D₁ x + D₂ x - F x) + (∫ x in Ioi (0 : ℝ), α * Dα x) :=
    integral_add ((hi₁.add hi₂).sub hiF) hiα
  have hAddTilt : (∫ x in Ioi (0 : ℝ), D x) =
      (∫ x in Ioi (0 : ℝ), D₁ x + D₂ x - F x + α * Dα x) +
        (∫ x in Ioi (0 : ℝ), tilt * Dtilt x) :=
    integral_add (((hi₁.add hi₂).sub hiF).add hiα) hitilt
  rw [h0, sub_zero, hAddTilt, hAddBase, hsub, hsum, integral_const_mul, integral_const_mul] at hIntegral
  change deformedLaguerrePairing α tilt t P.derivative Q +
      deformedLaguerrePairing α tilt t P Q.derivative - deformedLaguerrePairing α tilt t P Q +
      α * deformedLaguerrePairing (α - 1) tilt t P Q +
      tilt * deformedLaguerrePairing α (tilt - 1) t P Q = 0 at hIntegral
  linarith

end

end DistinguishedPainleve
