module

public import SymplecticOrthogonal.JacobiBesselLaplaceEndpoint
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Extract the coefficient of the highest allowed rank power in (77).
The only additional degree estimate from the finite hook induction is the
time degree of that coefficient. A single Jacobi choice `b = 0` suffices
to construct the limiting Bessel representation. -/

open Filter Polynomial
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- Retain the first Jacobi shape variable and set the second to zero. -/
def jacobiShapeAtZero (p : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  (MvPolynomial.finSuccEquiv ℝ 1 p).map (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)))

@[simp] theorem jacobiShapeAtZero_zero : jacobiShapeAtZero 0 = 0 := by
  simp [jacobiShapeAtZero]

private theorem eval_jacobiShapeAtZero (p : MvPolynomial (Fin 2) ℝ) (a : ℝ) :
    (jacobiShapeAtZero p).eval a = MvPolynomial.eval (fun i : Fin 2 =>
      if i.val = 0 then a else 0) p := by
  unfold jacobiShapeAtZero
  rw [← MvPolynomial.eval_eq_eval_mv_eval']
  congr 2
  refine funext fun i => Fin.cases (by simp) (fun j => ?_) i
  simp [Fin.val_succ]

private theorem natDegree_jacobiShapeAtZero (p : MvPolynomial (Fin 2) ℝ) :
    (jacobiShapeAtZero p).natDegree ≤ p.totalDegree := by
  unfold jacobiShapeAtZero
  apply Polynomial.natDegree_map_le.trans
  rw [MvPolynomial.natDegree_finSuccEquiv]
  exact MvPolynomial.degreeOf_le_totalDegree p 0

/-- In each time coefficient, take the coefficient at the indicated rank
degree, retaining its dependence on the first Jacobi shape. -/
def jacobiTopRankCoefficient (d : ℕ) (p : JacobiCoefficient) : Polynomial (Polynomial ℝ) :=
  p.sum fun j q => Polynomial.monomial j (jacobiShapeAtZero (q.coeff d))

@[simp] theorem coeff_jacobiTopRankCoefficient (d : ℕ) (p : JacobiCoefficient) (j : ℕ) :
    (jacobiTopRankCoefficient d p).coeff j = jacobiShapeAtZero ((p.coeff j).coeff d) := by
  rw [jacobiTopRankCoefficient, coeff_sum]
  simp only [Polynomial.sum_def, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · simp [notMem_support_iff.mp hj]

private theorem natDegree_jacobiTopRankCoefficient_le (d : ℕ) (p : JacobiCoefficient) :
    (jacobiTopRankCoefficient d p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

private theorem X_pow_dvd_jacobiTopRankCoefficient {d e : ℕ} {p : JacobiCoefficient}
    (h : X ^ e ∣ p) : X ^ e ∣ jacobiTopRankCoefficient d p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro j hj
  simp [h j hj]

/-- The coefficient at the specified rank degree is independent of the
second Jacobi shape parameter in every coefficient of time. -/
def JacobiRankCoefficientIndependent (d : ℕ) (p : JacobiCoefficient) : Prop :=
  ∀ (j : ℕ) (a b : ℝ),
    MvPolynomial.eval (fun i : Fin 2 => if i.val = 0 then a else b) ((p.coeff j).coeff d) =
      MvPolynomial.eval (fun i : Fin 2 => if i.val = 0 then a else 0) ((p.coeff j).coeff d)

private def jacobiRankPolynomial (p : JacobiCoefficient) (a b t : ℝ) : Polynomial ℝ :=
  p.sum fun j q => (q.map (MvPolynomial.eval (fun i : Fin 2 => if i.val = 0 then a else b))) *
    C (t ^ j)

private theorem eval_jacobiRankPolynomial (p : JacobiCoefficient) (a b t : ℝ) (N : ℕ) :
    (jacobiRankPolynomial p a b t).eval (N : ℝ) = (evalJacobiCoefficient N a b p).eval t := by
  rw [evalJacobiCoefficient, eval_map, eval₂_eq_sum, jacobiRankPolynomial]
  change Polynomial.eval₂ (RingHom.id ℝ) (N : ℝ) (p.sum _) = _
  rw [eval₂_sum]
  simp only [eval₂_id, eval_mul, eval_natCast_map, eval_C, RingHom.comp_apply, coe_evalRingHom]

private theorem coeff_jacobiRankPolynomial (p : JacobiCoefficient) (a b t : ℝ) (d : ℕ) :
    (jacobiRankPolynomial p a b t).coeff d =
      p.sum fun j q => (MvPolynomial.eval (fun i : Fin 2 => if i.val = 0 then a else b))
        (q.coeff d) * t ^ j := by
  simp only [jacobiRankPolynomial, coeff_sum, coeff_mul_C, coeff_map]

private theorem natDegree_jacobiRankPolynomial_le (p : JacobiCoefficient) (a b t : ℝ) (d : ℕ)
    (h : ∀ j, (p.coeff j).natDegree ≤ d) : (jacobiRankPolynomial p a b t).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp only [coeff_jacobiRankPolynomial, Polynomial.sum_def]
  apply Finset.sum_eq_zero
  intro j _
  simp [coeff_eq_zero_of_natDegree_lt ((h j).trans_lt hk)]

private theorem coeff_jacobiRankPolynomial_eq_eval (p : JacobiCoefficient) (a b t : ℝ) (d : ℕ)
    (h : ∀ j : ℕ, MvPolynomial.eval (fun i : Fin 2 => if i.val = 0 then a else b)
      ((p.coeff j).coeff d) =
        MvPolynomial.eval (fun i : Fin 2 => if i.val = 0 then a else 0) ((p.coeff j).coeff d)) :
    (jacobiRankPolynomial p a b t).coeff d =
      ((jacobiTopRankCoefficient d p).map (evalRingHom a)).eval t := by
  have hdeg : ((jacobiTopRankCoefficient d p).map (evalRingHom a)).natDegree ≤ p.natDegree :=
    natDegree_map_le.trans (natDegree_jacobiTopRankCoefficient_le d p)
  rw [eval_eq_sum_range' (n := p.natDegree + 1) (by omega), coeff_jacobiRankPolynomial,
    Polynomial.sum_over_range p (fun _ => by simp)]
  simp only [coeff_map, coeff_jacobiTopRankCoefficient, coe_evalRingHom, eval_jacobiShapeAtZero]
  apply Finset.sum_congr rfl
  intro j _
  rw [h j]

private theorem tendsto_rank_power_div {j d : ℕ} (hjd : j ≤ d) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ j / (N : ℝ) ^ d) atTop
      (𝓝 (if j = d then (1 : ℝ) else 0)) := by
  have hEq : (fun N : ℕ => ((N : ℝ)⁻¹) ^ (d - j)) =ᶠ[atTop]
      (fun N : ℕ => (N : ℝ) ^ j / (N : ℝ) ^ d) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have hpow : (N : ℝ) ^ d = (N : ℝ) ^ j * (N : ℝ) ^ (d - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjd]
    rw [hpow, inv_pow]
    field_simp
  apply Tendsto.congr' hEq
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  by_cases h : j = d
  · subst j
    simp
  · have hpos : 0 < d - j := by omega
    simpa only [ite_eq_right h, zero_pow hpos.ne'] using hinv.pow (d - j)

private theorem tendsto_eval_div_pow_coeff (p : Polynomial ℝ) {d : ℕ}
    (hd : p.natDegree ≤ d) :
    Tendsto (fun N : ℕ => p.eval (N : ℝ) / (N : ℝ) ^ d) atTop (𝓝 (p.coeff d)) := by
  let s := Finset.range (d + 1)
  have h (j : ℕ) (hj : j ∈ s) :
      Tendsto (fun N : ℕ => p.coeff j * (N : ℝ) ^ j / (N : ℝ) ^ d) atTop
        (𝓝 (if j = d then p.coeff j else 0)) := by
    have hle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simpa only [mul_div_assoc, mul_ite, mul_one, mul_zero] using
      (tendsto_rank_power_div hle).const_mul (p.coeff j)
  have hsum := tendsto_finsetSum s h
  simpa only [s, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true,
    ← Finset.sum_div, ← eval_eq_sum_range' (show p.natDegree < d + 1 by omega)] using hsum

/-- The limit (77) of an evaluated finite Jacobi coefficient, in the
normalization for the entire (t^{m-1}P_m) numerator. -/
theorem tendsto_evalJacobiCoefficient_div_rank (p : JacobiCoefficient) (a t : ℝ) (d : ℕ)
    (h : ∀ j, (p.coeff j).natDegree ≤ d) :
    Tendsto (fun N : ℕ => (evalJacobiCoefficient N a 0 p).eval t / (N : ℝ) ^ d) atTop
      (𝓝 (((jacobiTopRankCoefficient d p).map (evalRingHom a)).eval t)) := by
  simp_rw [← eval_jacobiRankPolynomial, ← coeff_jacobiRankPolynomial_eq_eval _ _ _ _ _ (fun _ => rfl)]
  exact tendsto_eval_div_pow_coeff _ (natDegree_jacobiRankPolynomial_le _ _ _ _ _ h)

/-- Equation (77) for an arbitrary fixed second Jacobi shape parameter. -/
theorem tendsto_evalJacobiCoefficient_div_rank_of_independent
    (p : JacobiCoefficient) (a b t : ℝ) (d : ℕ)
    (hRank : ∀ j, (p.coeff j).natDegree ≤ d) (hIndependent : JacobiRankCoefficientIndependent d p) :
    Tendsto (fun N : ℕ => (evalJacobiCoefficient N a b p).eval t / (N : ℝ) ^ d) atTop
      (𝓝 (((jacobiTopRankCoefficient d p).map (evalRingHom a)).eval t)) := by
  simp_rw [← eval_jacobiRankPolynomial,
    ← coeff_jacobiRankPolynomial_eq_eval p a b t d (fun j => hIndependent j a b)]
  exact tendsto_eval_div_pow_coeff _ (natDegree_jacobiRankPolynomial_le _ _ _ _ _ hRank)

private theorem insertionWeight_two_le {k : ℕ} (n : Fin k → ℕ) (hn : 0 < ∑ j, n j) :
    2 ≤ insertionWeight n := by
  have h : 2 * (∑ j, n j) ≤ insertionWeight n := by
    simp only [insertionWeight, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right (n j) (by omega)
  omega

/-- The finite positive-time input to Theorem 1.6. The extra hypothesis
beyond the finite witness of Theorem 1.9 is that its top rank coefficient,
at `b = 0`, has time degree at most `D - 1`. -/
def JacobiFiniteWitnessWithLimitDegree : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ), 0 < ∑ i, n i →
    let W := insertionWeight n
    let D := derivativeBound n
    ∃ A : Fin (D + 1) → JacobiCoefficient,
      (∀ m, (∀ j, ((A m).coeff j).natDegree ≤ 2 * D) ∧
        (∀ j, (((A m).coeff j).coeff (2 * D)).totalDegree ≤ D) ∧
        (1 ≤ m.val → Polynomial.X ^ (m.val - 1) ∣ A m) ∧
        (jacobiTopRankCoefficient (2 * D) (A m)).natDegree ≤ D - 1) ∧
      ∀ (N : ℕ) (a : ℝ), 0 < N → (W : ℝ) - 1 < a → ∀ t : ℝ, 0 < t →
        laplaceRepresentation W D (fun m => evalJacobiCoefficient N a 0 (A m))
          (jacobiLaplace N a 0) t = jacobiMixed N a 0 n t

/-- The top-rank coefficient inherits the shape degree and time factors
from the finite coefficient. -/
theorem jacobiTopRankCoefficient_bounds {B d : ℕ} {A : JacobiCoefficient}
    (hShape : ∀ j, ((A.coeff j).coeff (2 * d)).totalDegree ≤ d)
    (hDvd : Polynomial.X ^ B ∣ A) :
    (∀ j, ((jacobiTopRankCoefficient (2 * d) A).coeff j).natDegree ≤ d) ∧
      Polynomial.X ^ B ∣ jacobiTopRankCoefficient (2 * d) A := by
  refine ⟨fun j => ?_, X_pow_dvd_jacobiTopRankCoefficient hDvd⟩
  rw [coeff_jacobiTopRankCoefficient]
  exact (natDegree_jacobiShapeAtZero _).trans (hShape j)

/-- Equation (77) as a limit of finite-rank differential expressions. -/
theorem besselLaplaceRepresentation_limit {W D R : ℕ} {a t : ℝ}
    (ν : MeasureTheory.ProbabilityMeasure InverseWishart.Omega)
    (ha : 0 < a) (hν : IsBesselLaw a ν) (ht : 0 < t)
    (A : Fin (D + 1) → JacobiCoefficient)
    (hRank : ∀ m j, ((A m).coeff j).natDegree ≤ 2 * R)
    {M : ℕ → ℝ} {L : ℝ}
    (hM : Tendsto (fun N : ℕ => M N / (N : ℝ)^(2*R)) atTop (𝓝 L))
    (hFinite : ∀ N : ℕ, 0 < N →
      laplaceRepresentation W D (fun m => evalJacobiCoefficient N a 0 (A m))
        (jacobiLaplace N a 0) t = M N) :
    laplaceRepresentation W D
      (fun m => (jacobiTopRankCoefficient (2 * R) (A m)).map
        (Polynomial.evalRingHom a)) (besselLaplace ν) t = L := by
  have hb : (-1 : ℝ) < 0 := by norm_num
  have hc (m : Fin (D + 1)) :=
    (tendsto_evalJacobiCoefficient_div_rank (A m) a t (2 * R) (hRank m)).mul
      (tendsto_iteratedDeriv_jacobiLaplace ha (b := 0) hb hν m.val ht)
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => hc m)
  have hlim := hsum.div_const (t ^ (W - 1))
  apply tendsto_nhds_unique hlim
  refine hM.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [← hFinite N hN]
  unfold laplaceRepresentation
  rw [div_right_comm, Finset.sum_div]
  simp only [mul_div_right_comm]

/-- The positive-time mixed-moment instance of (77) only needs `0 < a`. -/
theorem besselLaplaceRepresentation_of_finite {k : ℕ} (n : Fin k → ℕ)
    {a t : ℝ} (ν : MeasureTheory.ProbabilityMeasure InverseWishart.Omega)
    (ha : 0 < a) (hν : IsBesselLaw a ν) (ht : 0 < t)
    (A : Fin (derivativeBound n + 1) → JacobiCoefficient)
    (hRank : ∀ m j, ((A m).coeff j).natDegree ≤ 2 * derivativeBound n)
    (hFinite : ∀ N : ℕ, 0 < N →
      laplaceRepresentation (insertionWeight n) (derivativeBound n)
        (fun m => evalJacobiCoefficient N a 0 (A m)) (jacobiLaplace N a 0) t =
          jacobiMixed N a 0 n t) :
    laplaceRepresentation (insertionWeight n) (derivativeBound n)
      (fun m => (jacobiTopRankCoefficient (2 * derivativeBound n) (A m)).map
        (Polynomial.evalRingHom a)) (besselLaplace ν) t = besselMixed ν n t :=
  besselLaplaceRepresentation_limit ν ha hν ht A hRank
    (tendsto_jacobiMixed ha (b := 0) (by norm_num) hν n ht) hFinite

/-- Theorem 1.6 follows from the finite Jacobi representation with the
sharper time-degree bound on its top-rank coefficient. -/
theorem theorem1_6_of_finite_rank_degree (h : JacobiFiniteWitnessWithLimitDegree) : Theorem1_6 := by
  intro k n hn W D
  obtain ⟨A, hA, hFinite⟩ := h k n hn
  let B (m : Fin (D + 1)) := jacobiTopRankCoefficient (2 * D) (A m)
  refine ⟨B, fun m => ⟨(hA m).2.2.2, fun j => ?_, fun hm => ?_⟩, ?_⟩
  · rw [show B m = jacobiTopRankCoefficient (2 * D) (A m) from rfl,
      coeff_jacobiTopRankCoefficient]
    exact (natDegree_jacobiShapeAtZero _).trans ((hA m).2.1 j)
  · exact X_pow_dvd_jacobiTopRankCoefficient ((hA m).2.2.1 hm)
  · intro a ν ha hν
    have hW : (2 : ℝ) ≤ W := by dsimp only [W]; exact_mod_cast insertionWeight_two_le n hn
    have ha₀ : 0 < a := by linarith
    have hEndpoint := besselMixed_endpoint ha₀ hν n ha
    refine ⟨hEndpoint.1, extendsFromPositive_of_continuousWithinAt ?_ hEndpoint.2⟩
    intro t ht
    exact besselLaplaceRepresentation_of_finite n ν ha₀ hν ht A (fun m => (hA m).1)
      (fun N hN => hFinite N a hN ha t ht)

end SymplecticOrthogonal
