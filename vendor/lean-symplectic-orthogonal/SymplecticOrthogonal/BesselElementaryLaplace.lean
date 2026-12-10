import SymplecticOrthogonal.LaplaceJets
import SymplecticOrthogonal.PolynomialDerivativeMoments
import SymplecticOrthogonal.JacobiMixedRepresentations
import ExchangeableArrays.NewtonLimits
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Newton's identities convert the damped elementary products to a finite
combination of positive-time power-sum representations. The combined formula
has a right limit under the elementary integrability condition. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SymplecticOrthogonal

noncomputable section

private def newtonIndex (m d j : ℕ) : Fin (m + 1) := Fin.ofNat (m + 1) (d - j - 1)

private theorem newtonIndex_order {m d j : ℕ} (hd : d ≤ m + 1) (hj : j < d) :
    (newtonIndex m d j).val + 1 = d - j := by
  unfold newtonIndex
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private def signedNewtonPolynomial (m d : ℕ) : MvPolynomial (Fin (m + 1)) ℝ :=
  Nat.strongRecOn (motive := fun _ => MvPolynomial (Fin (m + 1)) ℝ) d (fun d previous =>
    if d = 0 then 1 else MvPolynomial.C (-((d - 1).factorial : ℝ)) *
      ∑ j : Fin d, MvPolynomial.C (1 / (j.val.factorial : ℝ)) *
        (previous j.val j.isLt * MvPolynomial.X (newtonIndex m d j.val)))

private theorem signedNewtonPolynomial_zero (m : ℕ) : signedNewtonPolynomial m 0 = 1 := by
  rw [signedNewtonPolynomial, Nat.strongRecOn_eq]
  simp

private theorem signedNewtonPolynomial_rec (m : ℕ) {d : ℕ} (hd : 0 < d) :
    signedNewtonPolynomial m d = MvPolynomial.C (-((d - 1).factorial : ℝ)) *
      ∑ j : Fin d, MvPolynomial.C (1 / (j.val.factorial : ℝ)) *
        (signedNewtonPolynomial m j.val * MvPolynomial.X (newtonIndex m d j.val)) := by
  rw [signedNewtonPolynomial, Nat.strongRecOn_eq]
  simp only [ite_eq_right hd.ne']
  rfl

private theorem signedNewtonPolynomial_eval (m : ℕ) (q : ℕ → ℝ) {d : ℕ} (hd : d ≤ m + 1) :
    MvPolynomial.eval (fun j : Fin (m + 1) => q (j.val + 1)) (signedNewtonPolynomial m d) =
      ExchangeableArrays.newtonY q d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h0 : d = 0
    · simp [h0, signedNewtonPolynomial_zero]
    have hd' := Nat.pos_of_ne_zero h0
    rw [signedNewtonPolynomial_rec m hd', ExchangeableArrays.newtonY_rec q hd']
    simp only [map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [ih j.val j.isLt (j.isLt.le.trans hd), newtonIndex_order hd j.isLt]
    ring

private theorem signedNewtonPolynomial_weighted (m : ℕ) {d : ℕ} (hd : d ≤ m + 1) :
    (signedNewtonPolynomial m d).IsWeightedHomogeneous (fun j => j.val + 1) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h0 : d = 0
    · subst d
      rw [signedNewtonPolynomial_zero]
      exact MvPolynomial.isWeightedHomogeneous_one _ _
    rw [signedNewtonPolynomial_rec m (Nat.pos_of_ne_zero h0)]
    apply MvPolynomial.IsWeightedHomogeneous.C_mul
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j _
    apply MvPolynomial.IsWeightedHomogeneous.C_mul
    have h := (ih j.val j.isLt (j.isLt.le.trans hd)).mul
      (MvPolynomial.isWeightedHomogeneous_X (σ := Fin (m + 1)) (R := ℝ)
        (fun l : Fin (m + 1) => l.val + 1)
        (newtonIndex m d j.val))
    rwa [newtonIndex_order hd j.isLt, Nat.add_sub_of_le j.isLt.le] at h

private def elementaryMomentPolynomial {m : ℕ} (h : Fin m → ℕ) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  ∏ j, (MvPolynomial.C ((-1 : ℝ) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)) *
    signedNewtonPolynomial m (j.val + 1)) ^ h j

private theorem elementaryMomentPolynomial_weighted {m : ℕ} (h : Fin m → ℕ) :
    (elementaryMomentPolynomial h).IsWeightedHomogeneous (fun j => j.val + 1)
      (elementaryWeight h) := by
  unfold elementaryMomentPolynomial elementaryWeight
  apply MvPolynomial.IsWeightedHomogeneous.prod
  intro j _
  have hN := (signedNewtonPolynomial_weighted m (d := j.val + 1) (by omega)).C_mul
    ((-1 : ℝ) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ))
  simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using hN.pow (h j)

private theorem elementaryMomentPolynomial_eval {m : ℕ} (h : Fin m → ℕ)
    {ω : InverseWishart.Omega} (hp : ∀ j, 0 < besselPoint ω j)
    (hf : infinitePowerSumENNReal 1 (besselPoint ω) < ∞) :
    MvPolynomial.eval (fun j : Fin (m + 1) => besselPowerSum (j.val + 1) ω)
      (elementaryMomentPolynomial h) = besselElementaryMoment h ω := by
  unfold elementaryMomentPolynomial besselElementaryMoment
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow, map_mul, MvPolynomial.eval_C,
    signedNewtonPolynomial_eval m (fun l => besselPowerSum l ω) (d := j.val + 1) (by omega)]
  congr 1
  have he := congrFun (elementaryFromPowerVector_bessel (m := m) hp hf) j
  unfold elementaryFromPowerVector at he
  rw [ExchangeableArrays.newtonYVector_eq_newtonY m (fun l => besselPowerSum l ω) j.succ] at he
  rw [← he]
  simp only [Fin.val_succ]
  ring

private theorem monomial_weight_eq {m : ℕ} (d : Fin (m + 1) →₀ ℕ) :
    Finsupp.weight (fun j : Fin (m + 1) => j.val + 1) d =
      d 0 + insertionWeight (fun i : Fin m => d i.succ) := by
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype d (fun (i : Fin (m + 1)) (c : ℕ) => c • (i.val + 1))
      (fun i => zero_smul ℕ (i.val + 1)), Fin.sum_univ_succ]
  simp [insertionWeight, Nat.mul_comm, Nat.add_assoc]

private theorem damped_elementaryMoment_ae_sum {m : ℕ} (h : Fin m → ℕ) {a : ℝ}
    {ν : ProbabilityMeasure InverseWishart.Omega} (ha : 0 < a) (hν : IsBesselLaw a ν) (t : ℝ) :
    besselElementaryLaplaceIntegrand h t =ᵐ[ν.toMeasure]
      fun ω => ∑ d ∈ (elementaryMomentPolynomial h).support,
        (elementaryMomentPolynomial h).coeff d *
          powerSumLaplaceIntegrand (fun i : Fin m => d i.succ) (d 0) t
            (fun j => besselPowerSum (j.val + 1) ω) := by
  classical
  filter_upwards [(bessel_orderedLaw a ν (by linarith) hν).1] with ω hω
  rw [besselElementaryLaplaceIntegrand, ← elementaryMomentPolynomial_eval h hω.2.1 hω.2.2,
    MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fin.prod_univ_succ]
  simp only [powerSumLaplaceIntegrand, Fin.val_zero, zero_add, Fin.val_succ]
  ring

private def padLaplaceCoefficients {D W : ℕ}
    (A : Fin (D + 1) → Polynomial (Polynomial ℝ)) (j : Fin (W + 1)) :
    Polynomial (Polynomial ℝ) :=
  if hj : j.val < D + 1 then A ⟨j.val, hj⟩ else 0

private theorem laplaceRepresentation_pad {Q D W : ℕ} (hD : D ≤ W)
    (A : Fin (D + 1) → Polynomial (Polynomial ℝ)) (a : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    laplaceRepresentation Q W
        (fun j => (padLaplaceCoefficients A j).map (Polynomial.evalRingHom a)) F t =
      laplaceRepresentation Q D (fun j => (A j).map (Polynomial.evalRingHom a)) F t := by
  classical
  let e : Fin (D + 1) ↪ Fin (W + 1) := Fin.castLEEmb (by omega)
  let U := (Finset.univ : Finset (Fin (D + 1))).map e
  unfold laplaceRepresentation
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ U), Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro j _
    have hj : (e j).val < D + 1 := j.isLt
    simp only [padLaplaceCoefficients, dite_eq_left hj]
    rfl
  · intro j _ hj
    have hj' : ¬j.val < D + 1 := by
      intro h
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padLaplaceCoefficients, hj']

private theorem laplaceRepresentation_finsetSum {ι : Type*} (s : Finset ι)
    {W D : ℕ} (c : ι → ℝ) (A : ι → Fin (D + 1) → Polynomial (Polynomial ℝ))
    (a : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    laplaceRepresentation W D (fun j => (∑ i ∈ s,
        Polynomial.C (Polynomial.C (c i)) * A i j).map (Polynomial.evalRingHom a)) F t =
      ∑ i ∈ s, c i * laplaceRepresentation W D
        (fun j => (A i j).map (Polynomial.evalRingHom a)) F t := by
  unfold laplaceRepresentation
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_evalRingHom]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Positive-time input for the Newton expansion, with the first inverse
power sum included explicitly and the jet order bounded by its weight. -/
def BesselOrdersWithOnePositiveTimeRepresentation : Prop :=
  ∀ {k : ℕ} (r : ℕ) (n : Fin k → ℕ), 0 < r + ∑ i, n i →
    ∃ A : Fin (r + derivativeBound n + 1) → Polynomial (Polynomial ℝ),
      ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega), 0 < a → IsBesselLaw a ν →
        ∀ t : ℝ, 0 < t →
          laplaceRepresentation (r + insertionWeight n) (r + derivativeBound n)
            (fun j => (A j).map (Polynomial.evalRingHom a)) (besselLaplace ν) t =
          ∫ ω, powerSumLaplaceIntegrand n r t (fun j => besselPowerSum (j.val + 1) ω) ∂ν.toMeasure

private theorem monomial_laplaceWitness (hRec : BesselOrdersWithOnePositiveTimeRepresentation)
    {m W : ℕ} (hW : 0 < W) (d : Fin (m + 1) →₀ ℕ)
    (hd : Finsupp.weight (fun j : Fin (m + 1) => j.val + 1) d = W) :
    ∃ A : Fin (W + 1) → Polynomial (Polynomial ℝ),
      ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega), 0 < a → IsBesselLaw a ν →
        ∀ t : ℝ, 0 < t →
          laplaceRepresentation W W (fun j => (A j).map (Polynomial.evalRingHom a))
            (besselLaplace ν) t = ∫ ω, powerSumLaplaceIntegrand (fun i : Fin m => d i.succ)
              (d 0) t (fun j => besselPowerSum (j.val + 1) ω) ∂ν.toMeasure := by
  let r := d 0
  let n (i : Fin m) := d i.succ
  have hweight : r + insertionWeight n = W := (monomial_weight_eq d).symm.trans hd
  have hnonzero : 0 < r + ∑ i, n i := by
    by_contra! hz
    have hr : r = 0 := by omega
    have hn (i : Fin m) : n i = 0 := by
      have h := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp [hr, insertionWeight, hn] at hweight
    omega
  have hdegree : derivativeBound n ≤ insertionWeight n := by
    unfold derivativeBound insertionWeight
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by omega)
  have hD : r + derivativeBound n ≤ W := by omega
  obtain ⟨A, hA⟩ := hRec r n hnonzero
  refine ⟨padLaplaceCoefficients A, fun a ν ha hν t ht => ?_⟩
  rw [laplaceRepresentation_pad hD, ← hweight]
  exact hA a ν ha hν t ht

/-- The elementary endpoint needs only an undamped elementary moment.
Every separate power-sum summand of Newton's expansion is evaluated at positive time. -/
theorem elementaryLaplaceRepresentation_of_ordersWithOne
    (hRec : BesselOrdersWithOnePositiveTimeRepresentation) : ElementaryLaplaceRepresentation := by
  classical
  intro m h
  let W := elementaryWeight h
  change ∃ A : Fin (W + 1) → Polynomial (Polynomial ℝ), _
  by_cases hW : W = 0
  · let A₀ : Fin (0 + 1) → Polynomial (Polynomial ℝ) := fun _ => 1
    refine ⟨padLaplaceCoefficients A₀, fun a ν ha hH hν => ?_⟩
    have hzero (i : Fin m) : h i = 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin m => (j.val + 1) * h j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change (i.val + 1) * h i ≤ W at hle
      have hle' : h i ≤ (i.val + 1) * h i := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (h i)
          (show 1 ≤ i.val + 1 by omega)
      omega
    obtain ⟨hI, hC⟩ := besselElementaryLaplace_endpoint h a ha hν hH
    refine ⟨hI, extendsFromPositive_of_continuousWithinAt (fun t ht => ?_) hC⟩
    rw [laplaceRepresentation_pad (Nat.zero_le W)]
    have hW₀ : elementaryWeight h = 0 := hW
    simp [laplaceRepresentation, hW₀, A₀, besselLaplace,
      besselElementaryLaplaceIntegrand, besselElementaryMoment, hzero]
  have hWpos : 0 < W := Nat.pos_of_ne_zero hW
  let P := elementaryMomentPolynomial h
  let hA (d : {d // d ∈ P.support}) := monomial_laplaceWitness hRec hWpos d.val
    (elementaryMomentPolynomial_weighted h (MvPolynomial.mem_support_iff.mp d.property))
  let A (j : Fin (W + 1)) := ∑ d ∈ P.support.attach,
    Polynomial.C (Polynomial.C (P.coeff d.val)) * (hA d).choose j
  refine ⟨A, fun a ν ha hH hν => ?_⟩
  obtain ⟨hI, hC⟩ := besselElementaryLaplace_endpoint h a ha hν hH
  refine ⟨hI, extendsFromPositive_of_continuousWithinAt (fun t ht => ?_) hC⟩
  let f (d : Fin (m + 1) →₀ ℕ) (ω : InverseWishart.Omega) :=
    powerSumLaplaceIntegrand (fun i : Fin m => d i.succ) (d 0) t
      (fun j => besselPowerSum (j.val + 1) ω)
  have hfi (d : Fin (m + 1) →₀ ℕ) : Integrable (f d) ν.toMeasure :=
    (tendsto_powerSumLaplaceIntegrand proposition2_5 ha (b := 0) (by norm_num) hν
      (fun i : Fin m => d i.succ) (d 0) ht).2.1
  have hsum : (∫ ω, besselElementaryLaplaceIntegrand h t ω ∂ν.toMeasure) =
      ∑ d ∈ P.support, P.coeff d * ∫ ω, f d ω ∂ν.toMeasure := by
    rw [integral_congr_ae (damped_elementaryMoment_ae_sum h ha hν t),
      integral_finsetSum _ (fun d _ => (hfi d).const_mul (P.coeff d))]
    simp_rw [integral_const_mul]
    rfl
  dsimp only [A]
  rw [laplaceRepresentation_finsetSum, hsum]
  rw [← Finset.sum_attach P.support (fun d => P.coeff d * ∫ ω, f d ω ∂ν.toMeasure)]
  apply Finset.sum_congr rfl
  intro d _
  rw [(hA d).choose_spec a ν ha hν t ht]

/-- The joint elementary Laplace representation used at the endpoint of
Corollary 1.12. -/
theorem elementaryLaplaceRepresentation : ElementaryLaplaceRepresentation :=
  elementaryLaplaceRepresentation_of_ordersWithOne besselOrdersWithOne_positiveTime_representation

end
end SymplecticOrthogonal
