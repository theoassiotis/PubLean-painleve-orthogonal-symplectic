module

public import SymplecticOrthogonal.JacobiOrthogonality
public import SymplecticOrthogonal.JacobiProjection
public import InverseWishart.FiniteKernelTransport
public import InverseWishart.ProjectionIntegration

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The finite Jacobi projection kernel and its factorial integral identity. -/

open Equiv Filter Function MeasureTheory Set
open scoped BigOperators Classical ENNReal

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- Lebesgue measure on the open Jacobi interval. -/
def jacobiBaseMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsFiniteMeasure jacobiBaseMeasure := by
  unfold jacobiBaseMeasure
  apply isFiniteMeasure_restrict.mpr
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

/-- Product of Jacobi interval measures, before introducing the weight. -/
abbrev jacobiBoxMeasure (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => jacobiBaseMeasure

/-- The wave normalized using its actual squared Jacobi norm. -/
abbrev jacobiOrthogonalWave (a b : ℝ) : ℕ → ℝ → ℝ := jacobiWave a b (jacobiEndpointSqNorm a b)

/-- The finite kernel for the Jacobi law on the unit interval. -/
abbrev jacobiKernel (a b : ℝ) : ℕ → ℝ → ℝ → ℝ :=
  jacobiProjectionKernel a b (jacobiEndpointSqNorm a b)

/-- Orthonormality of the normalized waves with respect to Lebesgue measure on `(0,1)`. -/
theorem jacobiOrthogonalWave_orthonormal {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (i j : ℕ) :
    Integrable (fun x => jacobiOrthogonalWave a b i x * jacobiOrthogonalWave a b j x)
      jacobiBaseMeasure ∧
    (∫ x, jacobiOrthogonalWave a b i x * jacobiOrthogonalWave a b j x ∂jacobiBaseMeasure) =
      if i = j then 1 else 0 := by
  let P := jacobiEndpointPolynomial a b i
  let Q := jacobiEndpointPolynomial a b j
  let C := Real.sqrt (jacobiEndpointSqNorm a b i) * Real.sqrt (jacobiEndpointSqNorm a b j)
  have he (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      jacobiOrthogonalWave a b i x * jacobiOrthogonalWave a b j x =
        (jacobiWeight a b x * P.eval x * Q.eval x) / C := by
    unfold jacobiOrthogonalWave jacobiWave C P Q
    rw [div_mul_div_comm]
    congr 1
    calc
      _ = (Real.sqrt (jacobiWeight a b x)) ^ 2 *
          (jacobiEndpointPolynomial a b i).eval x * (jacobiEndpointPolynomial a b j).eval x := by ring
      _ = _ := by rw [Real.sq_sqrt (jacobiWeight_pos hx).le]
  have he' : (fun x => jacobiOrthogonalWave a b i x * jacobiOrthogonalWave a b j x) =ᵐ[jacobiBaseMeasure]
        fun x => (jacobiWeight a b x * P.eval x * Q.eval x) / C :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono he
  have hI : Integrable (fun x => jacobiWeight a b x * P.eval x * Q.eval x) jacobiBaseMeasure := by
    have h := integrableOn_jacobiWeight_mul_polynomial ha hb (P * Q)
    have e (x : ℝ) : jacobiWeight a b x * (P * Q).eval x =
        jacobiWeight a b x * P.eval x * Q.eval x := by rw [Polynomial.eval_mul, mul_assoc]
    simp_rw [e] at h
    exact h
  refine ⟨(hI.div_const C).congr he'.symm, ?_⟩
  rw [integral_congr_ae he', integral_div]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hs : (∫ x in Ioo (0 : ℝ) 1,
      jacobiWeight a b x * (jacobiEndpointPolynomial a b i).eval x *
        (jacobiEndpointPolynomial a b i).eval x) = jacobiEndpointSqNorm a b i := by
      simp only [jacobiEndpointSqNorm, pow_two, mul_assoc]
    change (∫ x in Ioo (0 : ℝ) 1,
      jacobiWeight a b x * (jacobiEndpointPolynomial a b i).eval x *
        (jacobiEndpointPolynomial a b i).eval x) /
      (Real.sqrt (jacobiEndpointSqNorm a b i) * Real.sqrt (jacobiEndpointSqNorm a b i)) = 1
    rw [hs]
    rw [Real.mul_self_sqrt (jacobiEndpointSqNorm_pos i ha hb).le,
      div_self (jacobiEndpointSqNorm_pos i ha hb).ne']
  · have hz := jacobiEndpointPolynomial_orthogonal ha hb h
    change (∫ x in Ioo (0 : ℝ) 1, jacobiWeight a b x * P.eval x * Q.eval x) / C = _
    rw [hz, zero_div, ite_eq_right h]

private theorem jacobiKernel_eq_gram (a b : ℝ) (N : ℕ) :
    jacobiKernel a b N = InverseWishart.gramKernel (fun i : Fin N => jacobiOrthogonalWave a b i) := rfl

/-- Every finite minor of the projection has an integrable determinant. -/
theorem integrable_jacobiKernelDet {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (N r : ℕ) :
    Integrable (InverseWishart.kernelDet (jacobiKernel a b N)) (jacobiBoxMeasure r) := by
  rw [jacobiKernel_eq_gram]
  exact InverseWishart.integrable_kernelDet_gram (fun i : Fin N => jacobiOrthogonalWave a b i)
    (fun i j => (jacobiOrthogonalWave_orthonormal ha hb i j).1) r

private theorem jacobiKernelDet_nonneg (a b : ℝ) (N : ℕ) {r : ℕ} (x : Fin r → ℝ) :
    0 ≤ InverseWishart.kernelDet (jacobiKernel a b N) x := by
  rw [jacobiKernel_eq_gram]
  exact InverseWishart.kernelDet_gram_nonneg _ x

private theorem measurable_jacobiOrthogonalWave (a b : ℝ) (n : ℕ) :
    Measurable (jacobiOrthogonalWave a b n) := by
  unfold jacobiOrthogonalWave jacobiWave jacobiWeight
  exact ((Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const a).mul
    ((measurable_const.sub measurable_id).pow_const b))).mul
      (jacobiEndpointPolynomial a b n).continuous.measurable).div_const _

private theorem measurable_jacobiKernelDet (a b : ℝ) (N r : ℕ) :
    Measurable (InverseWishart.kernelDet (n := r) (jacobiKernel a b N)) := by
  unfold InverseWishart.kernelDet jacobiKernel jacobiProjectionKernel
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.measurable_sum _ fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun j _ => Finset.measurable_sum _ fun i _ => ?_)
  exact ((measurable_jacobiOrthogonalWave a b i).comp (measurable_pi_apply (σ j))).mul
    ((measurable_jacobiOrthogonalWave a b i).comp (measurable_pi_apply j))

private theorem jacobiKernel_integral_diagonal {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (N : ℕ) :
    Integrable (fun z => jacobiKernel a b N z z) jacobiBaseMeasure ∧
      (∫ z, jacobiKernel a b N z z ∂jacobiBaseMeasure) = (N : ℝ) := by
  have h (i : Fin N) := jacobiOrthogonalWave_orthonormal ha hb i i
  unfold jacobiKernel jacobiProjectionKernel
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  simp [fun i : Fin N => (h i).2]

private theorem jacobiKernel_integral_pair {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (N : ℕ)
    (x y : ℝ) : Integrable (fun z => jacobiKernel a b N x z * jacobiKernel a b N z y)
      jacobiBaseMeasure ∧
    (∫ z, jacobiKernel a b N x z * jacobiKernel a b N z y ∂jacobiBaseMeasure) =
      jacobiKernel a b N x y := by
  let ψ := fun i : Fin N => jacobiOrthogonalWave a b i
  have he (z : ℝ) : jacobiKernel a b N x z * jacobiKernel a b N z y =
      ∑ i : Fin N, ∑ j : Fin N, (ψ i x * ψ j y) * (ψ i z * ψ j z) := by
    unfold jacobiKernel jacobiProjectionKernel
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [ψ]; ring
  have h (i j : Fin N) := jacobiOrthogonalWave_orthonormal ha hb i j
  have hI (i j : Fin N) : Integrable (fun z => (ψ i x * ψ j y) * (ψ i z * ψ j z)) jacobiBaseMeasure :=
    (h i j).1.const_mul _
  simp only [he]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j)), ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j), integral_const_mul]
  unfold jacobiKernel jacobiProjectionKernel
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [(h i i).2, ite_eq_left rfl, mul_one]
  · intro j _ hji
    rw [(h i j).2, ite_eq_right (fun e => hji (Fin.ext e).symm), mul_zero]
  · simp

/-- Removing a coordinate from the finite projection determinant. -/
theorem jacobiKernel_integral_cons {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (N : ℕ)
    {r : ℕ} (x : Fin r → ℝ) :
    Integrable (fun z => InverseWishart.kernelDet (jacobiKernel a b N) (Fin.cons z x)) jacobiBaseMeasure ∧
    (∫ z, InverseWishart.kernelDet (jacobiKernel a b N) (Fin.cons z x) ∂jacobiBaseMeasure) =
      ((N : ℝ) - r) * InverseWishart.kernelDet (jacobiKernel a b N) x :=
  InverseWishart.kernelDet_integral_cons _ _ (jacobiKernel_integral_diagonal ha hb N)
    (jacobiKernel_integral_pair ha hb N) x

private theorem integral_jacobiKernelDet_full {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (N : ℕ) :
    (∫ x, InverseWishart.kernelDet (jacobiKernel a b N) x ∂jacobiBoxMeasure N) = (N.factorial : ℝ) := by
  have h := InverseWishart.integral_kernelDet_addNat_of_projection jacobiBaseMeasure
    (jacobiKernel a b N) N (integrable_jacobiKernelDet ha hb N)
    (fun x => (jacobiKernel_integral_cons ha hb N x).2) (r := 0) (s := N) (by simp)
    (φ := fun _ => (1 : ℝ)) measurable_const (B := 1) (by simp)
  have h0 (x : Fin 0 → ℝ) : InverseWishart.kernelDet (jacobiKernel a b N) x = 1 :=
    Matrix.det_isEmpty
  let J (r : ℕ) := ∫ x, InverseWishart.kernelDet (jacobiKernel a b N) x ∂jacobiBoxMeasure r
  have hJ : J (0 + N) = (N.factorial : ℝ) := by
    simpa only [one_mul, Nat.sub_zero, Nat.descFactorial_self, h0, integral_const, measureReal_def,
      Measure.pi_empty_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, J] using h
  exact (congrArg J (Nat.zero_add N)).symm.trans hJ

theorem jacobiBoxMeasure_restrict_monotone (N : ℕ) :
    (jacobiBoxMeasure N).restrict {x | Monotone x} = volume.restrict (jacobiChamber N) := by
  change (Measure.pi fun _ : Fin N => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).restrict _ = _
  rw [← Measure.restrict_pi_pi, ← volume_pi,
    Measure.restrict_restrict isClosed_monotone.measurableSet]
  congr 1
  ext x
  simp [jacobiChamber]

/-- Chamber symmetrization, using the sorting proof of the inverse-Wishart
`integral_eq_factorial_mul_integral_antitone` with the Jacobi interval measure
and increasing order. -/
theorem integral_eq_factorial_mul_integral_monotone {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (hf : Integrable f (jacobiBoxMeasure N))
    (hsym : ∀ (σ : Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (htie : ∀ x, ¬Injective x → f x = 0) :
    (∫ x, f x ∂jacobiBoxMeasure N) = (N.factorial : ℝ) *
      (∫ x in {x | Monotone x}, f x ∂jacobiBoxMeasure N) := by
  let C : Set (Fin N → ℝ) := {x | StrictMono x}
  have hC : MeasurableSet C := by
    have heq : C = ⋂ (i : Fin N) (j : Fin N) (_ : i < j), {x | x i < x j} := by
      ext x
      simp only [C, mem_ofPred_eq, mem_iInter, StrictMono]
    rw [heq]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  let e (σ : Perm (Fin N)) := MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm
  have he (σ : Perm (Fin N)) (x : Fin N → ℝ) : e σ x = x ∘ σ := by
    funext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  let S (σ : Perm (Fin N)) := e σ ⁻¹' C
  have hm (σ : Perm (Fin N)) : MeasurePreserving (e σ) (jacobiBoxMeasure N) (jacobiBoxMeasure N) :=
    measurePreserving_piCongrLeft (fun _ : Fin N => jacobiBaseMeasure) σ.symm
  have hs (σ : Perm (Fin N)) : MeasurableSet (S σ) := hC.preimage (hm σ).measurable
  have hinj {x : Fin N → ℝ} {σ : Perm (Fin N)} (hx : Injective (x ∘ σ)) : Injective x := by
    intro i j hij
    have h := hx (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using hij)
    exact σ.symm.injective h
  have hd : Pairwise (fun σ τ => Disjoint (S σ) (S τ)) := by
    intro σ τ hst
    rw [Set.disjoint_left]
    intro x hx hy
    have hx' : StrictMono (x ∘ σ) := by simpa only [S, mem_preimage, C, mem_ofPred_eq, he] using hx
    have hy' : StrictMono (x ∘ τ) := by simpa only [S, mem_preimage, C, mem_ofPred_eq, he] using hy
    have hxinj : Injective x := hinj hx'.injective
    apply hst
    apply Equiv.ext
    intro i
    exact hxinj (congrFun (Tuple.unique_monotone hx'.monotone hy'.monotone) i)
  have hU : (⋃ σ, S σ) = {x : Fin N → ℝ | Injective x} := by
    ext x
    simp only [mem_iUnion, S, mem_preimage, C, mem_ofPred_eq, he]
    constructor
    · rintro ⟨σ, hσ⟩
      exact hinj hσ.injective
    · intro hx
      exact ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective
        (hx.comp (Tuple.sort x).injective)⟩
  have hS (σ : Perm (Fin N)) : (∫ x in S σ, f x ∂jacobiBoxMeasure N) =
      ∫ x in C, f x ∂jacobiBoxMeasure N := by
    calc
      _ = ∫ x in S σ, f (e σ x) ∂jacobiBoxMeasure N := by simp only [he, hsym]
      _ = _ := (hm σ).setIntegral_preimage_emb (e σ).measurableEmbedding f C
  have hstrict : (∫ x in C, f x ∂jacobiBoxMeasure N) =
      ∫ x in {x | Monotone x}, f x ∂jacobiBoxMeasure N := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_monotone.measurableSet
    · exact fun _ hx => StrictMono.monotone hx
    · intro x hx
      exact htie x (fun hj => hx.2 (Monotone.strictMono_of_injective hx.1 hj))
  calc
    (∫ x, f x ∂jacobiBoxMeasure N) = ∫ x in ⋃ σ, S σ, f x ∂jacobiBoxMeasure N := by
      rw [hU]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => htie x hx)).symm
    _ = ∑ σ, ∫ x in S σ, f x ∂jacobiBoxMeasure N :=
      integral_iUnion_fintype hs hd (fun _ => hf.integrableOn)
    _ = _ := by simp [hS, hstrict, Fintype.card_perm, nsmul_eq_mul]

private theorem integral_jacobiKernelDet_chamber {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (N : ℕ) :
    (∫ x in jacobiChamber N, InverseWishart.kernelDet (jacobiKernel a b N) x) = 1 := by
  have h := integral_eq_factorial_mul_integral_monotone _ (integrable_jacobiKernelDet ha hb N N)
    (fun σ x => InverseWishart.kernelDet_permute _ x σ)
    (InverseWishart.kernelDet_eq_zero_of_not_injective _)
  rw [integral_jacobiKernelDet_full ha hb N, jacobiBoxMeasure_restrict_monotone] at h
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero N) (h.symm.trans (mul_one _).symm)

/-- The product of monic shifted Jacobi squared norms. -/
def jacobiNormalization (N : ℕ) (a b : ℝ) : ℝ :=
  ∏ j : Fin N, jacobiEndpointSqNorm a b j.val /
    (jacobiEndpointPolynomial a b j.val).leadingCoeff ^ 2

theorem jacobiNormalization_pos (N : ℕ) {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    0 < jacobiNormalization N a b :=
  Finset.prod_pos fun j _ => div_pos (jacobiEndpointSqNorm_pos j.val ha hb)
    (sq_pos_of_ne_zero (leadingCoeff_jacobiEndpointPolynomial_ne_zero a b ha hb j.val))

/-- The ordered Jacobi normalizer follows from the normalized projection determinant. -/
theorem integral_realJacobiDensity_eq_normalization (N : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    (∫ x in jacobiChamber N, realJacobiDensity N a b x) = jacobiNormalization N a b := by
  let c := (∏ j : Fin N, (jacobiEndpointPolynomial a b j.val).leadingCoeff ^ 2) /
    ∏ j : Fin N, jacobiEndpointSqNorm a b j.val
  have hc : 0 < c := div_pos (Finset.prod_pos fun j _ =>
      sq_pos_of_ne_zero (leadingCoeff_jacobiEndpointPolynomial_ne_zero a b ha hb j.val))
    (Finset.prod_pos fun j _ => jacobiEndpointSqNorm_pos j.val ha hb)
  have hEq : InverseWishart.kernelDet (jacobiKernel a b N) =ᵐ[volume.restrict (jacobiChamber N)]
      fun x => realJacobiDensity N a b x * c := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)] with x hx
    exact jacobiProjectionKernel_det a b ha hb (jacobiEndpointSqNorm a b)
      (fun j => jacobiEndpointSqNorm_pos j.val ha hb) x hx.2
  have h := integral_congr_ae hEq
  rw [integral_jacobiKernelDet_chamber ha hb N, integral_mul_const] at h
  have hnorm : jacobiNormalization N a b = 1 / c := by
    rw [jacobiNormalization, Finset.prod_div_distrib, one_div]
    dsimp only [c]
    rw [inv_div]
  rw [hnorm]
  exact (eq_div_iff hc.ne').mpr h.symm

/-- Determinantal density on the increasing Jacobi chamber. -/
def jacobiProjectionLaw (N : ℕ) (a b : ℝ) : Measure (Fin N → ℝ) :=
  (volume.restrict (jacobiChamber N)).withDensity fun x =>
    ENNReal.ofReal (InverseWishart.kernelDet (jacobiKernel a b N) x)

private theorem jacobiProjectionLaw_univ {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (N : ℕ) :
    jacobiProjectionLaw N a b univ = 1 := by
  have hI : IntegrableOn (InverseWishart.kernelDet (jacobiKernel a b N)) (jacobiChamber N) := by
    change Integrable _ (volume.restrict (jacobiChamber N))
    rw [← jacobiBoxMeasure_restrict_monotone]
    exact (integrable_jacobiKernelDet ha hb N N).integrableOn
  unfold jacobiProjectionLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (jacobiKernelDet_nonneg a b N)),
    integral_jacobiKernelDet_chamber ha hb N, ENNReal.ofReal_one]

/-- The normalized Jacobi ensemble is the ordered finite projection law. -/
theorem jacobiLaw_eq_projectionLaw {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (N : ℕ) :
    jacobiLaw N a b = jacobiProjectionLaw N a b := by
  let c := (∏ j : Fin N, (jacobiEndpointPolynomial a b j.val).leadingCoeff ^ 2) /
    ∏ j : Fin N, jacobiEndpointSqNorm a b j.val
  have hc : 0 < c := div_pos (Finset.prod_pos fun j _ =>
      sq_pos_of_ne_zero (leadingCoeff_jacobiEndpointPolynomial_ne_zero a b ha hb j.val))
    (Finset.prod_pos fun j _ => jacobiEndpointSqNorm_pos j.val ha hb)
  let f (x : Fin N → ℝ) := ENNReal.ofReal (realJacobiDensity N a b x)
  let g (x : Fin N → ℝ) := ENNReal.ofReal (InverseWishart.kernelDet (jacobiKernel a b N) x)
  have hEq : f =ᵐ[volume.restrict (jacobiChamber N)] ENNReal.ofReal c⁻¹ • g := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)] with x hx
    change ENNReal.ofReal (realJacobiDensity N a b x) = ENNReal.ofReal c⁻¹ *
      ENNReal.ofReal (InverseWishart.kernelDet (jacobiKernel a b N) x)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), jacobiProjectionKernel_det a b ha hb
      (jacobiEndpointSqNorm a b) (fun j => jacobiEndpointSqNorm_pos j.val ha hb) x hx.2]
    congr 1
    change _ = c⁻¹ * (realJacobiDensity N a b x * c)
    field_simp [hc.ne']
  have hgm : Measurable g := (measurable_jacobiKernelDet a b N N).ennreal_ofReal
  change InverseWishart.normalize ((volume.restrict (jacobiChamber N)).withDensity f) = _
  rw [withDensity_congr_ae hEq, withDensity_smul _ hgm, InverseWishart.normalize_smul _
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne' ENNReal.ofReal_ne_top]
  change InverseWishart.normalize (jacobiProjectionLaw N a b) = jacobiProjectionLaw N a b
  rw [InverseWishart.normalize, jacobiProjectionLaw_univ ha hb, inv_one, one_smul]

/-- The sum of a test over all ordered tuples of distinct labels. -/
def jacobiFactorialTest {N r : ℕ} (φ : (Fin r → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ e : Fin r ↪ Fin N, φ (x ∘ e)

private theorem jacobiFactorialTest_permute {N r : ℕ} (φ : (Fin r → ℝ) → ℝ)
    (x : Fin N → ℝ) (σ : Perm (Fin N)) : jacobiFactorialTest φ (x ∘ σ) = jacobiFactorialTest φ x := by
  unfold jacobiFactorialTest
  let e := Equiv.embeddingCongr (Equiv.refl (Fin r)) σ
  rw [← e.sum_comp (fun labels => φ (x ∘ labels))]
  rfl

private theorem exists_perm_comp_embedding {r N : ℕ} (a b : Fin r ↪ Fin N) :
    ∃ σ : Perm (Fin N), ∀ j, σ (a j) = b j := by
  let ea := Equiv.ofInjective a a.injective
  let eb := Equiv.ofInjective b b.injective
  have hc : Fintype.card ((Set.range a)ᶜ : Set (Fin N)) = Fintype.card ((Set.range b)ᶜ : Set (Fin N)) := by
    change Fintype.card {x : Fin N // ¬x ∈ Set.range a} = Fintype.card {x : Fin N // ¬x ∈ Set.range b}
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      ← Fintype.card_congr ea, ← Fintype.card_congr eb]
  let e := Equiv.sumCongr (ea.symm.trans eb) (Fintype.equivOfCardEq hc)
  let σ := ((Equiv.Set.sumCompl (Set.range a)).symm.trans e).trans (Equiv.Set.sumCompl (Set.range b))
  refine ⟨σ, fun j => ?_⟩
  have hj : (Equiv.Set.sumCompl (Set.range a)).symm (a j) = Sum.inl (ea j) :=
    (Equiv.Set.sumCompl (Set.range a)).injective (by simp [ea])
  simp [σ, hj, e, eb]

private theorem integral_weightedKernel_equiv_labels {r N : ℕ} (K : ℝ → ℝ → ℝ)
    (φ : (Fin r → ℝ) → ℝ) (a b : Fin r ↪ Fin N) :
    (∫ x, φ (x ∘ a) * InverseWishart.kernelDet K x ∂jacobiBoxMeasure N) =
      ∫ x, φ (x ∘ b) * InverseWishart.kernelDet K x ∂jacobiBoxMeasure N := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_embedding a b
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm
  have hm : MeasurePreserving e (jacobiBoxMeasure N) (jacobiBoxMeasure N) :=
    measurePreserving_piCongrLeft (fun _ : Fin N => jacobiBaseMeasure) σ.symm
  have he (x : Fin N → ℝ) : e x = x ∘ σ := by
    funext j
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  calc
    _ = ∫ x, φ ((e x) ∘ a) * InverseWishart.kernelDet K (e x) ∂jacobiBoxMeasure N :=
      (hm.integral_comp' _).symm
    _ = _ := by
      congr 1
      funext x
      have hab : (x ∘ σ) ∘ a = x ∘ b := funext fun j => congrArg x (hσ j)
      rw [he, hab, InverseWishart.kernelDet_permute]

/-- Bounded measurable tests satisfy the Jacobi factorial moment identity with respect
 to the unweighted product interval measure and the finite projection kernel. -/
theorem finiteJacobiProjectionCorrelation_bounded {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (N r : ℕ) (φ : (Fin r → ℝ) → ℝ) (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    Integrable (jacobiFactorialTest (N := N) φ) (jacobiLaw N a b) ∧
    Integrable (fun x => φ x * InverseWishart.kernelDet (jacobiKernel a b N) x) (jacobiBoxMeasure r) ∧
    (∫ x, jacobiFactorialTest φ x ∂jacobiLaw N a b) =
      ∫ x, φ x * InverseWishart.kernelDet (jacobiKernel a b N) x ∂jacobiBoxMeasure r := by
  let K := jacobiKernel a b N
  let F := jacobiFactorialTest (N := N) φ
  have hmeas (e : Fin r ↪ Fin N) : Measurable (fun x : Fin N → ℝ => φ (x ∘ e)) :=
    hφ.comp (Measurable.of_eval fun j => measurable_pi_apply (e j))
  have hI (e : Fin r ↪ Fin N) :
      Integrable (fun x => φ (x ∘ e) * InverseWishart.kernelDet K x) (jacobiBoxMeasure N) :=
    InverseWishart.integrable_bounded_mul (integrable_jacobiKernelDet ha hb N N) (hmeas e)
      (fun _ => hB _)
  have hF : Integrable (fun x => F x * InverseWishart.kernelDet K x) (jacobiBoxMeasure N) := by
    simp only [F, jacobiFactorialTest, Finset.sum_mul]
    exact integrable_finsetSum _ fun e _ => hI e
  have hD := (measurable_jacobiKernelDet a b N N).ennreal_ofReal
  have hDE : ∀ᵐ x ∂volume.restrict (jacobiChamber N), ENNReal.ofReal (InverseWishart.kernelDet K x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hDreal (x : Fin N → ℝ) : (ENNReal.ofReal (InverseWishart.kernelDet K x)).toReal • F x =
      F x * InverseWishart.kernelDet K x := by
    rw [ENNReal.toReal_ofReal (jacobiKernelDet_nonneg a b N x), smul_eq_mul, mul_comm]
  have hFintegrable : Integrable F (jacobiLaw N a b) := by
    rw [jacobiLaw_eq_projectionLaw ha hb N, jacobiProjectionLaw,
      integrable_withDensity_iff_integrable_smul' hD hDE, ← jacobiBoxMeasure_restrict_monotone]
    exact hF.integrableOn.congr (Eventually.of_forall fun x => (hDreal x).symm)
  refine ⟨hFintegrable, InverseWishart.integrable_bounded_mul
    (integrable_jacobiKernelDet ha hb N r) hφ hB, ?_⟩
  have hC : (∫ x, F x ∂jacobiLaw N a b) =
      ∫ x in {x | Monotone x}, F x * InverseWishart.kernelDet K x ∂jacobiBoxMeasure N := by
    rw [jacobiLaw_eq_projectionLaw ha hb N, jacobiProjectionLaw,
      integral_withDensity_eq_integral_toReal_smul hD hDE, jacobiBoxMeasure_restrict_monotone]
    exact integral_congr_ae (Eventually.of_forall hDreal)
  change (∫ x, F x ∂jacobiLaw N a b) = _
  rw [hC]
  have hsym := integral_eq_factorial_mul_integral_monotone _ hF
    (fun σ x => by simp only [F, jacobiFactorialTest_permute, InverseWishart.kernelDet_permute])
    (fun x hx => by rw [InverseWishart.kernelDet_eq_zero_of_not_injective K x hx, mul_zero])
  have hfac : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  apply mul_left_cancel₀ hfac
  rw [← hsym]
  by_cases hr : r ≤ N
  · obtain ⟨s, hNs⟩ := Nat.exists_eq_add_of_le hr
    subst N
    let e : Fin r ↪ Fin (r + s) := Fin.addNatEmb s
    simp only [F, jacobiFactorialTest, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => hI i]
    have hspecial := InverseWishart.integral_kernelDet_addNat_of_projection jacobiBaseMeasure K (r + s)
      (integrable_jacobiKernelDet ha hb (r + s))
      (fun x => (jacobiKernel_integral_cons ha hb (r + s) x).2)
      (r := r) (s := s) le_rfl hφ hB
    rw [show r + s - r = s by omega, Nat.descFactorial_self] at hspecial
    calc
      _ = ∑ _ : Fin r ↪ Fin (r + s), (s.factorial : ℝ) *
          (∫ x, φ x * InverseWishart.kernelDet K x ∂jacobiBoxMeasure r) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (integral_weightedKernel_equiv_labels K φ i e).trans hspecial
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
        have h := Nat.factorial_mul_descFactorial (by omega : r ≤ r + s)
        rw [show r + s - r = s by omega] at h
        rw [Nat.mul_comm, h]
  · have hEmpty : IsEmpty (Fin r ↪ Fin N) := ⟨fun i =>
      hr (by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding i)⟩
    have hz (x : Fin r → ℝ) : InverseWishart.kernelDet K x = 0 := by
      rw [show K = _ from jacobiKernel_eq_gram a b N]
      exact InverseWishart.kernelDet_gram_eq_zero_of_card_lt _ x (by simpa using Nat.lt_of_not_ge hr)
    change _ = (N.factorial : ℝ) * ∫ x, φ x * InverseWishart.kernelDet K x ∂jacobiBoxMeasure r
    simp only [F, jacobiFactorialTest, Finset.univ_eq_empty, Finset.sum_empty, zero_mul,
      hz, mul_zero, integral_zero]

/-- The Jacobi projection kernel after multiplying the points by `c`. -/
def jacobiScaledProjectionKernel (a b c : ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  jacobiKernel a b N (x / c) (y / c) / c

private theorem jacobiKernelDet_scaled {a b c : ℝ} {N r : ℕ} (x : Fin r → ℝ) :
    InverseWishart.kernelDet (jacobiScaledProjectionKernel a b c N) x =
      (c ^ r)⁻¹ * InverseWishart.kernelDet (jacobiKernel a b N) (c⁻¹ • x) := by
  have hm : (Matrix.of fun i j => jacobiScaledProjectionKernel a b c N (x i) (x j)) =
      c⁻¹ • Matrix.of (fun i j : Fin r => jacobiKernel a b N ((c⁻¹ • x) i) ((c⁻¹ • x) j)) := by
    ext i j
    simp [jacobiScaledProjectionKernel, div_eq_mul_inv, mul_comm]
  rw [InverseWishart.kernelDet, hm, Matrix.det_smul, Fintype.card_fin, inv_pow]
  rfl

/-- The Jacobian for scaling the product Jacobi interval measure. -/
theorem jacobiBoxMeasure_map_smul {c : ℝ} (hc : 0 < c) (r : ℕ) :
    (jacobiBoxMeasure r).map (fun x => c • x) = ENNReal.ofReal (c ^ r)⁻¹ •
      volume.restrict (univ.pi fun _ : Fin r => Ioo (0 : ℝ) c) := by
  let S (d : ℝ) : Set (Fin r → ℝ) := univ.pi fun _ => Ioo (0 : ℝ) d
  let e := (Homeomorph.smulOfNeZero (α := Fin r → ℝ) c hc.ne').toMeasurableEquiv
  have he : (e : (Fin r → ℝ) → Fin r → ℝ) = (fun x => c • x) := rfl
  have hpre : e ⁻¹' S c = S 1 := by
    ext x
    simp only [S, he, mem_preimage, mem_univ_pi, Pi.smul_apply, smul_eq_mul, mem_Ioo]
    constructor
    · intro hx i
      exact ⟨pos_of_mul_pos_right (hx i).1 hc.le,
        (mul_lt_mul_iff_right₀ hc).mp (by simpa using (hx i).2)⟩
    · intro hx i
      exact ⟨mul_pos hc (hx i).1,
        by simpa using mul_lt_mul_of_pos_left (hx i).2 hc⟩
  change (Measure.pi fun _ : Fin r => (volume : Measure ℝ).restrict (Ioo 0 1)).map _ = _
  rw [← Measure.restrict_pi_pi, ← volume_pi, ← he]
  change (volume.restrict (S 1)).map e = ENNReal.ofReal (c ^ r)⁻¹ • volume.restrict (S c)
  rw [← hpre, ← e.restrict_map, he,
    Measure.map_addHaar_smul _ hc.ne', Module.finrank_pi, Fintype.card_fin, Measure.restrict_smul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _))]

/-- Exact factorial moment identity after scaling the eigenvalues by a positive constant.
For the hard edge, use `c=N²`; each kernel entry then has the factor `N⁻²`. -/
theorem finiteJacobiScaledProjectionCorrelation_bounded {a b c : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hc : 0 < c) (N r : ℕ) (φ : (Fin r → ℝ) → ℝ) (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    Integrable (fun x => jacobiFactorialTest φ (c • x)) (jacobiLaw N a b) ∧
    IntegrableOn (fun x => φ x * InverseWishart.kernelDet (jacobiScaledProjectionKernel a b c N) x)
      (univ.pi fun _ : Fin r => Ioo (0 : ℝ) c) ∧
    (∫ x, jacobiFactorialTest φ (c • x) ∂jacobiLaw N a b) =
      ∫ x in univ.pi (fun _ : Fin r => Ioo (0 : ℝ) c),
        φ x * InverseWishart.kernelDet (jacobiScaledProjectionKernel a b c N) x := by
  let e := (Homeomorph.smulOfNeZero (α := Fin r → ℝ) c hc.ne').toMeasurableEquiv
  let φ' := φ ∘ e
  obtain ⟨hI, hJ, heq⟩ := finiteJacobiProjectionCorrelation_bounded ha hb N r φ'
    (hφ.comp e.measurable) (fun _ => hB _)
  let G (x : Fin r → ℝ) := φ x * InverseWishart.kernelDet (jacobiKernel a b N) (c⁻¹ • x)
  have hG (x : Fin r → ℝ) : G (e x) = φ' x * InverseWishart.kernelDet (jacobiKernel a b N) x := by
    change φ' x * InverseWishart.kernelDet (jacobiKernel a b N) (c⁻¹ • (c • x)) = _
    rw [← mul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hdet (x : Fin r → ℝ) : φ x * InverseWishart.kernelDet (jacobiScaledProjectionKernel a b c N) x =
      (c ^ r)⁻¹ * G x := by
    rw [jacobiKernelDet_scaled]
    unfold G
    ring
  have hmul : 0 < (c ^ r)⁻¹ := inv_pos.mpr (pow_pos hc _)
  have hInt : IntegrableOn G (univ.pi fun _ : Fin r => Ioo (0 : ℝ) c) := by
    have hm : Integrable G ((jacobiBoxMeasure r).map e) :=
      (integrable_map_equiv e G).mpr (hJ.congr (Eventually.of_forall fun x => (hG x).symm))
    change Integrable G ((jacobiBoxMeasure r).map (fun x => c • x)) at hm
    rw [jacobiBoxMeasure_map_smul hc,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr hmul).ne' ENNReal.ofReal_ne_top] at hm
    exact hm
  refine ⟨hI, (hInt.const_mul _).congr (Eventually.of_forall fun x => (hdet x).symm), ?_⟩
  calc
    _ = ∫ x, φ' x * InverseWishart.kernelDet (jacobiKernel a b N) x ∂jacobiBoxMeasure r := heq
    _ = ∫ x, G (e x) ∂jacobiBoxMeasure r :=
      integral_congr_ae (Eventually.of_forall fun x => (hG x).symm)
    _ = ∫ x, G x ∂(jacobiBoxMeasure r).map (fun x => c • x) := (e.measurableEmbedding.integral_map G).symm
    _ = _ := by
      simp_rw [hdet]
      rw [jacobiBoxMeasure_map_smul hc, integral_smul_measure, ENNReal.toReal_ofReal hmul.le,
        smul_eq_mul, integral_const_mul]

/-- Number of coordinates in a specified window. -/
def jacobiWindowCount {N : ℕ} (s : Set ℝ) (x : Fin N → ℝ) : ℕ :=
  (Finset.univ.filter fun j => x j ∈ s).card

theorem jacobiWindowCount_eq_ncard {N : ℕ} (s : Set ℝ) (x : Fin N → ℝ) :
    jacobiWindowCount s x = ({j | x j ∈ s} : Set (Fin N)).ncard := by
  classical
  rw [jacobiWindowCount, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

/-- The factorial test of a product window is the falling factorial of its count. -/
theorem jacobiFactorialTest_window {N r : ℕ} (s : Set ℝ) (x : Fin N → ℝ) :
    jacobiFactorialTest ((univ.pi fun _ : Fin r => s).indicator (fun _ => (1 : ℝ))) x =
      ((jacobiWindowCount s x).descFactorial r : ℝ) := by
  classical
  let Q : Type := {i : Fin N // x i ∈ s}
  let P : Type := {e : Fin r ↪ Fin N // ∀ j, x (e j) ∈ s}
  let e : P ≃ (Fin r ↪ Q) := {
    toFun := fun l => ⟨fun j => ⟨l.val j, l.property j⟩,
      fun _ _ h => l.val.injective (congrArg Subtype.val h)⟩
    invFun := fun l => ⟨l.trans (Function.Embedding.subtype fun i => x i ∈ s), fun j => (l j).property⟩
    left_inv := fun l => Subtype.ext (Function.Embedding.ext_iff.mpr fun _ => rfl)
    right_inv := fun l => Function.Embedding.ext_iff.mpr fun _ => Subtype.ext rfl }
  have hcount : Fintype.card Q = jacobiWindowCount s x := by
    unfold Q jacobiWindowCount
    exact Fintype.card_subtype _
  unfold jacobiFactorialTest
  have hterm (l : Fin r ↪ Fin N) : (univ.pi fun _ : Fin r => s).indicator
      (fun _ => (1 : ℝ)) (x ∘ l) = if ∀ j, x (l j) ∈ s then 1 else 0 := by
    simp [Set.indicator]
  simp_rw [hterm]
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  change (Fintype.card P : ℝ) = _
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, hcount]

/-- Scaled Jacobi window counts have these exact falling-factorial moments. -/
theorem finiteJacobiScaledProjection_window_descFactorial {a b c : ℝ} (ha : -1 < a)
    (hb : -1 < b) (hc : 0 < c) (N r : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (fun x => ((jacobiWindowCount s (c • x)).descFactorial r : ℝ)) (jacobiLaw N a b) ∧
    (∫ x, ((jacobiWindowCount s (c • x)).descFactorial r : ℝ) ∂jacobiLaw N a b) =
      ∫ y in univ.pi (fun _ : Fin r => s ∩ Ioo (0 : ℝ) c),
        InverseWishart.kernelDet (jacobiScaledProjectionKernel a b c N) y := by
  let S : Set (Fin r → ℝ) := univ.pi fun _ => s
  let φ := S.indicator (fun _ => (1 : ℝ))
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ => hs
  have hφ : Measurable φ := measurable_const.indicator hSm
  have hbφ (x : Fin r → ℝ) : ‖φ x‖ ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [φ, hx]
  obtain ⟨hI, _, heq⟩ := finiteJacobiScaledProjectionCorrelation_bounded ha hb hc N r φ hφ hbφ
  simp_rw [show ∀ x : Fin N → ℝ, jacobiFactorialTest φ x =
    ((jacobiWindowCount s x).descFactorial r : ℝ) from jacobiFactorialTest_window s] at hI heq
  refine ⟨hI, heq.trans ?_⟩
  let D := InverseWishart.kernelDet (n := r) (jacobiScaledProjectionKernel a b c N)
  have hind (x : Fin r → ℝ) : φ x * D x = S.indicator D x := by
    by_cases hx : x ∈ S <;> simp [φ, hx]
  change (∫ x in univ.pi (fun _ : Fin r => Ioo (0 : ℝ) c), φ x * D x) = _
  simp_rw [hind]
  rw [integral_indicator hSm, Measure.restrict_restrict hSm]
  have hset : S ∩ univ.pi (fun _ : Fin r => Ioo (0 : ℝ) c) =
      univ.pi (fun _ : Fin r => s ∩ Ioo (0 : ℝ) c) := by
    ext x
    simp only [S, mem_inter_iff, mem_univ_pi, forall_and]
  rw [hset]

/-- The projected finite kernel written on the positive-coordinate space. -/
abbrev jacobiScaledPositiveKernel (a b c : ℝ) (N : ℕ) (x y : InverseWishart.Positive) : ℝ :=
  jacobiScaledProjectionKernel a b c N x.val y.val

/-- The scaled finite projection identity in the Bessel theory's positive-coordinate convention. -/
theorem finiteJacobiScaledPositiveCorrelation_bounded {a b c : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hc : 0 < c) (N r : ℕ) (φ : (Fin r → InverseWishart.Positive) → ℝ) (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    Integrable (fun x => InverseWishart.Draft.finiteFactorialTest φ (c • x)) (jacobiLaw N a b) ∧
    IntegrableOn (fun x => φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b c N) x)
      {x | ∀ j, (x j).val < c} (Measure.pi fun _ : Fin r => InverseWishart.positiveLebesgue) ∧
    (∫ x, InverseWishart.Draft.finiteFactorialTest φ (c • x) ∂jacobiLaw N a b) =
      ∫ x in {x | ∀ j, (x j).val < c},
        φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b c N) x
          ∂(Measure.pi fun _ : Fin r => InverseWishart.positiveLebesgue) := by
  let orthant := {x : Fin r → ℝ | ∀ j, 0 < x j}
  have horthant : MeasurableSet orthant := by
    have he : orthant = ⋂ j : Fin r, {x | 0 < x j} := by
      ext x
      simp [orthant]
    rw [he]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  let ψ (x : Fin r → ℝ) := if h : ∀ j, 0 < x j then φ (fun j => ⟨x j, h j⟩) else 0
  have hψ : Measurable ψ := by
    have hinside : Measurable (fun x : orthant => φ (fun j => ⟨x.val j, x.property j⟩)) := by
      apply hφ.comp
      exact Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_subtype_coe).subtype_mk
    exact hinside.dite measurable_const horthant
  have hB₀ : 0 ≤ B := (norm_nonneg (φ (fun _ => ⟨1, zero_lt_one⟩))).trans (hB _)
  have hψB (x : Fin r → ℝ) : ‖ψ x‖ ≤ B := by
    unfold ψ
    split_ifs
    · exact hB _
    · simpa using hB₀
  obtain ⟨hI, hJ, hEq⟩ := finiteJacobiScaledProjectionCorrelation_bounded ha hb hc N r ψ hψ hψB
  change Integrable (fun x => InverseWishart.Draft.finiteFactorialTest φ (c • x)) (jacobiLaw N a b) at hI
  change (∫ x, InverseWishart.Draft.finiteFactorialTest φ (c • x) ∂jacobiLaw N a b) = _ at hEq
  let T : Set (Fin r → InverseWishart.Positive) := {x | ∀ j, (x j).val < c}
  let S : Set (Fin r → ℝ) := univ.pi fun _ => Ioo (0 : ℝ) c
  let μ := (Measure.pi fun _ : Fin r => InverseWishart.positiveLebesgue).restrict T
  let e := InverseWishart.positiveCoordinates (n := r)
  have hem := InverseWishart.measurableEmbedding_positiveCoordinates r
  have hpre : e ⁻¹' S = T := by
    ext x
    simp only [S, T, mem_preimage, mem_univ_pi, mem_Ioo, e,
      InverseWishart.positiveCoordinates, mem_ofPred_eq]
    exact ⟨fun hx j => (hx j).2, fun hx j => ⟨(x j).property, hx j⟩⟩
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hsub : S ⊆ InverseWishart.positiveOrthant r := fun _ hx j => (hx j (mem_univ j)).1
  have hmap : μ.map e = volume.restrict S := by
    unfold μ
    rw [← hpre, ← hem.restrict_map, InverseWishart.map_positiveCoordinates,
      Measure.restrict_restrict hS, inter_eq_left.mpr hsub]
  let F (x : Fin r → ℝ) := ψ x * InverseWishart.kernelDet (jacobiScaledProjectionKernel a b c N) x
  have heq (x : Fin r → InverseWishart.Positive) : F (e x) =
      φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b c N) x := by
    unfold F ψ e
    have hpos : ∀ j, 0 < InverseWishart.positiveCoordinates x j := fun j => (x j).property
    rw [dite_eq_left hpos]
    rfl
  change Integrable F (volume.restrict S) at hJ
  rw [← hmap, hem.integrable_map_iff] at hJ
  have hJ' : Integrable (fun x => φ x *
      InverseWishart.kernelDet (jacobiScaledPositiveKernel a b c N) x) μ :=
    hJ.congr (Eventually.of_forall heq)
  refine ⟨hI, hJ', hEq.trans ?_⟩
  change (∫ x, F x ∂volume.restrict S) = ∫ x, φ x *
    InverseWishart.kernelDet (jacobiScaledPositiveKernel a b c N) x ∂μ
  rw [← hmap, hem.integral_map]
  exact integral_congr_ae (Eventually.of_forall heq)

/-- For a test supported inside the scaled interval, the positive Lebesgue measure can
be used without a restriction. -/
theorem finiteJacobiScaledPositiveCorrelation_supported {a b c : ℝ} (ha : -1 < a)
    (hb : -1 < b) (hc : 0 < c) (N r : ℕ) (φ : (Fin r → InverseWishart.Positive) → ℝ)
    (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B)
    (hs : support φ ⊆ {x | ∀ j, (x j).val < c}) :
    Integrable (fun x => InverseWishart.Draft.finiteFactorialTest φ (c • x)) (jacobiLaw N a b) ∧
    Integrable (fun x => φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b c N) x)
      (Measure.pi fun _ : Fin r => InverseWishart.positiveLebesgue) ∧
    (∫ x, InverseWishart.Draft.finiteFactorialTest φ (c • x) ∂jacobiLaw N a b) =
      ∫ x, φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b c N) x
        ∂(Measure.pi fun _ : Fin r => InverseWishart.positiveLebesgue) := by
  let T : Set (Fin r → InverseWishart.Positive) := {x | ∀ j, (x j).val < c}
  let F (x : Fin r → InverseWishart.Positive) :=
    φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b c N) x
  have hmeas : MeasurableSet T := by
    have heq : T = ⋂ j : Fin r, {x | (x j).val < c} := by ext x; simp [T]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply j)) measurable_const
  have hz (x : Fin r → InverseWishart.Positive) (hx : x ∉ T) : F x = 0 := by
    have h0 : φ x = 0 := by
      by_contra he
      exact hx (hs he)
    simp [F, h0]
  have hF : T.indicator F = F := by
    funext x
    by_cases hx : x ∈ T
    · exact indicator_of_mem hx F
    · rw [indicator_of_notMem hx F, hz x hx]
  obtain ⟨hI, hJ, hEq⟩ := finiteJacobiScaledPositiveCorrelation_bounded ha hb hc N r φ hφ hB
  change IntegrableOn F T _ at hJ
  rw [← integrable_indicator_iff hmeas, hF] at hJ
  refine ⟨hI, hJ, hEq.trans ?_⟩
  change (∫ x in T, F x ∂_) = ∫ x, F x ∂_
  rw [← integral_indicator hmeas, hF]

/-- A bounded Borel test with compact support in the hard-edge variables eventually
lies inside the scaled Jacobi box. -/
theorem eventually_finiteJacobi_hardEdgeCorrelation_bounded {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {r : ℕ} (φ : (Fin r → InverseWishart.Positive) → ℝ) (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) {S : Set (Fin r → InverseWishart.Positive)}
    (hS : IsCompact S) (hs : support φ ⊆ S) :
    ∀ᶠ N : ℕ in atTop,
      Integrable (fun x => InverseWishart.Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x))
        (jacobiLaw N a b) ∧
      Integrable (fun x => φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b ((N : ℝ) ^ 2) N) x)
        (Measure.pi fun _ : Fin r => InverseWishart.positiveLebesgue) ∧
      (∫ x, InverseWishart.Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x) ∂jacobiLaw N a b) =
        ∫ x, φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b ((N : ℝ) ^ 2) N) x
          ∂(Measure.pi fun _ : Fin r => InverseWishart.positiveLebesgue) := by
  have hcj (j : Fin r) : ∃ C : ℝ, ∀ x ∈ S, (x j).val ≤ C := by
    obtain ⟨C, hC⟩ := hS.bddAbove_image
      (continuous_subtype_val.comp (continuous_apply j)).continuousOn
    exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩
  choose C hC using hcj
  let M := ∑ j, max (C j) 0
  have hM (x : Fin r → InverseWishart.Positive) (hx : x ∈ support φ) (j : Fin r) :
      (x j).val ≤ M :=
    (hC j x (hs hx)).trans <| (le_max_left _ _).trans <|
      Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
  have hN : ∀ᶠ N : ℕ in atTop, M < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop M)
  filter_upwards [hN, eventually_gt_atTop (0 : ℕ)] with N hNM hNpos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 :=
    le_self_pow₀ hN₁ (by decide : (2 : ℕ) ≠ 0)
  exact finiteJacobiScaledPositiveCorrelation_supported ha hb (sq_pos_of_pos hN') N r φ
    hφ hB (fun x hx j => ((hM x hx j).trans_lt hNM).trans_le hsq)

/-- Compact continuous tests satisfy the eventual hard-edge factorial identity. -/
theorem eventually_finiteJacobi_hardEdgeCorrelation_compact {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {r : ℕ} (φ : (Fin r → InverseWishart.Positive) → ℝ) (hφ : Continuous φ) (hcs : HasCompactSupport φ) :
    ∀ᶠ N : ℕ in atTop,
      Integrable (fun x => InverseWishart.Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x))
        (jacobiLaw N a b) ∧
      Integrable (fun x => φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b ((N : ℝ) ^ 2) N) x)
        (Measure.pi fun _ : Fin r => InverseWishart.positiveLebesgue) ∧
      (∫ x, InverseWishart.Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x) ∂jacobiLaw N a b) =
        ∫ x, φ x * InverseWishart.kernelDet (jacobiScaledPositiveKernel a b ((N : ℝ) ^ 2) N) x
          ∂(Measure.pi fun _ : Fin r => InverseWishart.positiveLebesgue) := by
  obtain ⟨B, hB⟩ := hcs.bddAbove_image hφ.norm.continuousOn
  have hnorm (x : Fin r → InverseWishart.Positive) : ‖φ x‖ ≤ max B 0 := by
    by_cases hx : x ∈ tsupport φ
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · have hz : φ x = 0 := by
        by_contra hn
        exact hx (subset_tsupport φ hn)
      simp [hz]
  exact eventually_finiteJacobi_hardEdgeCorrelation_bounded ha hb φ hφ.measurable hnorm hcs
    (subset_tsupport φ)

end SymplecticOrthogonal
