import BaileyKeating.SchurContinuity

/-!
# Density of regular complex Weyl parameters

Appending one coordinate excludes only `±1`, the previous coordinates, and
their reciprocals. Finite-complement density and rank induction suffice.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset

/-- The finitely many values forbidden when appending a regular coordinate. -/
def weylForbidden {m : ℕ} (x : Fin m → ℂˣ) : Finset ℂ := by
  classical
  exact {1, -1} ∪ univ.image (fun i => (x i : ℂ)) ∪ univ.image (fun i => (x i : ℂ)⁻¹)

theorem dense_units_avoid_finset (s : Finset ℂ) :
    Dense {z : ℂˣ | (z : ℂ) ∉ s} := by
  have hd : Dense ((Set.univ : Set ℂ) \ s) := dense_univ.diff_finset s
  have hu := hd.preimage (Units.isOpenMap_val (R := ℂ))
  have he : {z : ℂˣ | (z : ℂ) ∉ s} = Units.val ⁻¹' ((Set.univ : Set ℂ) \ s) := by
    ext z
    simp
  exact he ▸ hu

theorem weylDenominator_snoc_ne_zero {m : ℕ} (x : Fin m → ℂˣ)
    (hx : (weylDenominator x).det ≠ 0) (z : ℂˣ) (hz : (z : ℂ) ∉ weylForbidden x) :
    (weylDenominator (Fin.snoc x z)).det ≠ 0 := by
  classical
  have h₁ : (z : ℂ) ≠ 1 := by
    intro h
    apply hz
    simp only [weylForbidden, h, mem_union, mem_insert, mem_singleton, true_or]
  have hneg : (z : ℂ) ≠ -1 := by
    intro h
    apply hz
    simp only [weylForbidden, h, mem_union, mem_insert, mem_singleton, or_true, true_or]
  have hsq : (z : ℂ) ^ 2 ≠ 1 := by
    intro h
    exact (sq_eq_one_iff.mp h).elim h₁ hneg
  have hdelta : (z : ℂ) - (z : ℂ)⁻¹ ≠ 0 := by
    rw [laurentDifference_eq_div]
    exact div_ne_zero (sub_ne_zero.mpr hsq) (Units.ne_zero z)
  have hpair (i : Fin m) : (x i : ℂ) + (x i : ℂ)⁻¹ - ((z : ℂ) + (z : ℂ)⁻¹) ≠ 0 := by
    have hdiff : (x i : ℂ) ≠ (z : ℂ) := by
      intro h
      apply hz
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
        (mem_image.mpr ⟨i, mem_univ _, h⟩))))
    have hprod : (x i : ℂ) * (z : ℂ) ≠ 1 := by
      intro h
      have he := congrArg (fun a : ℂ => (x i : ℂ)⁻¹ * a) h
      simp only [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero (x i)), one_mul, mul_one] at he
      apply hz
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨i, mem_univ _, he.symm⟩))
    have he : (x i : ℂ) + (x i : ℂ)⁻¹ - ((z : ℂ) + (z : ℂ)⁻¹) =
        ((x i : ℂ) - (z : ℂ)) * ((x i : ℂ) * (z : ℂ) - 1) /
          ((x i : ℂ) * (z : ℂ)) := by
      field_simp
      ring
    rw [he]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hdiff) (sub_ne_zero.mpr hprod))
      (mul_ne_zero (Units.ne_zero (x i)) (Units.ne_zero z))
  rw [weylDenominator_snoc]
  exact mul_ne_zero (mul_ne_zero hdelta (prod_ne_zero_iff.mpr (fun i _ => hpair i))) hx

theorem continuous_snoc_right {m : ℕ} (x : Fin m → ℂˣ) :
    Continuous (fun z : ℂˣ => (Fin.snoc x z : Fin (m + 1) → ℂˣ)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_id
  · simp only [Fin.snoc_castSucc]
    exact continuous_const

theorem continuous_snoc_left {m : ℕ} (z : ℂˣ) :
    Continuous (fun x : Fin m → ℂˣ => (Fin.snoc x z : Fin (m + 1) → ℂˣ)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_const
  · simp only [Fin.snoc_castSucc]
    exact continuous_apply j

/-- The actual nonzero-denominator locus is dense in the complex unit tuples. -/
theorem dense_weyl_regular (m : ℕ) :
    Dense {x : Fin m → ℂˣ | (weylDenominator x).det ≠ 0} := by
  induction m with
  | zero =>
    have he : {x : Fin 0 → ℂˣ | (weylDenominator x).det ≠ 0} = Set.univ := by
      ext x
      simp only [Matrix.det_isEmpty, ne_eq, one_ne_zero, not_false_eq_true, Set.ofPred_true]
    rw [he]
    exact dense_univ
  | succ m ih =>
    let R : Set (Fin (m + 1) → ℂˣ) := {x | (weylDenominator x).det ≠ 0}
    have hslices (y : Fin m → ℂˣ) (hy : (weylDenominator y).det ≠ 0) (z : ℂˣ) :
        Fin.snoc y z ∈ closure R := by
      have hc : IsClosed {z : ℂˣ | Fin.snoc y z ∈ closure R} :=
        isClosed_closure.preimage (continuous_snoc_right y)
      have hsub : {z : ℂˣ | (z : ℂ) ∉ weylForbidden y} ⊆
          {z : ℂˣ | Fin.snoc y z ∈ closure R} := by
        intro z hz
        exact subset_closure (weylDenominator_snoc_ne_zero y hy z hz)
      have hcl := hc.closure_subset_iff.mpr hsub
      rw [(dense_units_avoid_finset (weylForbidden y)).closure_eq] at hcl
      exact hcl (Set.mem_univ z)
    intro x
    have hc : IsClosed {y : Fin m → ℂˣ | Fin.snoc y (x (Fin.last m)) ∈ closure R} :=
      isClosed_closure.preimage (continuous_snoc_left (x (Fin.last m)))
    have hsub : {y : Fin m → ℂˣ | (weylDenominator y).det ≠ 0} ⊆
        {y : Fin m → ℂˣ | Fin.snoc y (x (Fin.last m)) ∈ closure R} := by
      intro y hy
      exact hslices y hy _
    have hcl := hc.closure_subset_iff.mpr hsub
    rw [ih.closure_eq] at hcl
    have h := hcl (Set.mem_univ (Fin.init x))
    change Fin.snoc (Fin.init x) (x (Fin.last m)) ∈ closure R at h
    rw [Fin.snoc_init_self] at h
    exact h

/-- Continuous functions are determined by their values on regular Weyl parameters. -/
theorem weyl_regular_ext {m : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : (Fin m → ℂˣ) → E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, (weylDenominator x).det ≠ 0 → f x = g x) : f = g :=
  Continuous.ext_on (dense_weyl_regular m) hf hg h

/-- Uniqueness of the continuous extension of the source Weyl ratio. -/
theorem continuous_weyl_ratio_unique {m N : ℕ} (lam : RectanglePartition m N)
    (f : (Fin m → ℂˣ) → ℂ) (hf : Continuous f)
    (h : ∀ x, (weylDenominator x).det ≠ 0 →
      f x = (characterAlternant lam x).det / (weylDenominator x).det) :
    f = gtSymplecticSchur lam := by
  apply weyl_regular_ext hf (continuous_gtSymplecticSchur lam)
  intro x hx
  rw [h x hx, gtSymplecticSchur_eq_weyl_ratio lam x hx]

end BaileyKeating.TypeC
