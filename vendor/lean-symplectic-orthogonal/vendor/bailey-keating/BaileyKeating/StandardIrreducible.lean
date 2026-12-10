import BaileyKeating.SymplecticGenerators

/-!
# Irreducibility of the actual defining compact symplectic representation

Coordinate phase operators isolate each nonzero coordinate. Pair permutations
and the canonical quarter-turn then span the whole defining representation.
No highest-weight or character theorem is assumed.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix MeasureTheory

/-- The unit-circle element `i`. -/
def circleI : Circle := ⟨Complex.I, by
  change dist (Complex.I : ℂ) 0 = 1
  rw [dist_zero_right, Complex.norm_I]⟩

def coordinatePhase {N : ℕ} (j : Fin N) : Fin N → Circle :=
  fun k => if k = j then circleI else 1

theorem coordinatePhase_left_polynomial {N : ℕ} (v : SpVector N) (j : Fin N) :
    let T := standardSpAction N (spTorus (coordinatePhase j))
    T (T v - v) + Complex.I • (T v - v) =
      (2 * Complex.I * (Complex.I - 1)) • Pi.single (Sum.inl j) (v (Sum.inl j)) := by
  dsimp only
  ext a
  cases a with
  | inl k =>
    by_cases hk : k = j
    · subst k
      simp [standardSpAction_torus_left, coordinatePhase, circleI,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp [standardSpAction_torus_left, coordinatePhase, hk,
        Pi.smul_apply, smul_eq_mul]
  | inr k =>
    by_cases hk : k = j
    · subst k
      simp [standardSpAction_torus_right, coordinatePhase, circleI,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp [standardSpAction_torus_right, coordinatePhase, hk,
        Pi.smul_apply, smul_eq_mul]

theorem coordinatePhase_right_polynomial {N : ℕ} (v : SpVector N) (j : Fin N) :
    let T := standardSpAction N (spTorus (coordinatePhase j))
    T (T v - v) - Complex.I • (T v - v) =
      ((-2 * Complex.I) * (-Complex.I - 1)) • Pi.single (Sum.inr j) (v (Sum.inr j)) := by
  dsimp only
  ext a
  cases a with
  | inl k =>
    by_cases hk : k = j
    · subst k
      simp [standardSpAction_torus_left, coordinatePhase, circleI,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp [standardSpAction_torus_left, coordinatePhase, hk,
        Pi.smul_apply, smul_eq_mul]
  | inr k =>
    by_cases hk : k = j
    · subst k
      simp [standardSpAction_torus_right, coordinatePhase, circleI,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp [standardSpAction_torus_right, coordinatePhase, hk,
        Pi.smul_apply, smul_eq_mul]

theorem standardSp_coordinate_single_mem {N : ℕ} (W : Submodule ℂ (SpVector N))
    (hW : ∀ g : Sp N, ∀ v ∈ W, standardSpAction N g v ∈ W)
    {v : SpVector N} (hv : v ∈ W) (a : SpIndex N) : Pi.single a (v a) ∈ W := by
  cases a with
  | inl j =>
    let T := standardSpAction N (spTorus (coordinatePhase j))
    have hw : T v - v ∈ W := W.sub_mem (hW _ v hv) hv
    have ht : T (T v - v) + Complex.I • (T v - v) ∈ W :=
      W.add_mem (hW _ _ hw) (W.smul_mem _ hw)
    rw [coordinatePhase_left_polynomial] at ht
    exact (W.smul_mem_iff (by norm_num [Complex.ext_iff])).mp ht
  | inr j =>
    let T := standardSpAction N (spTorus (coordinatePhase j))
    have hw : T v - v ∈ W := W.sub_mem (hW _ v hv) hv
    have ht : T (T v - v) - Complex.I • (T v - v) ∈ W :=
      W.sub_mem (hW _ _ hw) (W.smul_mem _ hw)
    rw [coordinatePhase_right_polynomial] at ht
    exact (W.smul_mem_iff (by norm_num [Complex.ext_iff])).mp ht

theorem standardSp_single_one_mem {N : ℕ} (W : Submodule ℂ (SpVector N))
    (hW : ∀ g : Sp N, ∀ v ∈ W, standardSpAction N g v ∈ W)
    {v : SpVector N} (hv : v ∈ W) {a : SpIndex N} (ha : v a ≠ 0) :
    Pi.single a (1 : ℂ) ∈ W := by
  have hs := standardSp_coordinate_single_mem W hW hv a
  have hm := W.smul_mem (v a)⁻¹ hs
  rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ ha] at hm
  exact hm

theorem standardSp_pair_swap_single {N : ℕ} (i j : Fin N) :
    standardSpAction N (spPairPermutation (Equiv.swap i j)) (Pi.single (Sum.inl i) (1 : ℂ)) =
      Pi.single (Sum.inl j) 1 := by
  rw [standardSpAction_pairPermutation, Pi.single_comp_equiv]
  congr 1
  simp [Equiv.Perm.sumCongr]

theorem standardSp_quarterTurn_single_left {N : ℕ} (j : Fin N) :
    standardSpAction N (spQuarterTurn N) (Pi.single (Sum.inl j) (1 : ℂ)) =
      Pi.single (Sum.inr j) 1 := by
  ext a
  cases a <;> simp [Pi.single_apply, eq_comm]

theorem standardSp_quarterTurn_single_right {N : ℕ} (j : Fin N) :
    standardSpAction N (spQuarterTurn N) (Pi.single (Sum.inr j) (1 : ℂ)) =
      -Pi.single (Sum.inl j) 1 := by
  ext a
  cases a <;> simp [Pi.single_apply, eq_comm]

/-- Every invariant subspace of the actual standard action is zero or the whole space. -/
theorem standardSp_submodule_dichotomy {N : ℕ} (W : Submodule ℂ (SpVector N))
    (hW : ∀ g : Sp N, ∀ v ∈ W, standardSpAction N g v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  · right
    obtain ⟨v, hv, hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hcoord : ∃ a, v a ≠ 0 := by
      by_contra h
      apply hvn
      funext a
      exact not_not.mp (not_exists.mp h a)
    obtain ⟨a, ha⟩ := hcoord
    have hs := standardSp_single_one_mem W hW hv ha
    have hleft : ∃ j : Fin N, Pi.single (Sum.inl j) (1 : ℂ) ∈ W := by
      cases a with
      | inl j => exact ⟨j, hs⟩
      | inr j =>
        have hq := hW (spQuarterTurn N) _ hs
        rw [standardSp_quarterTurn_single_right] at hq
        exact ⟨j, (W.neg_mem_iff).mp hq⟩
    obtain ⟨j, hj⟩ := hleft
    have hL (k : Fin N) : Pi.single (Sum.inl k) (1 : ℂ) ∈ W := by
      have h := hW (spPairPermutation (Equiv.swap j k)) _ hj
      rw [standardSp_pair_swap_single] at h
      exact h
    have hR (k : Fin N) : Pi.single (Sum.inr k) (1 : ℂ) ∈ W := by
      have h := hW (spQuarterTurn N) _ (hL k)
      rw [standardSp_quarterTurn_single_left] at h
      exact h
    apply Submodule.eq_top_iff'.mpr
    intro w
    have hsingle (a : SpIndex N) : Pi.single a (w a) ∈ W := by
      have hunit : Pi.single a (1 : ℂ) ∈ W := by cases a with
        | inl k => exact hL k
        | inr k => exact hR k
      have h := W.smul_mem (w a) hunit
      simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using h
    have hsum := W.sum_mem (fun a (_ : a ∈ Finset.univ) => hsingle a)
    rw [Finset.univ_sum_single] at hsum
    exact hsum

/-- The defining symplectic representation is irreducible in every positive rank. -/
instance standardSp_irreducible (N : ℕ) [NeZero N] :
    IsSimpleOrder (standardSpAction N).invtSubmodule where
  eq_bot_or_eq_top W := by
    have hW : ∀ g : Sp N, ∀ v ∈ (W : Submodule ℂ (SpVector N)), standardSpAction N g v ∈ (W : Submodule ℂ (SpVector N)) := by
      intro g v hv
      have h := (Representation.mem_invtSubmodule _).mp W.property g
      exact (Module.End.mem_invtSubmodule _).mp h hv
    obtain hb | ht := standardSp_submodule_dichotomy (W : Submodule ℂ (SpVector N)) hW
    · exact Or.inl (Subtype.ext hb)
    · exact Or.inr (Subtype.ext ht)

theorem standardSp_nontrivial (N : ℕ) [NeZero N] : ¬(standardSpAction N).IsTrivial := by
  intro hn
  letI := hn
  have ht := Representation.invariants_eq_top (ρ := standardSpAction N)
  rw [standardSp_invariants_eq_bot] at ht
  exact bot_ne_top ht

/-- The compact irreducible-character theorem now applies to this actual nontrivial family. -/
theorem integral_standardSp_irreducible_character (N : ℕ) [NeZero N] :
    (∫ g : Sp N, (standardSpRepresentation N).character g ∂spHaar N) = 0 := by
  letI : IsSimpleOrder (standardSpRepresentation N).toRepresentation.invtSubmodule :=
    standardSp_irreducible N
  exact (standardSpRepresentation N).integral_irreducible_character_eq_zero (spHaar N)
    (standardSp_nontrivial N)

end BaileyKeating.Analytic
