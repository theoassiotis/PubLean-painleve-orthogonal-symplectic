import BaileyKeating.GTWeylInvariance
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Fintype.EquivFin

/-! # Recovering inverse pairs from a paired spectrum, with multiplicities -/

noncomputable section
namespace BaileyKeating
open Finset

/-- A finite tuple, retaining multiplicities. -/
def tupleMultiset {ι α : Type*} [Fintype ι] (f : ι → α) : Multiset α :=
  (Finset.univ : Finset ι).val.map f

theorem exists_perm_of_tupleMultiset_eq {ι α : Type*} [Fintype ι]
    (f g : ι → α) (h : tupleMultiset f = tupleMultiset g) :
    ∃ σ : Equiv.Perm ι, ∀ i, f (σ i) = g i := by
  classical
  have hc (a : α) : Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := by
    have he := congrArg (Multiset.count a) h
    simpa [tupleMultiset, Multiset.count_map, ← Finset.filter_val, Fintype.card_subtype,
      eq_comm] using he
  let e (a : α) : {i // g i = a} ≃ {i // f i = a} := Fintype.equivOfCardEq (hc a).symm
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- The equivalence relation identifying a group element with its inverse. -/
def inversePairSetoid (G : Type*) [Group G] : Setoid G where
  r a b := a = b ∨ a = b⁻¹
  iseqv := by
    constructor
    · intro a
      exact Or.inl rfl
    · intro a b hab
      rcases hab with rfl | hab
      · exact Or.inl rfl
      · right
        rw [hab, inv_inv]
    · intro a b c hab hbc
      rcases hab with rfl | hab
      · exact hbc
      · rcases hbc with rfl | hbc
        · exact Or.inr hab
        · left
          rw [hab, hbc, inv_inv]

def inversePairClass {G : Type*} [Group G] (a : G) : Quotient (inversePairSetoid G) :=
  Quotient.mk _ a

@[simp] theorem inversePairClass_inv {G : Type*} [Group G] (a : G) :
    inversePairClass a⁻¹ = inversePairClass a :=
  Quotient.sound (Or.inr rfl)

def pairedMultiset {ι G : Type*} [Fintype ι] [Group G] (f : ι → G) : Multiset G :=
  tupleMultiset f + tupleMultiset (fun i => (f i)⁻¹)

theorem tupleMultiset_inversePairClass_eq {ι G : Type*} [Fintype ι] [Group G]
    (f g : ι → G) (h : pairedMultiset f = pairedMultiset g) :
    tupleMultiset (fun i => inversePairClass (f i)) =
      tupleMultiset (fun i => inversePairClass (g i)) := by
  classical
  have he := congrArg (Multiset.map inversePairClass) h
  simp only [pairedMultiset, tupleMultiset, Multiset.map_add, Multiset.map_map,
    Function.comp_def, inversePairClass_inv] at he
  apply Multiset.ext.mpr
  intro a
  have hc := congrArg (Multiset.count a) he
  simp only [Multiset.count_add] at hc
  dsimp only [tupleMultiset]
  omega

/-- Multiplicities in a paired spectrum determine the tuple up to permutation and inversion. -/
theorem exists_perm_inverse_of_pairedMultiset_eq {ι G : Type*} [Fintype ι] [Group G]
    (f g : ι → G) (h : pairedMultiset f = pairedMultiset g) :
    ∃ σ : Equiv.Perm ι, ∀ i, g i = f (σ i) ∨ g i = (f (σ i))⁻¹ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_tupleMultiset_eq _ _
    (tupleMultiset_inversePairClass_eq f g h)
  refine ⟨σ, fun i => ?_⟩
  have hr : f (σ i) = g i ∨ f (σ i) = (g i)⁻¹ := Quotient.exact (hσ i)
  rcases hr with hr | hr
  · exact Or.inl hr.symm
  · right
    rw [hr, inv_inv]

end BaileyKeating
