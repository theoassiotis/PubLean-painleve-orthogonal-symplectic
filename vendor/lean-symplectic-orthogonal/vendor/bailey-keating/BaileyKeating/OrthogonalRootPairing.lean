import BaileyKeating.OrthogonalSpectralRoots
import Mathlib.Data.Multiset.Count

/-! # Inverse-pair decomposition with the SO determinant constraint

An inversion-invariant multiset of 2N nonzero complex numbers with product
one is a multiset of N inverse pairs. The product condition rules out the
unpaired +1,-1 case. Repeated endpoint eigenvalues are retained with their
actual multiplicities.
-/

noncomputable section
namespace BaileyKeating.Analytic
open Finset

theorem tupleRoots_eq_sum {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    tupleRoots x=∑ i,({x i} : Multiset ℂ) := by
  rw [Finset.sum_eq_multiset_sum]
  have h := Multiset.sum_map_singleton (tupleRoots x)
  simpa only [tupleRoots,Multiset.map_map,Function.comp_def] using h.symm

theorem tupleRoots_succ {n : ℕ} (x : Fin (n+1) → ℂ) :
    tupleRoots x=tupleRoots (fun i : Fin n => x i.castSucc)+{x (Fin.last n)} := by
  simp only [tupleRoots_eq_sum]
  exact Fin.sum_univ_castSucc _

theorem inverse_pair_exists (n : ℕ) (s : Multiset ℂ) (hc : s.card=2*(n+1))
    (hz : (0 : ℂ) ∉ s) (hi : s.map Inv.inv=s) (hp : s.prod=1) :
    ∃ z : ℂ, ∃ t : Multiset ℂ, z ≠ 0 ∧ s=z ::ₘ z⁻¹ ::ₘ t := by
  classical
  by_cases hn : n=0
  · subst n
    obtain ⟨z,w,hs⟩ := Multiset.card_eq_two.mp (by simpa using hc)
    have hz0 : z ≠ 0 := by intro h; apply hz; simp [hs,h]
    have hzw : z*w=1 := by simpa [hs] using hp
    have hw : w=z⁻¹ := by apply mul_left_cancel₀ hz0; rw [hzw,mul_inv_cancel₀ hz0]
    exact ⟨z,0,hz0,by simpa only [hw, Multiset.insert_eq_cons, Multiset.cons_zero] using hs⟩
  · by_cases hpair : ∃ z ∈ s,z⁻¹ ≠ z
    · obtain ⟨z,hzs,hne⟩ := hpair
      have hinv : z⁻¹ ∈ s := by rw [← hi]; exact Multiset.mem_map.mpr ⟨z,hzs,rfl⟩
      have her : z⁻¹ ∈ s.erase z := (Multiset.mem_erase_of_ne hne).mpr hinv
      obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem her
      refine ⟨z,t,fun h => hz (h ▸ hzs),?_⟩
      rw [← Multiset.cons_erase hzs,ht]
    · have hfixed (z : ℂ) (h : z ∈ s) : z⁻¹=z := by
        by_contra he
        exact hpair ⟨z,h,he⟩
      have hend (z : ℂ) (h : z ∈ s) : z=1 ∨ z = -1 := by
        have hz0 : z ≠ 0 := fun he => hz (he ▸ h)
        apply (sq_eq_one_iff).mp
        rw [pow_two]
        exact (congrArg (fun w => z*w) (hfixed z h)).symm.trans (mul_inv_cancel₀ hz0)
      have hnd : ¬s.Nodup := by
        intro hd
        have hsub : s.toFinset ⊆ ({1,-1} : Finset ℂ) := by
          intro z h
          simpa only [mem_insert,mem_singleton] using hend z (Multiset.mem_toFinset.mp h)
        have hcard := Finset.card_le_card hsub
        rw [Multiset.toFinset_card_of_nodup hd,hc] at hcard
        have htwo : ({1,-1} : Finset ℂ).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨z,hzcount⟩ := not_forall.mp (fun h => hnd (Multiset.nodup_iff_count_le_one.mpr h))
      have hzpos : 0 < s.count z := by omega
      have hzs : z ∈ s := Multiset.count_pos.mp hzpos
      have hzer : 0 < (s.erase z).count z := by rw [Multiset.count_erase_self]; omega
      obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hzer)
      refine ⟨z,t,fun h => hz (h ▸ hzs),?_⟩
      rw [hfixed z hzs,← Multiset.cons_erase hzs,ht]

theorem roots_eq_inverse_pairs (n : ℕ) (s : Multiset ℂ) (hc : s.card=2*n)
    (hz : (0 : ℂ) ∉ s) (hi : s.map Inv.inv=s) (hp : s.prod=1) :
    ∃ x : Fin n → ℂˣ,s=tupleRoots (fun i => (x i : ℂ))+tupleRoots (fun i => (x i : ℂ)⁻¹) := by
  classical
  induction n generalizing s with
  | zero =>
    have hs : s=0 := Multiset.card_eq_zero.mp (by simpa using hc)
    exact ⟨Fin.elim0,by simp only [hs,tupleRoots_eq_sum,Fin.sum_univ_zero,add_zero]⟩
  | succ n ih =>
    obtain ⟨z,t,hz0,hs⟩ := inverse_pair_exists n s hc hz hi hp
    have htc : t.card=2*n := by rw [hs,Multiset.card_cons,Multiset.card_cons] at hc; omega
    have htz : (0 : ℂ) ∉ t := by intro h; apply hz; rw [hs]; simp only [Multiset.mem_cons]; exact Or.inr (Or.inr h)
    have hti : t.map Inv.inv=t := by
      rw [hs,Multiset.map_cons,Multiset.map_cons,inv_inv] at hi
      rw [Multiset.cons_swap] at hi
      simpa only [Multiset.cons_inj_right] using hi
    have htp : t.prod=1 := by
      rw [hs,Multiset.prod_cons,Multiset.prod_cons,← mul_assoc,mul_inv_cancel₀ hz0,one_mul] at hp
      exact hp
    obtain ⟨w,hw⟩ := ih t htc htz hti htp
    refine ⟨Fin.snoc w (Units.mk0 z hz0),?_⟩
    rw [tupleRoots_succ,tupleRoots_succ]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Units.val_mk0]
    rw [hs,hw]
    change ({z} : Multiset ℂ)+({z⁻¹}+(tupleRoots (fun i => (w i : ℂ))+tupleRoots (fun i => (w i : ℂ)⁻¹))) = _
    simp only [add_assoc,add_comm,add_left_comm]

theorem exists_so_paired_roots (N : ℕ) (g : SO N) :
    ∃ x : Fin N → ℂˣ,(soComplexMatrix g).charpoly.roots=
      tupleRoots (fun i => (x i : ℂ))+tupleRoots (fun i => (x i : ℂ)⁻¹) :=
  roots_eq_inverse_pairs N _ (soRoots_card g) (soRoots_ne_zero g) (soRoots_map_inv g) (soRoots_prod g)

theorem exists_so_trace_spectral (N : ℕ) (g : SO N) :
    ∃ y : Fin N → ℂ,∀ k : ℕ,soTracePower g k=
      MvPolynomial.aeval y (TypeC.chebyshevTracePower N k) := by
  obtain ⟨x,hx⟩ := exists_so_paired_roots N g
  refine ⟨TypeC.spectralCoordinate x,?_⟩
  intro k
  rw [soTracePower_eq_roots,hx,Multiset.map_add,Multiset.sum_add,
    tupleRoots_sum_map,tupleRoots_sum_map,← sum_add_distrib]
  exact (TypeC.eval_chebyshevTracePower x k).symm

end BaileyKeating.Analytic
