import BaileyKeating.OrthogonalSymplecticDouble
import BaileyKeating.GTOrdinaryTracePolynomial

/-! # Actual SO characteristic roots and power traces from symplectic doubling -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset Polynomial

def tupleRoots {ι : Type*} [Fintype ι] (x : ι → ℂ) : Multiset ℂ := univ.val.map x

theorem roots_charpoly_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    (Matrix.diagonal d).charpoly.roots=tupleRoots d := by
  rw [Matrix.charpoly_diagonal]
  exact roots_prod_linear d

theorem tupleRoots_sum_map {ι : Type*} [Fintype ι] (x : ι → ℂ) (f : ℂ → ℂ) :
    ((tupleRoots x).map f).sum=∑ i,f (x i) := by
  rw [tupleRoots,Multiset.map_map]
  rfl

theorem spTorus_roots {N : ℕ} (x : Fin N → Circle) :
    (spMatrix (spTorus x)).charpoly.roots=
      tupleRoots (fun i => (x i : ℂ))+tupleRoots (fun i => (x i : ℂ)⁻¹) := by
  rw [spMatrix_torus]
  change (Matrix.fromBlocks (Matrix.diagonal (fun i => (x i : ℂ))) 0 0
    (Matrix.diagonal (fun i => star (x i : ℂ)))).charpoly.roots=_
  rw [Matrix.charpoly_fromBlocks_zero₁₂,Polynomial.roots_mul (mul_ne_zero
    (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),roots_charpoly_diagonal,
    roots_charpoly_diagonal]
  congr 2
  funext i
  exact (Circle.coe_inv_eq_conj (x i)).symm

theorem spRoots_map_inv {N : ℕ} (g : Sp N) :
    (spMatrix g).charpoly.roots.map Inv.inv=(spMatrix g).charpoly.roots := by
  obtain ⟨x,h,rfl⟩ := exists_sp_eq_conjugate_torus N g
  rw [spMatrix_charpoly_conjugate,spTorus_roots,Multiset.map_add]
  simp only [tupleRoots,Multiset.map_map,Function.comp_def,inv_inv]
  exact add_comm _ _

theorem spTracePower_eq_roots {N : ℕ} (g : Sp N) (k : ℕ) :
    spTracePower g k=((spMatrix g).charpoly.roots.map (fun z => z^k)).sum := by
  obtain ⟨x,h,rfl⟩ := exists_sp_eq_conjugate_torus N g
  rw [spTracePower_conjugate,spMatrix_charpoly_conjugate,spTracePower_torus,spTorus_roots,
    Multiset.map_add,Multiset.sum_add,tupleRoots_sum_map,tupleRoots_sum_map,← sum_add_distrib]

theorem soDouble_roots {N : ℕ} (g : SO N) :
    (spMatrix (soSymplecticDouble g)).charpoly.roots=
      (soComplexMatrix g).charpoly.roots+(soComplexMatrix g).charpoly.roots := by
  rw [soSymplecticDouble_charpoly,Polynomial.roots_mul (mul_ne_zero
    (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)]

theorem soRoots_map_inv {N : ℕ} (g : SO N) :
    (soComplexMatrix g).charpoly.roots.map Inv.inv=(soComplexMatrix g).charpoly.roots := by
  classical
  have h := spRoots_map_inv (soSymplecticDouble g)
  rw [soDouble_roots,Multiset.map_add] at h
  apply Multiset.ext.mpr
  intro z
  have hc := congrArg (Multiset.count z) h
  simp only [Multiset.count_add] at hc
  omega

theorem soTracePower_eq_roots {N : ℕ} (g : SO N) (k : ℕ) :
    soTracePower g k=((soComplexMatrix g).charpoly.roots.map (fun z => z^k)).sum := by
  have h := spTracePower_eq_roots (soSymplecticDouble g) k
  change ((spMatrix (soSymplecticDouble g))^k).trace=_ at h
  rw [soSymplecticDouble_tracePower,soDouble_roots,Multiset.map_add,Multiset.sum_add] at h
  linear_combination (1/2 : ℂ)*h

theorem soRoots_prod {N : ℕ} (g : SO N) : (soComplexMatrix g).charpoly.roots.prod=1 := by
  rw [← Matrix.det_eq_prod_roots_charpoly,soComplexMatrix_det]

theorem soRoots_card {N : ℕ} (g : SO N) : (soComplexMatrix g).charpoly.roots.card=2*N := by
  have h := (IsAlgClosed.splits (soComplexMatrix g).charpoly).natDegree_eq_card_roots
  simpa only [Matrix.charpoly_natDegree_eq_dim,card_soIndex] using h.symm

theorem soRoots_ne_zero {N : ℕ} (g : SO N) : (0 : ℂ) ∉ (soComplexMatrix g).charpoly.roots := by
  intro hz
  have h := Multiset.prod_eq_zero hz
  rw [soRoots_prod] at h
  exact one_ne_zero h

end BaileyKeating.Analytic
