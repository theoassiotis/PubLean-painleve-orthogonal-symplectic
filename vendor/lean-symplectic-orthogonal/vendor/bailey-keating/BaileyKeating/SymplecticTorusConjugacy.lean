import BaileyKeating.SymplecticRankReduction

/-!
# Torus conjugacy for the compact symplectic group

Each positive-rank step splits off a conjugate eigenvalue pair, recurses on
its symplectic complement, and extends the smaller conjugating matrix.
-/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix

/-- Every actual compact symplectic matrix is conjugate inside that group to its torus. -/
theorem exists_sp_conjugate_torus (N : ℕ) (g : Sp N) :
    ∃ z : Fin N → Circle, ∃ h : Sp N, h⁻¹ * g * h = spTorus z := by
  induction N with
  | zero =>
    refine ⟨Fin.elim0, 1, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext i
    rcases i with i | i <;> exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨z, h, b, hb⟩ := exists_sp_rank_reduction n g
    obtain ⟨w, s, hs⟩ := ih b
    refine ⟨Fin.append w (fun _ : Fin 1 => z), h * spDirectSum s 1, ?_⟩
    calc
      _ = (spDirectSum s 1)⁻¹ * (h⁻¹ * g * h) * spDirectSum s 1 := by
        simp only [_root_.mul_inv_rev, mul_assoc]
      _ = spTorus (Fin.append w (fun _ : Fin 1 => z)) := by
        rw [hb, ← spDirectSum_inv, ← spDirectSum_mul, ← spDirectSum_mul]
        simp only [inv_one, one_mul, mul_one, hs, spDirectSum_torus]

/-- The paired unit-circle eigenvalues give an actual symplectic conjugation. -/
theorem exists_sp_eq_conjugate_torus (N : ℕ) (g : Sp N) :
    ∃ z : Fin N → Circle, ∃ h : Sp N, g = h * spTorus z * h⁻¹ := by
  obtain ⟨z, h, hh⟩ := exists_sp_conjugate_torus N g
  refine ⟨z, h, ?_⟩
  rw [← hh]
  group

end BaileyKeating.Analytic
