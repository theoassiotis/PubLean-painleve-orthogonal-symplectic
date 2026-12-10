import BaileyKeating.GTSpectralPolynomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! # Every GT spectral polynomial is a polynomial in power sums -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset MvPolynomial

def powerSumAlgHom (m : ℕ) : MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  MvPolynomial.aeval (fun k => MvPolynomial.psum (Fin m) ℂ k)

theorem esymm_mem_powerSumAlgHom_range (m k : ℕ) :
    MvPolynomial.esymm (Fin m) ℂ k ∈ (powerSumAlgHom m).range := by
  let S := (powerSumAlgHom m).range
  have hp (j : ℕ) : MvPolynomial.psum (Fin m) ℂ j ∈ S :=
    ⟨MvPolynomial.X j, MvPolynomial.aeval_X _ _⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa only [MvPolynomial.esymm_zero] using S.one_mem
    | succ k =>
      have hn := MvPolynomial.mul_esymm_eq_sum (Fin m) ℂ (k + 1)
      have hr : (-1 : MvPolynomial (Fin m) ℂ) ^ (k + 1 + 1) *
          ∑ a ∈ (Finset.antidiagonal (k + 1)).filter (fun a => a.1 < k + 1),
            (-1 : MvPolynomial (Fin m) ℂ) ^ a.1 *
              MvPolynomial.esymm (Fin m) ℂ a.1 * MvPolynomial.psum (Fin m) ℂ a.2 ∈ S := by
        apply S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
        apply S.sum_mem
        intro a ha
        exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
          (ih a.1 (Finset.mem_filter.mp ha).2)) (hp a.2)
      rw [← hn] at hr
      have hs : ((k + 1 : ℕ) : ℂ) • MvPolynomial.esymm (Fin m) ℂ (k + 1) ∈ S := by
        simpa only [Algebra.smul_def, map_natCast] using hr
      have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hi := S.smul_mem hs (((k + 1 : ℕ) : ℂ)⁻¹)
      simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using hi

theorem symmetric_mem_powerSumAlgHom_range {m : ℕ} (p : MvPolynomial (Fin m) ℂ)
    (hp : p.IsSymmetric) : p ∈ (powerSumAlgHom m).range := by
  let r := (MvPolynomial.esymmAlgEquiv (Fin m) ℂ (Fintype.card_fin m)).symm ⟨p, hp⟩
  have hr : (MvPolynomial.esymmAlgHom (Fin m) ℂ m r).val = p :=
    congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin m) ℂ
      (Fintype.card_fin m)).apply_symm_apply _)
  rw [← hr, MvPolynomial.esymmAlgHom_apply]
  change MvPolynomial.eval₂ (algebraMap ℂ (MvPolynomial (Fin m) ℂ))
    (fun i : Fin m => MvPolynomial.esymm (Fin m) ℂ (i + 1)) r ∈ (powerSumAlgHom m).range
  exact MvPolynomial.eval₂_mem
    (fun _ _ => (powerSumAlgHom m).range.algebraMap_mem _)
    (fun i => esymm_mem_powerSumAlgHom_range m (i + 1))

def gtPowerSumPolynomial {m N : ℕ} (lam : RectanglePartition m N) : MvPolynomial ℕ ℂ :=
  Classical.choose (symmetric_mem_powerSumAlgHom_range (gtSpectralPolynomial lam)
    (gtSpectralPolynomial_isSymmetric lam))

theorem gtPowerSumPolynomial_spec {m N : ℕ} (lam : RectanglePartition m N) :
    powerSumAlgHom m (gtPowerSumPolynomial lam) = gtSpectralPolynomial lam :=
  Classical.choose_spec (symmetric_mem_powerSumAlgHom_range (gtSpectralPolynomial lam)
    (gtSpectralPolynomial_isSymmetric lam))

end BaileyKeating.TypeC
