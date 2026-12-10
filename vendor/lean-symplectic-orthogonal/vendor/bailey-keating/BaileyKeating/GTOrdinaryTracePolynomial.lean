import BaileyKeating.SymplecticCasimir

/-! # GT polynomials in ordinary nonnegative power traces -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset Polynomial.Chebyshev

theorem laurent_pair_natAbs (n : ℤ) (x : ℂˣ) :
    (x : ℂ) ^ n.natAbs + ((x : ℂ)⁻¹) ^ n.natAbs = (x : ℂ) ^ n + (x : ℂ) ^ (-n) := by
  have he : Polynomial.Chebyshev.C ℂ (n.natAbs : ℤ) = Polynomial.Chebyshev.C ℂ n := by
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp
    · simp only [Int.natAbs_neg, Int.natAbs_natCast, C_neg]
  rw [← C_eval_laurent_nat, he, C_eval_laurent]

theorem spectral_power_binomial (k : ℕ) (x : ℂˣ) :
    ((x : ℂ) + (x : ℂ)⁻¹) ^ k =
      (2 : ℂ)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℂ) *
        ((x : ℂ) ^ (((r : ℤ) - ((k-r : ℕ) : ℤ)).natAbs) +
         ((x : ℂ)⁻¹) ^ (((r : ℤ) - ((k-r : ℕ) : ℤ)).natAbs)) := by
  have hp (r : ℕ) : (x : ℂ) ^ r * ((x : ℂ)⁻¹) ^ (k-r) +
      ((x : ℂ)⁻¹) ^ r * (x : ℂ) ^ (k-r) =
      (x : ℂ) ^ (((r : ℤ) - ((k-r : ℕ) : ℤ)).natAbs) +
      ((x : ℂ)⁻¹) ^ (((r : ℤ) - ((k-r : ℕ) : ℤ)).natAbs) := by
    rw [laurent_pair_natAbs]
    rw [neg_sub, zpow_sub₀ (Units.ne_zero x), zpow_sub₀ (Units.ne_zero x)]
    simp only [zpow_natCast, div_eq_mul_inv, inv_pow]
    ring
  have h₁ := add_pow (x : ℂ) (x : ℂ)⁻¹ k
  have h₂ := add_pow (x : ℂ)⁻¹ (x : ℂ) k
  rw [add_comm ((x : ℂ)⁻¹) (x : ℂ)] at h₂
  have hs : (2 : ℂ) * ((x : ℂ) + (x : ℂ)⁻¹) ^ k =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℂ) *
        ((x : ℂ) ^ (((r : ℤ) - ((k-r : ℕ) : ℤ)).natAbs) +
         ((x : ℂ)⁻¹) ^ (((r : ℤ) - ((k-r : ℕ) : ℤ)).natAbs)) := by
    calc
      _ = ((x : ℂ) + (x : ℂ)⁻¹) ^ k + ((x : ℂ) + (x : ℂ)⁻¹) ^ k := by ring
      _ = _ := by
        nth_rw 1 [h₁]
        nth_rw 1 [h₂]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        rw [← hp]
        ring
  calc
    _ = (2 : ℂ)⁻¹ * ((2 : ℂ) * ((x : ℂ) + (x : ℂ)⁻¹) ^ k) := by ring
    _ = _ := by rw [hs]

/-- Explicit finite binomial conversion from inverse-pair power sums to ordinary traces. -/
def ordinaryTraceSubstitution (k : ℕ) : MvPolynomial ℕ ℂ :=
  MvPolynomial.C (2 : ℂ)⁻¹ * ∑ r ∈ Finset.range (k + 1),
    MvPolynomial.C (k.choose r : ℂ) * MvPolynomial.X (((r : ℤ) - ((k-r : ℕ) : ℤ)).natAbs)

theorem eval_ordinaryTraceSubstitution (v : ℕ → ℂ) (k : ℕ) :
    MvPolynomial.aeval v (ordinaryTraceSubstitution k) =
      (2 : ℂ)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℂ) *
        v (((r : ℤ) - ((k-r : ℕ) : ℤ)).natAbs) := by
  simp only [ordinaryTraceSubstitution, map_mul, MvPolynomial.aeval_C, map_sum,
    MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]


theorem sum_spectral_power_eq_ordinarySubstitution {m : ℕ} (x : Fin m → ℂˣ) (k : ℕ) :
    (∑ j, spectralCoordinate x j ^ k) = MvPolynomial.aeval
      (fun d => ∑ j, ((x j : ℂ) ^ d + ((x j : ℂ)⁻¹) ^ d)) (ordinaryTraceSubstitution k) := by
  rw [eval_ordinaryTraceSubstitution]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  exact spectral_power_binomial k (x j)

def chebyshevTracePower (m k : ℕ) : MvPolynomial (Fin m) ℂ :=
  ∑ j, Polynomial.aeval (MvPolynomial.X j) (Polynomial.Chebyshev.C ℂ (k : ℤ))

theorem eval_chebyshevTracePower {m : ℕ} (x : Fin m → ℂˣ) (k : ℕ) :
    MvPolynomial.aeval (spectralCoordinate x) (chebyshevTracePower m k) =
      ∑ j, ((x j : ℂ) ^ k + ((x j : ℂ)⁻¹) ^ k) := by
  simp only [chebyshevTracePower, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  exact C_eval_laurent_nat k (x j)

theorem ordinaryTraceSubstitution_chebyshev_spec (m k : ℕ) :
    MvPolynomial.aeval (chebyshevTracePower m) (ordinaryTraceSubstitution k) =
      MvPolynomial.psum (Fin m) ℂ k := by
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := spectralCoordinate_surjective m y
  change (MvPolynomial.aeval (spectralCoordinate x))
      (MvPolynomial.aeval (chebyshevTracePower m) (ordinaryTraceSubstitution k)) = _
  rw [MvPolynomial.comp_aeval_apply]
  simp only [eval_chebyshevTracePower, MvPolynomial.psum, map_sum, map_pow,
    MvPolynomial.eval_X]
  exact (sum_spectral_power_eq_ordinarySubstitution x k).symm

def gtOrdinaryTracePolynomial {m N : ℕ} (lam : RectanglePartition m N) : MvPolynomial ℕ ℂ :=
  MvPolynomial.aeval ordinaryTraceSubstitution (gtPowerSumPolynomial lam)

/-- The ordinary-trace polynomial has exactly the original GT spectral polynomial. -/
theorem gtOrdinaryTracePolynomial_spec {m N : ℕ} (lam : RectanglePartition m N) :
    MvPolynomial.aeval (chebyshevTracePower m) (gtOrdinaryTracePolynomial lam) =
      gtSpectralPolynomial lam := by
  unfold gtOrdinaryTracePolynomial
  rw [MvPolynomial.comp_aeval_apply]
  simp only [ordinaryTraceSubstitution_chebyshev_spec]
  exact gtPowerSumPolynomial_spec lam

end BaileyKeating.TypeC

namespace BaileyKeating.Analytic
open Matrix Finset BaileyKeating.TypeC MeasureTheory

def spTracePower {N : ℕ} (g : Sp N) (k : ℕ) : ℂ := ((spMatrix g) ^ k).trace

theorem spTracePower_conjugate {N : ℕ} (h g : Sp N) (k : ℕ) :
    spTracePower (h * g * h⁻¹) k = spTracePower g k := by
  have hAV : spMatrix h * spMatrix h⁻¹ = 1 := by
    change spMatrix (h * h⁻¹) = 1
    rw [mul_inv_cancel]
    rfl
  have hVA : spMatrix h⁻¹ * spMatrix h = 1 := by
    change spMatrix (h⁻¹ * h) = 1
    rw [inv_mul_cancel]
    rfl
  change ((spMatrix h * spMatrix g * spMatrix h⁻¹) ^ k).trace = _
  rw [matrix_conjugate_pow _ _ _ hAV hVA, Matrix.trace_mul_cycle, hVA, one_mul]
  rfl

theorem spTracePower_torus {N : ℕ} (z : Fin N → Circle) (k : ℕ) :
    spTracePower (spTorus z) k = ∑ j, ((z j : ℂ) ^ k + ((z j : ℂ)⁻¹) ^ k) := by
  simp only [spTracePower, spMatrix_torus, spTorusMatrix, Matrix.fromBlocks_diagonal,
    Matrix.diagonal_pow, Matrix.trace_diagonal, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hz : star (z j : ℂ) = (z j : ℂ)⁻¹ := (Circle.coe_inv_eq_conj (z j)).symm
  change (z j : ℂ) ^ k + star (z j : ℂ) ^ k = _
  rw [hz]

theorem spSpectralPowerSum_eq_ordinaryTraces {N : ℕ} (g : Sp N) (k : ℕ) :
    spSpectralPowerSum g k = MvPolynomial.aeval (spTracePower g) (ordinaryTraceSubstitution k) := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus N g
  rw [spSpectralPowerSum_conjugate, spSpectralPowerSum_torus, eval_ordinaryTraceSubstitution]
  simp only [spTracePower_conjugate, spTracePower_torus]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  exact spectral_power_binomial k (Circle.toUnits (z j))


/-- All inverse powers have been removed: only ordinary nonnegative power traces occur. -/
theorem spGTClassFunction_eq_ordinaryTracePolynomial {m N : ℕ}
    (lam : RectanglePartition m N) (g : Sp m) :
    spGTClassFunction lam g = MvPolynomial.aeval (spTracePower g) (gtOrdinaryTracePolynomial lam) := by
  rw [spGTClassFunction_eq_tracePolynomial]
  unfold gtOrdinaryTracePolynomial
  rw [MvPolynomial.comp_aeval_apply]
  change MvPolynomial.aeval (spSpectralPowerSum g) (gtPowerSumPolynomial lam) = _
  have he : spSpectralPowerSum g =
      fun k => MvPolynomial.aeval (spTracePower g) (ordinaryTraceSubstitution k) := by
    funext k
    exact spSpectralPowerSum_eq_ordinaryTraces g k
  rw [he]

theorem eval_matrixTracePower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ℕ) :
    MvPolynomial.aeval (fun ij : ι × ι => A ij.1 ij.2)
      ((Matrix.mvPolynomialX ι ι ℂ) ^ k).trace = (A ^ k).trace := by
  let f : MvPolynomial (ι × ι) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun ij : ι × ι => A ij.1 ij.2)
  change f (((Matrix.mvPolynomialX ι ι ℂ) ^ k).trace) = _
  rw [AddMonoidHom.map_trace]
  change (f.mapMatrix ((Matrix.mvPolynomialX ι ι ℂ) ^ k)).trace = _
  rw [map_pow, Matrix.mvPolynomialX_mapMatrix_aeval]

def spGTOrdinaryMatrixPolynomial {m N : ℕ} (lam : RectanglePartition m N) :
    MvPolynomial (SpIndex m × SpIndex m) ℂ :=
  MvPolynomial.aeval (fun k => ((Matrix.mvPolynomialX (SpIndex m) (SpIndex m) ℂ) ^ k).trace)
    (gtOrdinaryTracePolynomial lam)

theorem spGTClassFunction_eq_ordinaryMatrixPolynomial {m N : ℕ}
    (lam : RectanglePartition m N) (g : Sp m) :
    spGTClassFunction lam g =
      MvPolynomial.aeval (fun ij : SpIndex m × SpIndex m => spMatrix g ij.1 ij.2)
        (spGTOrdinaryMatrixPolynomial lam) := by
  unfold spGTOrdinaryMatrixPolynomial
  rw [MvPolynomial.comp_aeval_apply]
  simp only [eval_matrixTracePower]
  exact spGTClassFunction_eq_ordinaryTracePolynomial lam g

theorem spGTHaarAverage_eq_ordinaryTraceHaarMean {m N : ℕ} (lam : RectanglePartition m N) :
    spGTHaarAverage lam = spPolynomialHaarMean m (spGTOrdinaryMatrixPolynomial lam) := by
  rw [spPolynomialHaarMean_apply]
  unfold spGTHaarAverage
  exact integral_congr_ae (Filter.Eventually.of_forall (spGTClassFunction_eq_ordinaryMatrixPolynomial lam))

end BaileyKeating.Analytic
