import DistinguishedPainleve.Moments
import DistinguishedPainleve.Section2LaguerreDifferences
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Instances.Matrix

/-! The Mehler–Heine limit for the fixed-degree determinant from (61).
Row and column factors cancel between the determinant and its value at zero. -/

open Filter Finset Polynomial Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

private def laguerreScaleFactor (m n : ℕ) : ℝ :=
  (((n + m).factorial : ℝ) / (n.factorial : ℝ)) / (n : ℝ) ^ m

private theorem tendsto_laguerreScaleFactor (m : ℕ) :
    Tendsto (laguerreScaleFactor m) atTop (𝓝 1) := by
  induction m with
  | zero =>
    refine (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).congr (fun n => ?_)
    simp [laguerreScaleFactor, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  | succ m ih =>
    have hq : Tendsto (fun n : ℕ => (m + 1 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((m : ℝ) + 1)
    have hq' : Tendsto (fun n : ℕ => 1 + ((m : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using hq.const_add 1
    have h := ih.mul hq'
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    unfold laguerreScaleFactor
    rw [show n + (m + 1) = n + m + 1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hn', show (n.factorial : ℝ) ≠ 0 by positivity]
    ring

private theorem classicalLaguerre_scaled_eq (m n : ℕ) {z : ℝ} :
    (classicalLaguerre m n).eval (z / (n : ℝ)) / (n : ℝ) ^ m =
      laguerreScaleFactor m n * InverseWishart.laguerreMehlerHeinePolynomial m n z := by
  have hm : -(1 : ℝ) < (m : ℝ) := (by norm_num : -(1 : ℝ) < 0).trans_le (Nat.cast_nonneg m)
  rw [InverseWishart.laguerreMehlerHeinePolynomial,
    ← InverseWishart.eval_monicLaguerrePolynomial _ hm,
    eval_monicLaguerrePolynomial_eq_classical,
    show Real.Gamma ((n : ℝ) + (m : ℝ) + 1) = ((n + m).factorial : ℝ) by
      simpa only [Nat.cast_add] using Real.Gamma_nat_eq_factorial (n + m), laguerreScaleFactor]
  by_cases h : (n : ℝ) ^ m = 0
  · simp [h]
  · field_simp [h, show (n.factorial : ℝ) ≠ 0 by positivity,
      show ((n + m).factorial : ℝ) ≠ 0 by positivity,
      pow_ne_zero n (show (-1 : ℝ) ≠ 0 by norm_num)]

/-- At negative real arguments, the imported regular Bessel series becomes
exactly the modified Bessel series of Proposition 2.6. -/
theorem laguerreMehlerHeineLimit_neg_eq_modifiedBesselSeries (m : ℕ) (u : ℝ) :
    InverseWishart.laguerreMehlerHeineLimit m (-u) = modifiedBesselSeries m u := by
  rw [InverseWishart.laguerreMehlerHeineLimit_eq_tsum, modifiedBesselSeries]
  apply tsum_congr
  intro k
  rw [neg_neg, show Real.Gamma ((k : ℝ) + (m : ℝ) + 1) = ((k + m).factorial : ℝ) by
    simpa only [Nat.cast_add] using Real.Gamma_nat_eq_factorial (k + m)]
  ring

/-- Entrywise Mehler–Heine convergence at the source's argument `-u/(n+1)`. -/
theorem tendsto_classicalLaguerre_scaled (m s : ℕ) (hs : 0 < s) (u : ℝ) :
    Tendsto (fun n : ℕ => (classicalLaguerre m (n + s)).eval (-u / ((n + 1 : ℕ) : ℝ)) /
      ((n + s : ℕ) : ℝ) ^ m) atTop (𝓝 (modifiedBesselSeries m u)) := by
  let z (n : ℕ) : ℝ := -u * ((n + s : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hz : Tendsto z atTop (𝓝 (-u)) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (s : ℝ) 1 1 (d := (1 : ℝ)) one_ne_zero
    have h' : Tendsto (fun n : ℕ => (-u) * (((s : ℝ) + 1 * (n : ℝ)) / (1 + 1 * (n : ℝ))))
        atTop (𝓝 ((-u) * (1 / 1))) := h.const_mul (-u)
    simpa only [z, Nat.cast_add, Nat.cast_one, mul_div_assoc, one_mul, div_one, mul_one, add_comm] using h'
  let R : ℝ := |u| + 1
  have hR : ∀ᶠ n in atTop, z n ∈ {a : ℝ | |a| ≤ R} := by
    have h := continuous_abs.continuousAt.tendsto.comp hz
    exact (h.eventually_lt_const (by simp [R] : |-u| < R)).mono (fun _ hn => hn.le)
  have hwithin := tendsto_nhdsWithin_iff.mpr ⟨hz, hR⟩
  have hm : -(1 : ℝ) < (m : ℝ) := (by norm_num : -(1 : ℝ) < 0).trans_le (Nat.cast_nonneg m)
  have hdeg : Tendsto (fun n : ℕ => n + s) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n s) tendsto_id
  have hU := (InverseWishart.laguerreMehlerHeine_uniform m hm R).seq_tendstoUniformlyOn _ hdeg
  have hM := hU.tendsto_comp
    (InverseWishart.continuous_laguerreMehlerHeineLimit m).continuousAt.continuousWithinAt hwithin
  have hc := (tendsto_laguerreScaleFactor m).comp hdeg
  have h := hc.mul hM
  rw [one_mul, laguerreMehlerHeineLimit_neg_eq_modifiedBesselSeries] at h
  apply h.congr
  intro n
  have hN : ((n + s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n + s ≠ 0 by omega)
  have he : z n / ((n + s : ℕ) : ℝ) = -u / ((n + 1 : ℕ) : ℝ) := by
    dsimp [z]
    field_simp [hN]
  rw [← he, classicalLaguerre_scaled_eq]
  rfl

/-- Remove the factor `d^i` from row `i` and `d^(j+1)` from column `j`. -/
def scaledLaguerreDifferenceMatrix (N s : ℕ) (u : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of (fun i j => laguerreDifferenceMatrix N s u i j /
    ((N + s - 1 : ℕ) : ℝ) ^ (i.val + j.val + 1))

theorem det_scaledLaguerreDifferenceMatrix (N s : ℕ) (u : ℝ) :
    (scaledLaguerreDifferenceMatrix N s u).det =
      ((∏ i : Fin s, (((N + s - 1 : ℕ) : ℝ) ^ i.val)⁻¹) *
        (∏ j : Fin s, (((N + s - 1 : ℕ) : ℝ) ^ (j.val + 1))⁻¹)) *
      (laguerreDifferenceMatrix N s u).det := by
  let d : ℝ := ((N + s - 1 : ℕ) : ℝ)
  let A := laguerreDifferenceMatrix N s u
  let B : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun i j => (d ^ (j.val + 1))⁻¹ * A i j)
  have h : scaledLaguerreDifferenceMatrix N s u =
      Matrix.of (fun i j => (d ^ i.val)⁻¹ * B i j) := by
    ext i j
    simp [scaledLaguerreDifferenceMatrix, B, d, pow_add, div_eq_mul_inv, mul_comm]
    ring
  rw [h, Matrix.det_mul_column, Matrix.det_mul_row, mul_assoc]

/-- The regularized determinant, including the value at zero. -/
theorem tendsto_scaledLaguerreDifference_det (s : ℕ) (hs : 0 < s) (u : ℝ) :
    Tendsto (fun n : ℕ => (scaledLaguerreDifferenceMatrix (n + 1) s (u / ((n + 1 : ℕ) : ℝ))).det)
      atTop (𝓝 ((Matrix.of (fun i j : Fin s => modifiedBesselSeries (i.val + j.val + 1) u)).det)) := by
  have hcont : Continuous (Matrix.det : Matrix (Fin s) (Fin s) ℝ → ℝ) :=
    continuous_id.matrix_det
  apply hcont.continuousAt.tendsto.comp
  change Tendsto (fun n i j => scaledLaguerreDifferenceMatrix (n + 1) s (u / ((n + 1 : ℕ) : ℝ)) i j)
    atTop (𝓝 (fun i j : Fin s => modifiedBesselSeries (i.val + j.val + 1) u))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  have hD : ∀ n : ℕ, n + 1 + s - 1 = n + s := fun n => by omega
  simpa [scaledLaguerreDifferenceMatrix, laguerreDifferenceMatrix, hD, neg_div] using
    tendsto_classicalLaguerre_scaled (i.val + j.val + 1) s hs u

end

end DistinguishedPainleve
