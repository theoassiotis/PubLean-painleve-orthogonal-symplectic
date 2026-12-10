import DistinguishedPainleve.Section2IntegerDensity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Absolute and locally uniform convergence of the numerator in (26)
and (69). These estimates are independent of the Mellin evaluation. -/

open Filter Finset Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

/-- A rising product has a factorial bound uniform on each bounded set of
parameters. This crude bound is enough because the density coefficients have
arbitrarily small geometric bounds after multiplication by the factorial. -/
theorem norm_rising_le_factorial {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (k : ℕ) :
    ‖rising z k‖ ≤ (R + 1) ^ k * (k.factorial : ℝ) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  rw [rising, norm_prod]
  calc
    _ ≤ ∏ j ∈ Finset.range k, ((R + 1) * ((j : ℝ) + 1)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      calc
        ‖z + (j : ℂ)‖ ≤ ‖z‖ + ‖(j : ℂ)‖ := norm_add_le _ _
        _ ≤ R + (j : ℝ) := by simpa using add_le_add_right hz (j : ℝ)
        _ ≤ (R + 1) * ((j : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    _ = (R + 1) ^ k * (k.factorial : ℝ) := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_range]
      congr 1
      exact_mod_cast Finset.prod_range_add_one_eq_factorial k

/-- A geometric majorant uniform on a closed disk of complex moment
parameters. The coefficient estimate from (65) may be chosen at any radius. -/
theorem momentSeriesTerm_uniform_majorant {s : ℕ} (hs : 0 < s)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℂ, ‖h‖ ≤ R → ∀ k : ℕ,
      ‖momentSeriesTerm s h k‖ ≤ C * (1 / 2 : ℝ) ^ k := by
  let r : ℝ := 1 / (4 * (2 * R + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hden : 2 * R + 1 ≠ 0 := by positivity
  let C : ℝ := (s.factorial : ℝ) * Real.exp ((s : ℝ) / r) ^ s
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro h hh k
  have hz : ‖-2 * h‖ ≤ 2 * R := by
    simpa [norm_mul] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
  have hRise := norm_rising_le_factorial hz k
  have hCoeff := norm_densityCoefficient_mul_factorial_le_of_pos hs hr k
  rw [momentSeriesTerm, norm_mul, norm_mul, norm_pow]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  calc
    _ ≤ (‖densityCoefficient s k‖ * ((2 * R + 1) ^ k * (k.factorial : ℝ))) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRise (norm_nonneg _))
        (by positivity)
    _ = (‖densityCoefficient s k‖ * (k.factorial : ℝ)) * (2 * (2 * R + 1)) ^ k := by
      rw [mul_pow]
      ring
    _ ≤ (C * r ^ k) * (2 * (2 * R + 1)) ^ k :=
      mul_le_mul_of_nonneg_right hCoeff (by positivity)
    _ = C * (1 / 2 : ℝ) ^ k := by
      rw [mul_assoc, ← mul_pow]
      congr 1
      congr 1
      dsimp [r]
      field_simp [hden]
      ring

/-- The series in (26) converges absolutely for every complex parameter,
not only on the moment strip. -/
theorem summable_momentSeriesTerm {s : ℕ} (hs : 0 < s) (h : ℂ) :
    Summable (momentSeriesTerm s h) := by
  obtain ⟨C, _, hC⟩ := momentSeriesTerm_uniform_majorant hs ‖h‖ (norm_nonneg h)
  apply ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C).of_norm_bounded
  exact hC h le_rfl

private theorem analyticAt_momentSeriesTerm (s k : ℕ) (h : ℂ) :
    AnalyticAt ℂ (fun z => momentSeriesTerm s z k) h := by
  unfold momentSeriesTerm rising
  fun_prop

/-- The numerator of (26) is entire: every bounded disk has a common
summable majorant, so the holomorphic series theorem applies there. -/
theorem analyticOnNhd_momentNumerator {s : ℕ} (hs : 0 < s) :
    AnalyticOnNhd ℂ (momentNumerator s) Set.univ := by
  intro h _
  let R : ℝ := ‖h‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨C, _, hC⟩ := momentSeriesTerm_uniform_majorant hs R hR
  have hsum : Summable (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C
  have hd := Complex.differentiableOn_tsum_of_summable_norm hsum
    (fun k => (show AnalyticOnNhd ℂ (fun z => momentSeriesTerm s z k)
      (Metric.ball 0 R) from fun z _ => analyticAt_momentSeriesTerm s k z).differentiableOn)
    Metric.isOpen_ball (fun k z hz => hC z
      (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)) k)
  have hh : h ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, dist_zero_right, R]
  have ha := hd.analyticOnNhd Metric.isOpen_ball h hh
  unfold momentNumerator
  exact analyticAt_const.mul ha

theorem analyticOnNhd_momentNumerator_strip {s : ℕ} (hs : 0 < s) :
    AnalyticOnNhd ℂ (momentNumerator s) (momentStrip (s : ℝ)) :=
  (analyticOnNhd_momentNumerator hs).mono (Set.subset_univ _)

end

end DistinguishedPainleve
