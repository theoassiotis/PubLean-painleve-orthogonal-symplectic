module

public import SineBetaBKT.WeightedMoments
public import SineBetaBKT.PhaseEntrance
public import SineBetaBKT.FiniteCoordinates
public import SineBetaBKT.EntranceWeightL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The equation for the finite-rank difference in Step 4 of Lemma 4.1. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.Fourier

open Complex FiniteEnergy
open scoped BigOperators

/-- The source on positive modes in the inhomogeneous finite equation (32). -/
noncomputable def finiteEntranceSource (a : ℂ) (x : ℝ) (k : ℕ) : ℂ :=
  (x : ℂ)⁻¹ * entranceForcing a k

/-- The last-row discrepancy between the closed finite system and the true modes. -/
noncomputable def finiteBoundaryError (a : ℝ) (N : ℕ) (q : ℝ → Modes) (x : ℝ) (k : ℕ) : ℂ :=
  if k = N then
    (x : ℂ)⁻¹ * weightedUpper a ((N : ℤ) + 1) *
      entranceFourierWeight a ((N : ℤ) + 1 + 1) *
        (q x ((N : ℤ) + 1) - q x ((N : ℤ) + 1 + 1))
  else 0

theorem hierarchy_sub (a : ℂ) (N : ℕ) (u v : ℕ → ℂ) (k : ℕ) :
    hierarchy a N (fun j => u j - v j) k = hierarchy a N u k - hierarchy a N v k := by
  unfold hierarchy
  have hu (j : ℕ) :
      (if k = j then FiniteEnergy.upper a j * (u (j + 1) - v (j + 1)) else 0) =
        (if k = j then FiniteEnergy.upper a j * u (j + 1) else 0) -
          (if k = j then FiniteEnergy.upper a j * v (j + 1) else 0) := by
    by_cases h : k = j <;> simp [h, mul_sub]
  have hl (j : ℕ) :
      (if k = j + 1 then FiniteEnergy.lower a j * (u j - v j) else 0) =
        (if k = j + 1 then FiniteEnergy.lower a j * u j else 0) -
          (if k = j + 1 then FiniteEnergy.lower a j * v j else 0) := by
    by_cases h : k = j + 1 <;> simp [h, mul_sub]
  simp_rw [hu, hl, Finset.sum_sub_distrib, mul_sub]
  ring

/-- The exact difference equation in Step 4, before taking norms. -/
theorem hasInhomogeneousDerivAt_finiteDifference
    {a : ℝ} (ha : 1 < a) {N : ℕ} {q : ℝ → Modes} {z : ℝ → ℕ → ℂ} {x : ℝ}
    (hx : 0 < x) (hq : HasMomentHierarchy a q) (hq0 : q x 0 = 1)
    (hz : HasInhomogeneousDerivAt a N (finiteEntranceSource a) z x) :
    HasInhomogeneousDerivAt a N (finiteBoundaryError a N q)
      (fun t k => z t k - projectModes (weightedMode a (q t)) k) x := by
  intro k hk
  let u := fun t => weightedMode (a : ℂ) (q t)
  have hzero : u x 0 = entranceFourierWeight a 0 := by simp [u, weightedMode, hq0]
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
  have hca : 1 < (a : ℂ).re := by simpa using ha
  have hproj := finite_hierarchy_eq_weightedRow hane N k hk (u x) hzero
  have hrec := weightedUpper_entrance hca ((k : ℤ) + 1)
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hrec
  have hdiff : HasDerivAt (fun t => z t k - projectModes (u t) k)
      ((homogeneousSlope a N x (z x) k + finiteEntranceSource a x k) -
        (I * (((k : ℤ) + 1 : ℤ) : ℂ) * u x ((k : ℤ) + 1) +
          (x : ℂ)⁻¹ * weightedRow a (u x) ((k : ℤ) + 1))) x :=
    (hz k hk).sub (hasDerivAt_weightedMode ha hq hx ((k : ℤ) + 1))
  convert hdiff using 1
  simp only [homogeneousSlope, hierarchy_sub, finiteEntranceSource, finiteBoundaryError,
    show ∀ k : ℕ, ↑((k : ℤ) + 1) = (k : ℂ) + 1 by simp]
  change _ = I * ((k : ℂ) + 1) * z x k + (x : ℂ)⁻¹ * hierarchy a N (z x) k +
    (x : ℂ)⁻¹ * entranceForcing a k -
      (I * ((k : ℂ) + 1) * projectModes (u x) k +
        (x : ℂ)⁻¹ * weightedRow a (u x) ((k : ℤ) + 1))
  have hl :
      (if k = N then (x : ℂ)⁻¹ * weightedUpper a ((N : ℤ) + 1) *
        entranceFourierWeight a ((N : ℤ) + 1 + 1) *
          (q x ((N : ℤ) + 1) - q x ((N : ℤ) + 1 + 1)) else 0) =
      (x : ℂ)⁻¹ * (hierarchy a N (projectModes (u x)) k + entranceForcing a k -
        weightedRow a (u x) ((k : ℤ) + 1)) := by
    rw [hproj]
    by_cases he : k = N
    · subst k
      simp only [ite_true, add_sub_cancel_left]
      simp only [projectModes, u, weightedMode, Int.natCast_add, Int.natCast_one]
      linear_combination (x : ℂ)⁻¹ * q x ((N : ℤ) + 1) * hrec
    · simp [he]
  rw [hl]
  ring

end SineBetaBKT.Fourier
