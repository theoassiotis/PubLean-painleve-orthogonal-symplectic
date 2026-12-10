module

public import ExchangeableArrays.CharacteristicCoefficientBounds
public import ExchangeableArrays.NewtonLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The lower elementary orders in (31) vanish after scaling by `N^n`. -/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace ExchangeableArrays

/-- The coefficient after extracting from the elementary statistic its own power
of the rank and its sign and factorial. -/
noncomputable def scaledCharacteristicCoefficient (N n l : ℕ) : ℝ :=
  characteristicCoefficient N n l / (N : ℝ) ^ (n - l) /
    ((-1 : ℝ) ^ l * (l.factorial : ℝ))

theorem characteristicXi_div_eq_sum_normalizedRowY {N : ℕ} (hN : 0 < N)
    (n : ℕ) (x : Fin N → ℝ) :
    characteristicXi N n x / (N : ℝ) ^ n =
      ∑ l ∈ range (n + 1), scaledCharacteristicCoefficient N n l * normalizedRowY x l := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold characteristicXi
  rw [sum_div]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.le_of_lt_succ (mem_range.mp hl)
  have hf : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero l)
  change characteristicCoefficient N n l * rowElementary x l / (N : ℝ) ^ n = _
  unfold scaledCharacteristicCoefficient normalizedRowY
  have hpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - l) * (N : ℝ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl']
  rw [hpow]
  field_simp [hN0, hf]

theorem tendsto_scaledCharacteristicCoefficient_of_lt {n l : ℕ} (hl : l < n) :
    Tendsto (fun N : ℕ => scaledCharacteristicCoefficient N n l) atTop (𝓝 0) := by
  let k := (n - l) / 2
  let d := n - l - k
  let C : ℝ := ((k + 1 : ℕ) : ℝ) * (l + k : ℕ) ^ n
  have hd : d ≠ 0 := by dsimp [d, k]; omega
  have ht : Tendsto (fun N : ℕ => C / (N : ℝ) ^ d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hd).comp tendsto_natCast_atTop_atTop)
  have hsmall : Tendsto (fun N : ℕ => characteristicCoefficient N n l / (N : ℝ) ^ (n - l))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_ge_atTop (max 1 l)] with N hN
    have hpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 l).trans hN)
    have hlN : l ≤ N := (le_max_right 1 l).trans hN
    have hm : 0 < (N : ℝ) := by exact_mod_cast hpos
    simp only [norm_div, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hm.le _)]
    calc
      _ ≤ C * (N : ℝ) ^ k / (N : ℝ) ^ (n - l) :=
        div_le_div_of_nonneg_right (abs_characteristicCoefficient_le N n l hpos hlN)
          (pow_nonneg hm.le _)
      _ = C / (N : ℝ) ^ d := by
        have hpow : (N : ℝ) ^ (n - l) = (N : ℝ) ^ k * (N : ℝ) ^ d := by
          rw [← pow_add, show k + d = n - l by dsimp [d, k]; omega]
        rw [hpow]
        field_simp [hm.ne']
  simpa [scaledCharacteristicCoefficient] using
    hsmall.div_const ((-1 : ℝ) ^ l * (l.factorial : ℝ))

theorem tendsto_scaledCharacteristicCoefficient_top (n : ℕ) :
    Tendsto (fun N : ℕ => scaledCharacteristicCoefficient N n n) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  simp [scaledCharacteristicCoefficient, characteristicCoefficient_top N n hN, hf]

/-- Once all lower signed elementary coefficients have limits, the real
characteristic-polynomial derivative has precisely the top-order limit. -/
theorem tendsto_normalized_characteristicXi {x : (N : ℕ) → Fin N → ℝ} {Y : ℕ → ℝ} (n : ℕ)
    (hY : ∀ l ≤ n, Tendsto (fun N : ℕ => normalizedRowY (x N) l) atTop (𝓝 (Y l))) :
    Tendsto (fun N : ℕ => characteristicXi N n (x N) / (N : ℝ) ^ n) atTop (𝓝 (Y n)) := by
  have hTerms (l : ℕ) (hl : l ∈ range (n + 1)) :
      Tendsto (fun N : ℕ => scaledCharacteristicCoefficient N n l * normalizedRowY (x N) l)
        atTop (𝓝 (if l = n then Y l else 0)) := by
    have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
    obtain hlt | heq := lt_or_eq_of_le hl'
    · simpa [hlt.ne] using (tendsto_scaledCharacteristicCoefficient_of_lt hlt).mul (hY l hl')
    · subst l
      simpa using (tendsto_scaledCharacteristicCoefficient_top n).mul (hY n le_rfl)
  have hs := tendsto_finsetSum (range (n + 1)) hTerms
  have hsum : (∑ l ∈ range (n + 1), if l = n then Y l else 0) = Y n := by simp
  rw [hsum] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (characteristicXi_div_eq_sum_normalizedRowY hN n (x N)).symm

end ExchangeableArrays
