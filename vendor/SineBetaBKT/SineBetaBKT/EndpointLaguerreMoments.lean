module

public import SineBetaBKT.EndpointLaplace

/-! The Laguerre endpoint weight has finite absolute polynomial moments. This
supplies the domination after rotating and rescaling Selberg endpoint clusters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace SineBetaBKT.Selberg.Corners

/-- The positive orthant in a finite real coordinate space. -/
def positiveOrthant (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Ioi 0)

def laguerreProductVolume (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => (volume : Measure ℝ))

/-- The unnormalized, real Laguerre weight from an endpoint of the cube. -/
def laguerreWeight {n : ℕ} (α γ : ℝ) (u : Fin n → ℝ) : ℝ :=
  (∏ i, Real.exp (-u i) * (u i) ^ (α-1)) *
    (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), |u i-u j| ^ γ)

private theorem integrable_polynomial_gamma {α : ℝ} (hα : 0 < α) (N : ℕ) :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) * t^(α-1)) * (1+t)^N) (Ioi 0) := by
  let f := fun t : ℝ => Real.exp (-t) * t^(α-1)
  let g := fun t : ℝ => Real.exp (-t) * t^((α-1)+(N : ℝ))
  have hf : IntegrableOn f (Ioi 0) := Real.GammaIntegral_convergent hα
  have hg : IntegrableOn g (Ioi 0) := by
    have h : (α-1)+(N : ℝ) = α+(N : ℝ)-1 := by ring
    simpa only [g, h] using Real.GammaIntegral_convergent (s := α+(N : ℝ)) (by positivity)
  apply ((hf.add hg).const_mul ((2 : ℝ)^N)).mono'
  · fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hpow : (1+t)^N ≤ (2:ℝ)^N * (1+t^N) := by
    by_cases h : t ≤ 1
    · calc
        _ ≤ (2:ℝ)^N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · have ht1 : 1 ≤ t := (not_le.mp h).le
      calc
        _ ≤ (2*t)^N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = (2:ℝ)^N * t^N := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have fg : g t = f t * t^N := by
    simp only [g, f, Real.rpow_add ht0, Real.rpow_natCast, mul_assoc]
  change ‖f t * (1+t)^N‖ ≤ (2:ℝ)^N * (f t + g t)
  have hft : 0 ≤ f t := by dsimp only [f]; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hft (by positivity)), fg]
  calc
    _ ≤ f t * ((2:ℝ)^N * (1+t^N)) := mul_le_mul_of_nonneg_left hpow hft
    _ = _ := by ring

/-- Mass, the first absolute moment, and higher polynomial moments are finite
on a rotated endpoint ray. A product of elementary Gamma majorants suffices. -/
theorem integrableOn_laguerreNormWeight {n : ℕ} {α γ : ℝ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hγ2 : γ ≤ 2) (d : ℕ) :
    IntegrableOn (fun u : Fin n → ℝ => ‖u‖^d * laguerreWeight α γ u)
      (positiveOrthant n) (laguerreProductVolume n) := by
  let N := d+2*n*n
  let f := fun t : ℝ => Real.exp (-t) * t^(α-1)
  change Integrable _ ((Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
    (Set.univ.pi (fun _ => Ioi (0:ℝ))))
  have hMaj : Integrable (fun u : Fin n → ℝ => ∏ i, f (u i) * (1+u i)^N)
      ((laguerreProductVolume n).restrict (positiveOrthant n)) := by
    change Integrable _ ((Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      (Set.univ.pi (fun _ => Ioi (0:ℝ))))
    rw [Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun _ => integrable_polynomial_gamma hα N)
  apply hMaj.mono'
  · unfold laguerreWeight
    fun_prop
  have hOrth : MeasurableSet (positiveOrthant n) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  filter_upwards [ae_restrict_mem hOrth] with u hu
  have hu' : ∀ i : Fin n, 0 < u i := by simpa [positiveOrthant] using hu
  have hu1 (i : Fin n) : 1 ≤ 1 + u i := by linarith [hu' i]
  let Q := ∏ i, (1+u i)
  have hQ1 : 1 ≤ Q := Finset.one_le_prod₀ (fun i _ => hu1 i)
  have hQ : 0 ≤ Q := zero_le_one.trans hQ1
  have hcoord (i : Fin n) : u i ≤ Q := by
    calc
      u i ≤ 1+u i := by linarith
      _ ≤ Q := by
        simpa only [Q, fun j => max_eq_left (hu1 j)] using
          (Finset.le_prod_max_one (Finset.mem_univ i) (fun j => 1+u j))
  have hnorm : ‖u‖ ≤ Q := (pi_norm_le_iff_of_nonneg hQ).mpr fun i => by
    rw [Real.norm_of_nonneg (hu' i).le]
    exact hcoord i
  have hdiff (i j : Fin n) : |u i-u j|^γ ≤ Q^2 := by
    have hle : |u i-u j| ≤ Q := abs_le.mpr ⟨by linarith [hcoord j, hu' i],
      by linarith [hcoord i, hu' j]⟩
    calc
      _ ≤ Q^γ := Real.rpow_le_rpow (abs_nonneg _) hle hγ
      _ ≤ Q^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 hγ2
      _ = _ := by norm_cast
  have hVN : 0 ≤ ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), |u i-u j|^γ := by
    exact Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  have hVB : (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), |u i-u j|^γ) ≤ (Q^2)^(n*n) := by
    calc
      _ ≤ ∏ _i : Fin n, (Q^2)^n := by
        apply Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
        intro i _
        let s : Finset (Fin n) := Finset.univ.filter (i < ·)
        calc
          s.prod (fun j => |u i-u j|^γ) ≤ s.prod (fun _ => Q^2) :=
            Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun j _ => hdiff i j)
          _ = (Q^2)^s.card := Finset.prod_const _
          _ ≤ (Q^2)^n := pow_le_pow_right₀ (one_le_pow₀ hQ1) (by simpa [s] using Finset.card_filter_le (s := Finset.univ) (i < ·))
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hFN : 0 ≤ ∏ i, f (u i) := Finset.prod_nonneg (fun i _ => by
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hu' i).le _))
  change ‖‖u‖^d * ((∏ i, f (u i)) * _)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hFN hVN))]
  calc
    _ ≤ Q^d * ((∏ i, f (u i)) * (Q^2)^(n*n)) := by gcongr
    _ = (∏ i, f (u i)) * Q^N := by
      rw [← pow_mul, mul_left_comm, ← pow_add]
      congr 2
      dsimp only [N]
      rw [Nat.mul_assoc]
    _ = _ := by rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]

end SineBetaBKT.Selberg.Corners
