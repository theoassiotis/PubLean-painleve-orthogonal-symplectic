module

public import ExchangeableArrays.DerivativeAssignments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fintype

/-! The finite real characteristic-polynomial derivative in (33)–(36). -/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators

namespace ExchangeableArrays

/-- The odd derivative sites in an assignment of the Leibniz slots. -/
def oddDerivativeSites {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : Fin n → ι) : Finset ι :=
  univ.filter fun i => derivativeOrder a i % 2 = 1

/-- The product of sine factors in (33). -/
def sineCharacteristic {ι : Type*} [Fintype ι] (θ : ι → ℝ) (t : ℝ) : ℝ :=
  ∏ i, 2 * Real.sin ((θ i - t) / 2)

private theorem iteratedDeriv_sineFactor (θ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => 2 * Real.sin ((θ - t) / 2)) 0 =
      2 * (-(2 : ℝ)⁻¹) ^ n * iteratedDeriv n Real.sin (θ / 2) := by
  let g (t : ℝ) := Real.sin (t + θ / 2)
  have hg : ContDiff ℝ n g := Real.contDiff_sin.comp (by fun_prop)
  have hfun : (fun t : ℝ => 2 * Real.sin ((θ - t) / 2)) =
      fun t => 2 * g ((-(2 : ℝ)⁻¹) * t) := by
    funext t
    congr 2
    ring
  have hgscale : ContDiff ℝ n (fun t : ℝ => g ((-(2 : ℝ)⁻¹) * t)) :=
    hg.comp (show ContDiff ℝ n (fun t : ℝ => (-(2 : ℝ)⁻¹) * t) from by fun_prop)
  rw [hfun, iteratedDeriv_const_mul 2 hgscale.contDiffAt]
  have hscale := congrFun (iteratedDeriv_comp_const_mul hg (-(2 : ℝ)⁻¹)) 0
  simp only [mul_zero] at hscale
  rw [hscale, show iteratedDeriv n g 0 = iteratedDeriv n Real.sin (θ / 2) by
    simp [g, iteratedDeriv_comp_add_const]]
  ring

private theorem iteratedDeriv_sineFactor_normalized (θ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => 2 * Real.sin ((θ - t) / 2)) 0 =
      (2 : ℝ)⁻¹ ^ n * (2 * Real.sin (θ / 2)) * (-1) ^ ((n + 1) / 2) *
        (if n % 2 = 1 then Real.cos (θ / 2) / Real.sin (θ / 2) else 1) := by
  rw [iteratedDeriv_sineFactor, neg_pow]
  obtain h | h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  · have hn : n = 2 * (n / 2) := by omega
    have hn' : (n + 1) / 2 = n / 2 := by omega
    have hs : (-1 : ℝ) ^ n = 1 := by conv_lhs => rw [hn, pow_mul]; norm_num
    rw [hs, one_mul, ite_eq_right (by omega : n % 2 ≠ 1), mul_one, hn']
    have he := congrFun (Real.iteratedDeriv_even_sin (n / 2)) (θ / 2)
    rw [← hn] at he
    rw [he]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    ring
  · have hn : n = 2 * (n / 2) + 1 := by omega
    have hn' : (n + 1) / 2 = n / 2 + 1 := by omega
    have hs : (-1 : ℝ) ^ n = -1 := by conv_lhs => rw [hn, pow_succ, pow_mul]; norm_num
    rw [hs, ite_eq_left h, hn', pow_succ]
    have ho := congrFun (Real.iteratedDeriv_odd_sin (n / 2)) (θ / 2)
    rw [← hn] at ho
    rw [ho]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    field_simp

private theorem sum_sine_signIndex {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : Fin n → ι) :
    (∑ i, (derivativeOrder a i + 1) / 2) = (n + (oddDerivativeSites a).card) / 2 := by
  have hDouble (i : ι) : 2 * ((derivativeOrder a i + 1) / 2) =
      derivativeOrder a i + if derivativeOrder a i % 2 = 1 then 1 else 0 := by
    split <;> omega
  have hCount : (oddDerivativeSites a).card =
      ∑ i, if derivativeOrder a i % 2 = 1 then 1 else 0 := by
    rw [oddDerivativeSites, card_filter]
  have h := congrArg (fun f : ι → ℕ => ∑ i, f i) (funext hDouble)
  simp only [← mul_sum, sum_add_distrib, sum_derivativeOrder, ← hCount] at h
  omega

/-- Equations (34)–(36) before grouping odd-site sets by cardinality. A
slot assignment contributes the signed product of its odd-site cotangents. -/
theorem iteratedDeriv_sineCharacteristic_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (hθ : ∀ i, Real.sin (θ i / 2) ≠ 0) (n : ℕ) :
    iteratedDeriv n (sineCharacteristic θ) 0 =
      (2 : ℝ)⁻¹ ^ n * sineCharacteristic θ 0 *
        ∑ a : Fin n → ι, (-1 : ℝ) ^ ((n + (oddDerivativeSites a).card) / 2) *
          ∏ i ∈ oddDerivativeSites a, Real.cos (θ i / 2) / Real.sin (θ i / 2) := by
  unfold sineCharacteristic
  rw [iteratedDeriv_finsetProd_assignments _ (fun i => by fun_prop), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [iteratedDeriv_sineFactor_normalized _ (hθ _), prod_mul_distrib]
  rw [prod_pow_eq_pow_sum, sum_derivativeOrder, prod_pow_eq_pow_sum, sum_sine_signIndex, oddDerivativeSites,
    prod_filter]
  simp only [sub_zero]
  ac_rfl

/-- The assignment count in the multinomial coefficient of (32). -/
def derivativeAssignmentsWithOddSites {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (S : Finset ι) : Finset (Fin n → ι) :=
  univ.filter fun a => oddDerivativeSites a = S

theorem oddDerivativeSites_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : Fin n → ι) : (oddDerivativeSites a).card ≤ n := by
  rw [oddDerivativeSites, card_filter]
  exact (sum_le_sum fun i _ => by split <;> omega).trans_eq (sum_derivativeOrder a)

theorem oddDerivativeSites_card_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (a : Fin n → ι) : (oddDerivativeSites a).card % 2 = n % 2 := by
  have hDouble (i : ι) : 2 * ((derivativeOrder a i) / 2) +
      (if derivativeOrder a i % 2 = 1 then 1 else 0) = derivativeOrder a i := by
    split <;> omega
  have h := congrArg (fun f : ι → ℕ => ∑ i, f i) (funext hDouble)
  simp only [sum_add_distrib, ← mul_sum, sum_derivativeOrder, ← card_filter] at h
  change 2 * _ + (oddDerivativeSites a).card = n at h
  omega

private theorem oddDerivativeSites_permute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (σ : Equiv.Perm ι) (a : Fin n → ι) :
    oddDerivativeSites (σ ∘ a) = (oddDerivativeSites a).map σ.toEmbedding := by
  ext i
  rw [mem_map_equiv]
  have hi (k : Fin n) : (σ ∘ a) k = i ↔ a k = σ.symm i := by
    change σ (a k) = i ↔ a k = σ.symm i
    exact σ.eq_symm_apply.symm
  have hOrder : derivativeOrder (σ ∘ a) i = derivativeOrder a (σ.symm i) := by
    unfold derivativeOrder
    congr 1
    exact filter_congr fun k _ => hi k
  change i ∈ univ.filter (fun j => derivativeOrder (σ ∘ a) j % 2 = 1) ↔
    σ.symm i ∈ univ.filter (fun j => derivativeOrder a j % 2 = 1)
  rw [Finset.mem_filter, Finset.mem_filter, hOrder]
  simp

theorem card_derivativeAssignmentsWithOddSites_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) {S T : Finset ι} (hST : S.card = T.card) :
    (derivativeAssignmentsWithOddSites n S).card = (derivativeAssignmentsWithOddSites n T).card := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S T hST
  refine card_bij (fun a _ => σ ∘ a) ?_ ?_ ?_
  · intro a ha
    simp only [derivativeAssignmentsWithOddSites, mem_filter, mem_univ, true_and] at ha ⊢
    rw [oddDerivativeSites_permute, ha, hσ]
  · intro a _ b _ h
    funext j
    exact σ.injective (congrFun h j)
  · intro b hb
    refine ⟨σ.symm ∘ b, ?_, funext fun j => σ.apply_symm_apply (b j)⟩
    simp only [derivativeAssignmentsWithOddSites, mem_filter, mem_univ, true_and] at hb ⊢
    rw [oddDerivativeSites_permute, hb, ← hσ, map_map]
    simp

/-- Equation (32) using the initial `l` factors as the odd sites. -/
def characteristicCoefficient (N n l : ℕ) : ℝ :=
  if l ≤ N then (-1 : ℝ) ^ ((n + l) / 2) *
    ((derivativeAssignmentsWithOddSites n (univ.filter fun i : Fin N => i.val < l)).card : ℝ)
  else 0

/-- Equation (31), the elementary-polynomial combination in the real derivative. -/
def characteristicXi (N n : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∑ l ∈ range (n + 1), characteristicCoefficient N n l *
    ∑ S ∈ (univ : Finset (Fin N)).powersetCard l, ∏ i ∈ S, x i

theorem characteristicCoefficient_eq_of_card (N n l : ℕ) {S : Finset (Fin N)}
    (hS : S.card = l) : characteristicCoefficient N n l =
      (-1 : ℝ) ^ ((n + l) / 2) * (derivativeAssignmentsWithOddSites n S).card := by
  have hl : l ≤ N := by rw [← hS]; simpa using card_le_univ S
  rw [characteristicCoefficient, ite_eq_left hl]
  rw [card_derivativeAssignmentsWithOddSites_eq n (T := S)]
  rw [Fin.card_filter_val_lt, min_eq_right hl, hS]

theorem sum_oddDerivativeSites_eq_characteristicXi (N n : ℕ) (x : Fin N → ℝ) :
    (∑ a : Fin n → Fin N, (-1 : ℝ) ^ ((n + (oddDerivativeSites a).card) / 2) *
      ∏ i ∈ oddDerivativeSites a, x i) = characteristicXi N n x := by
  let B (S : Finset (Fin N)) : ℝ := (-1 : ℝ) ^ ((n + S.card) / 2) * ∏ i ∈ S, x i
  let A := (univ : Finset (Fin n → Fin N))
  change (∑ a ∈ A, B (oddDerivativeSites a)) = _
  calc
    _ = ∑ l ∈ range (n + 1), ∑ a ∈ A.filter (fun a => (oddDerivativeSites a).card = l),
        B (oddDerivativeSites a) :=
      (sum_fiberwise_of_maps_to (fun a _ => mem_range.mpr (Nat.lt_succ_of_le
        (oddDerivativeSites_card_le a))) _).symm
    _ = ∑ l ∈ range (n + 1), ∑ S ∈ (univ : Finset (Fin N)).powersetCard l,
        ∑ a ∈ derivativeAssignmentsWithOddSites n S, B S := by
      refine sum_congr rfl fun l _ => ?_
      have hmem (a : Fin n → Fin N) (ha : a ∈ A.filter (fun a => (oddDerivativeSites a).card = l)) :
          oddDerivativeSites a ∈ (univ : Finset (Fin N)).powersetCard l :=
        mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp ha).2⟩
      rw [← sum_fiberwise_of_maps_to hmem (fun a => B (oddDerivativeSites a))]
      refine sum_congr rfl fun S hS => ?_
      have hCard := (mem_powersetCard.mp hS).2
      have hFilter : (A.filter (fun a => (oddDerivativeSites a).card = l)).filter
          (fun a => oddDerivativeSites a = S) = derivativeAssignmentsWithOddSites n S := by
        ext a
        simp only [derivativeAssignmentsWithOddSites, A, mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨h ▸ hCard, h⟩⟩
      rw [hFilter]
      refine sum_congr rfl fun a ha => ?_
      rw [(mem_filter.mp ha).2]
    _ = _ := by
      unfold characteristicXi
      refine sum_congr rfl fun l _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hCard := (mem_powersetCard.mp hS).2
      rw [sum_const, nsmul_eq_mul, characteristicCoefficient_eq_of_card N n l hCard]
      dsimp only [B]
      rw [hCard]
      ac_rfl

/-- The finite real derivative formula with the paper's elementary-polynomial coefficients. -/
theorem iteratedDeriv_sineCharacteristic_zero_eq_characteristicXi {N : ℕ}
    (θ : Fin N → ℝ) (hθ : ∀ i, Real.sin (θ i / 2) ≠ 0) (n : ℕ) :
    iteratedDeriv n (sineCharacteristic θ) 0 =
      (2 : ℝ)⁻¹ ^ n * sineCharacteristic θ 0 *
        characteristicXi N n (fun i => Real.cos (θ i / 2) / Real.sin (θ i / 2)) := by
  rw [iteratedDeriv_sineCharacteristic_zero θ hθ n, sum_oddDerivativeSites_eq_characteristicXi]

end ExchangeableArrays
