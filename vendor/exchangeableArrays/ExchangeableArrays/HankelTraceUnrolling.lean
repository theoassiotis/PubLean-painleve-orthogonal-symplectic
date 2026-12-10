module

public import ExchangeableArrays.ShiftedHankel
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fin.Tuple.Basic

/-! The finite iteration in Lemma 4.14. Each word records the successive
translations of a trace index, before grouping words by multiplicity. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace ExchangeableArrays

noncomputable section

/-- The sum over words of length `i` in the allowed trace translations.
The total translation is added to the input index of `f`. -/
def hankelShiftWordSum {J R : Type*} [Fintype J] [CommSemiring R]
    (δ : J → ℕ) (c : J → R) (f : ℕ → R) (i r : ℕ) : R :=
  ∑ w : Fin i → J, (∏ p, c (w p)) * f (r + ∑ p, δ (w p))

@[simp] theorem hankelShiftWordSum_zero {J R : Type*} [Fintype J] [CommSemiring R]
    (δ : J → ℕ) (c : J → R) (f : ℕ → R) (r : ℕ) :
    hankelShiftWordSum δ c f 0 r = f r := by
  let : Unique (Fin 0 → J) :=
    ⟨⟨fun x => Fin.elim0 x⟩, fun f => funext fun x => Fin.elim0 x⟩
  simp [hankelShiftWordSum]

/-- Splitting off the first translation of the word. -/
theorem hankelShiftWordSum_succ {J R : Type*} [Fintype J] [CommSemiring R]
    (δ : J → ℕ) (c : J → R) (f : ℕ → R) (i r : ℕ) :
    hankelShiftWordSum δ c f (i+1) r =
      ∑ j, c j * hankelShiftWordSum δ c f i (r+δ j) := by
  classical
  unfold hankelShiftWordSum
  let e := Fin.consEquiv (fun _ : Fin (i+1) => J)
  rw [← Equiv.sum_comp e (fun w : Fin (i+1) → J =>
    (∏ p, c (w p)) * f (r + ∑ p, δ (w p))), Fintype.sum_prod_type]
  simp [e, Fin.prod_univ_succ, Fin.sum_univ_succ, Finset.mul_sum, Nat.add_assoc, mul_assoc]

/-- Cleared finite iteration of a higher-shift recurrence. At stage
`i < m` the forcing term has multiplier `a^(m-1-i)`. The last
sum consists exactly of the words for which no forcing term was chosen. -/
theorem hankelTrace_unroll_cleared {J R : Type*} [Fintype J] [CommSemiring R]
    (δ : J → ℕ) (c : J → R) (a : R) (D T : ℕ → R)
    (hrec : ∀ r, a*T (r+2) = D r + ∑ j, c j*T (r+2+δ j))
    (m r : ℕ) :
    a^m*T (r+2) =
      (∑ i ∈ range m, a^(m-1-i)*hankelShiftWordSum δ c D i r) +
      hankelShiftWordSum δ c (fun i => T (i+2)) m r := by
  let F : ℕ → R := fun i => T (i+2)
  have hStage (i r : ℕ) :
      a*hankelShiftWordSum δ c F i r =
        hankelShiftWordSum δ c D i r + hankelShiftWordSum δ c F (i+1) r := by
    induction i generalizing r with
    | zero =>
      simpa [F, hankelShiftWordSum_succ, Nat.add_right_comm] using hrec r
    | succ i ih =>
      rw [hankelShiftWordSum_succ δ c F i r, Finset.mul_sum,
        hankelShiftWordSum_succ δ c D i r, hankelShiftWordSum_succ δ c F (i+1) r,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm, ih, mul_add]
  change a^m*F r = _ + hankelShiftWordSum δ c F m r
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, Finset.mul_sum, hStage,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have he : m-i = (m-1-i)+1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [he, pow_succ', mul_assoc]


/-- The forcing term `Dᵣ` obtained by clearing the time denominator in (50). -/
def hankelTraceForcing {R : Type*} [CommRing R] (ψ : ℕ → R) (N : ℕ)
    (lam : HankelPartition) (s t₁ : R) (r : ℕ) : R :=
  (N : R)*((N : R)+s-1)*shiftedHankelTrace ψ N lam r -
  (N : R)*weightedShiftedHankelTrace ψ N lam r +
  ((N : R)*(1-2*(N : R)-2*s)+2*t₁)*shiftedHankelTrace ψ N lam (r+1) +
  (N : R)*weightedShiftedHankelTrace ψ N lam (r+1)

/-- One letter is an adjacent-time difference or the final time. -/
abbrev HankelTraceStep (k : ℕ) := {q : ℕ // q ∈ Finset.Icc 3 k} ⊕ Unit

/-- A letter translating by `q-2`, or by `k-1` for the final time. -/
def hankelTraceStepShift (k : ℕ) : HankelTraceStep k → ℕ :=
  Sum.elim (fun q => q.val - 2) (fun _ => k - 1)

/-- The coefficient paired with each translation of (50). -/
def hankelTraceStepCoefficient (k : ℕ) (τ : ℕ → ℂ) : HankelTraceStep k → ℂ :=
  Sum.elim (fun q => hankelTimeDifference τ q.val) (fun _ => (k : ℂ)*τ k)

private theorem sum_hankelTraceSteps (k r : ℕ) (hk : 2 ≤ k)
    (τ : ℕ → ℂ) (T : ℕ → ℂ) :
    (∑ j : HankelTraceStep k, hankelTraceStepCoefficient k τ j *
      T (r+2+hankelTraceStepShift k j)) =
      (∑ q ∈ Finset.Icc 3 k, hankelTimeDifference τ q*T (r+q)) +
        (k : ℂ)*τ k*T (r+k+1) := by
  rw [Fintype.sum_sum_type]
  simp only [hankelTraceStepShift, hankelTraceStepCoefficient, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique]
  have hEnd : r+2+(k-1) = r+k+1 := by omega
  rw [hEnd]
  congr 1
  rw [Finset.sum_subtype (Icc 3 k) (fun _ => Iff.rfl)
    (fun q => hankelTimeDifference τ q*T (r+q))]
  apply Finset.sum_congr rfl
  intro q _
  have hq := (Finset.mem_Icc.mp q.property).1
  rw [show r+2+(q.val-2) = r+q.val by omega]

/-- The scalar recurrence (47) in the time variables of the trace recurrence. -/
def HankelScalarTimeRecurrence (ψ : ℕ → ℂ) (N k : ℕ) (s : ℂ) (τ : ℕ → ℂ) : Prop :=
  ∀ γ : ℕ, ψ (γ+2) =
    ((N : ℂ)*((N : ℂ)+s-1-(γ : ℂ))/(2*(τ 1+τ 2)))*ψ γ +
    (((N : ℂ)*(2-2*(N : ℂ)-2*s+(γ : ℂ))/(2*(τ 1+τ 2)))+
      τ 1/(τ 1+τ 2))*ψ (γ+1) +
    (1/(2*(τ 1+τ 2)))*∑ q ∈ Finset.Icc 3 k, hankelTimeDifference τ q*ψ (γ+q) +
    ((k : ℂ)*τ k/(2*(τ 1+τ 2)))*ψ (γ+k+1)

/-- The checked trace recurrence with the denominator cleared and its higher
translations indexed by the same letters as the word expansion. -/
theorem shiftedHankelTrace_cleared_time_recurrence (ψ : ℕ → ℂ) (N k : ℕ)
    (hk : 2 ≤ k) (lam : HankelPartition) (s : ℂ) (τ : ℕ → ℂ)
    (hT : τ 1 + τ 2 ≠ 0) (hrec : HankelScalarTimeRecurrence ψ N k s τ) (r : ℕ) :
    let T := shiftedHankelTrace ψ N lam
    2*(τ 1+τ 2)*T (r+2) =
      hankelTraceForcing ψ N lam s (τ 1) r +
        ∑ j : HankelTraceStep k, hankelTraceStepCoefficient k τ j *
          T (r+2+hankelTraceStepShift k j) := by
  dsimp only
  rw [sum_hankelTraceSteps k r hk, hankelTraceForcing,
    shiftedHankelTrace_scalar_recurrence ψ N k lam s τ r hT hrec]
  field_simp
  ring

/-- The word-sum form of Lemma 4.14, before grouping by the number of
occurrences of the last letter and expanding the adjacent differences. -/
theorem shiftedHankelTrace_unroll_timeSteps (ψ : ℕ → ℂ) (N k : ℕ) (hk : 2 ≤ k)
    (s : ℂ) (τ : ℕ → ℂ) (hT : τ 1 + τ 2 ≠ 0)
    (hrec : HankelScalarTimeRecurrence ψ N k s τ) (m r : ℕ) :
    let T := shiftedHankelTrace ψ N emptyHankelPartition
    let D := hankelTraceForcing ψ N emptyHankelPartition s (τ 1)
    let δ := hankelTraceStepShift k
    let c := hankelTraceStepCoefficient k τ
    let a := 2*(τ 1+τ 2)
    a^m*T (r+2) =
      (∑ i ∈ range m, a^(m-1-i)*hankelShiftWordSum δ c D i r) +
        hankelShiftWordSum δ c (fun q => T (q+2)) m r := by
  exact hankelTrace_unroll_cleared _ _ _ _ _
    (shiftedHankelTrace_cleared_time_recurrence ψ N k hk emptyHankelPartition s τ hT hrec) m r


private theorem hankelShiftWordSum_single {R : Type*} [CommSemiring R]
    (δ : ℕ) (c : R) (f : ℕ → R) (i r : ℕ) :
    hankelShiftWordSum (fun _ : Unit => δ) (fun _ => c) f i r = c^i*f (r+i*δ) := by
  simp [hankelShiftWordSum]

private theorem sum_range_eq_first_add_Icc {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ range m, f i = f 0 + ∑ j ∈ Icc 2 m, f (j-1) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    apply Finset.sum_bij (fun i _ => i+2)
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
      exact ⟨j-2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      congr 1

private theorem unroll_forcing_div {R : Type*} [Field R] (a x : R) (ha : a ≠ 0)
    (m i : ℕ) (hi : i < m) :
    a^(m-1-i)*x/a^m = x/a^(i+1) := by
  have he : a^m = a^(m-1-i)*a^(i+1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he, mul_div_mul_left _ _ (pow_ne_zero _ ha)]

/-- The single-step form of (58), with the initial term split off and the
remaining terms indexed from two through `m`. -/
theorem hankelTrace_unroll_two (A b : ℂ) (hA : A ≠ 0) (D T : ℕ → ℂ)
    (hrec : ∀ r, 2*A*T (r+2) = D r + 2*b*T (r+3)) (m : ℕ) (hm : 0 < m) :
    T 2 = D 0/(2*A) +
      (∑ i ∈ Icc 2 m, D (i-1)*b^(i-1)/(2*A^i)) +
      b^m/A^m*T (m+2) := by
  have hRec' (r : ℕ) : 2*A*T (r+2) = D r +
      ∑ j : Unit, (2*b)*T (r+2+(fun _ : Unit => (1 : ℕ)) j) := by
    simpa [Nat.add_assoc] using hrec r
  have hh := hankelTrace_unroll_cleared (fun _ : Unit => 1) (fun _ => 2*b) (2*A) D T hRec' m 0
  simp only [hankelShiftWordSum_single, Nat.mul_one, zero_add] at hh
  have h2A : 2*A ≠ 0 := mul_ne_zero (by norm_num) hA
  have hterm (i : ℕ) (hi : i ∈ range m) :
      ((2*A)^(m-1-i)*((2*b)^i*D i))/(2*A)^m =
        D i*b^i/(2*A^(i+1)) := by
    rw [unroll_forcing_div (2*A) ((2*b)^i*D i) h2A m i (Finset.mem_range.mp hi)]
    rw [mul_pow (2 : ℂ) b, pow_succ' (2*A), mul_pow (2 : ℂ) A]
    have hden : 2*A*(2^i*A^i) = 2^i*(2*A^(i+1)) := by rw [pow_succ']; ring
    rw [hden, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero i (by norm_num : (2 : ℂ) ≠ 0))]
    rw [mul_comm (b^i)]
  have hrem : (2*b)^m*T (m+2)/(2*A)^m = b^m/A^m*T (m+2) := by
    rw [mul_pow, mul_pow, mul_assoc,
      mul_div_mul_left _ _ (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0))]
    ring
  have hSum : (∑ i ∈ range m, D i*b^i/(2*A^(i+1))) =
      D 0/(2*A) + ∑ i ∈ Icc 2 m, D (i-1)*b^(i-1)/(2*A^i) := by
    rw [sum_range_eq_first_add_Icc _ m hm]
    simp only [pow_zero, mul_one, zero_add, pow_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hi).1; omega : 1 ≤ i)]
  calc
    T 2 = (2*A)^m*T 2/(2*A)^m := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero m h2A)]
    _ = _ := by
      rw [hh, add_div, Finset.sum_div, Finset.sum_congr rfl hterm, hSum, hrem]

/-- Equation (58) written for the empty-partition shifted trace. -/
theorem shiftedHankelTrace_unroll_two (ψ : ℕ → ℂ) (N : ℕ) (s : ℂ) (τ : ℕ → ℂ)
    (hT : τ 1+τ 2 ≠ 0) (hrec : HankelScalarTimeRecurrence ψ N 2 s τ)
    (m : ℕ) (hm : 0 < m) :
    let T := shiftedHankelTrace ψ N emptyHankelPartition
    let D := hankelTraceForcing ψ N emptyHankelPartition s (τ 1)
    let A := τ 1+τ 2
    T 2 = D 0/(2*A) +
      (∑ i ∈ Icc 2 m, D (i-1)*(τ 2)^(i-1)/(2*A^i)) +
      (τ 2)^m/A^m*T (m+2) := by
  refine hankelTrace_unroll_two (τ 1+τ 2) (τ 2) hT _ _ ?_ m hm
  intro r
  have h := shiftedHankelTrace_cleared_time_recurrence ψ N 2 le_rfl emptyHankelPartition s τ hT hrec r
  dsimp only at h
  rw [sum_hankelTraceSteps 2 r le_rfl] at h
  have hEmpty : Icc 3 2 = (∅ : Finset ℕ) := by decide
  simpa only [hEmpty, sum_empty, zero_add, Nat.cast_ofNat, Nat.add_assoc] using h

/-- Equation (58) with the derivative of the determinant on the left,
under the entrywise higher-time differential identities. -/
theorem shiftedHankelHigherDeriv_unroll_two (ψ : ℂ → ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (s : ℂ) (τ : ℕ → ℂ) (hT : τ 1+τ 2 ≠ 0)
    (hrec : HankelScalarTimeRecurrence (ψ (τ 2)) N 2 s τ)
    (hψ : ∀ γ, HasDerivAt (fun u => ψ u γ) ((N : ℂ)⁻¹*ψ (τ 2) (γ+2)) (τ 2))
    (m : ℕ) (hm : 0 < m) :
    let T := shiftedHankelTrace (ψ (τ 2)) N emptyHankelPartition
    let D := hankelTraceForcing (ψ (τ 2)) N emptyHankelPartition s (τ 1)
    let A := τ 1+τ 2
    (N : ℂ)*deriv (fun u => shiftedHankelDet (ψ u) N emptyHankelPartition) (τ 2) =
      D 0/(2*A) + (∑ i ∈ Icc 2 m, D (i-1)*(τ 2)^(i-1)/(2*A^i)) +
        (τ 2)^m/A^m*T (m+2) := by
  dsimp only
  have h := hasDerivAt_shiftedHankelDet_of_shift_jets ψ N emptyHankelPartition 2 (τ 2) hψ
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [h.deriv, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact shiftedHankelTrace_unroll_two (ψ (τ 2)) N s τ hT hrec m hm

/-- The cleared higher-time derivative version of the word-sum identity.
The initial shift is `q-2`, as in the proof of Lemma 4.14. -/
theorem shiftedHankelHigherDeriv_unroll_timeSteps (ψ : ℂ → ℕ → ℂ)
    (N k : ℕ) (hN : 0 < N) (hk : 2 ≤ k) (q : ℕ) (hq : 2 ≤ q)
    (s : ℂ) (τ : ℕ → ℂ) (hT : τ 1+τ 2 ≠ 0)
    (hrec : HankelScalarTimeRecurrence (ψ (τ q)) N k s τ)
    (hψ : ∀ γ, HasDerivAt (fun u => ψ u γ) ((N : ℂ)⁻¹*ψ (τ q) (γ+q)) (τ q)) (m : ℕ) :
    let T := shiftedHankelTrace (ψ (τ q)) N emptyHankelPartition
    let D := hankelTraceForcing (ψ (τ q)) N emptyHankelPartition s (τ 1)
    let δ := hankelTraceStepShift k
    let c := hankelTraceStepCoefficient k τ
    let a := 2*(τ 1+τ 2)
    a^m*((N : ℂ)*deriv (fun u => shiftedHankelDet (ψ u) N emptyHankelPartition) (τ q)) =
      (∑ i ∈ range m, a^(m-1-i)*hankelShiftWordSum δ c D i (q-2)) +
        hankelShiftWordSum δ c (fun j => T (j+2)) m (q-2) := by
  dsimp only
  have h := hasDerivAt_shiftedHankelDet_of_shift_jets ψ N emptyHankelPartition q (τ q) hψ
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [h.deriv, ← mul_assoc (N : ℂ), mul_inv_cancel₀ hn, one_mul]
  have hword := shiftedHankelTrace_unroll_timeSteps (ψ (τ q)) N k hk s τ hT hrec m (q-2)
  rwa [show q-2+2 = q by omega] at hword


private def hankelShiftOperator {J R : Type*} [Fintype J] [CommSemiring R]
    (δ : J → ℕ) (c : J → R) : Module.End R (ℕ → R) where
  toFun f r := ∑ j, c j*f (r+δ j)
  map_add' f g := by
    funext r
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

@[simp] private theorem hankelShiftOperator_apply {J R : Type*} [Fintype J] [CommSemiring R]
    (δ : J → ℕ) (c : J → R) (f : ℕ → R) (r : ℕ) :
    hankelShiftOperator δ c f r = ∑ j, c j*f (r+δ j) := rfl

private theorem hankelShiftOperator_pow {J R : Type*} [Fintype J] [CommSemiring R]
    (δ : J → ℕ) (c : J → R) (f : ℕ → R) (i r : ℕ) :
    ((hankelShiftOperator δ c)^i) f r = hankelShiftWordSum δ c f i r := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, hankelShiftOperator_apply, hankelShiftWordSum_succ]
    simp only [ih]

/-- Group words by the number of final-time letters. The binomial factor
comes from the commuting final translation and adjacent-time operator. -/
theorem hankelShiftWordSum_groupLast {J R : Type*} [Fintype J] [CommSemiring R]
    (δ : J → ℕ) (c : J → R) (d : ℕ) (b : R) (f : ℕ → R) (i r : ℕ) :
    hankelShiftWordSum (Sum.elim δ (fun _ : Unit => d)) (Sum.elim c (fun _ => b)) f i r =
      ∑ j ∈ range (i+1), (i.choose j : R)*b^j*
        hankelShiftWordSum δ c f (i-j) (r+j*d) := by
  let L := hankelShiftOperator (fun _ : Unit => d) (fun _ => b)
  let A := hankelShiftOperator δ c
  have hAdd : hankelShiftOperator (Sum.elim δ (fun _ : Unit => d)) (Sum.elim c (fun _ => b)) =
      L+A := by
    apply LinearMap.ext
    intro g
    funext u
    simp [L, A, Fintype.sum_sum_type, add_comm]
  have hComm : Commute L A := by
    change L*A = A*L
    apply LinearMap.ext
    intro g
    funext u
    simp only [L, A, Module.End.mul_apply, hankelShiftOperator_apply, Fintype.sum_unique,
      Finset.mul_sum, mul_left_comm b, Nat.add_right_comm u]
  rw [← hankelShiftOperator_pow, hAdd, hComm.add_pow' i,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => i.choose j • (L^j*A^k))]
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    Module.End.natCast_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (L^j) ((A^(i-j)) f) r =
    b^j*hankelShiftWordSum δ c f (i-j) (r+j*d) by
      rw [show L = hankelShiftOperator (fun _ : Unit => d) (fun _ => b) from rfl,
        hankelShiftOperator_pow, hankelShiftWordSum_single,
        show A = hankelShiftOperator δ c from rfl, hankelShiftOperator_pow]]
  rw [mul_assoc]

/-- The binomially grouped word sum in the printed proof of Lemma 4.14.
Adjacent letters use `q∈[3,k]`, hence their translations `q-2` range
over `1,…,k-2`. The final letter has translation `k-1`. -/
def hankelTracePreMultinomialSum (k : ℕ) (τ : ℕ → ℂ) (f : ℕ → ℂ) (i r : ℕ) : ℂ :=
  ∑ j ∈ range (i+1), (i.choose j : ℂ)*((k : ℂ)*τ k)^j *
    ∑ w : Fin (i-j) → {q : ℕ // q ∈ Finset.Icc 3 k},
      (∏ p, hankelTimeDifference τ (w p).val) *
        f ((r+j*(k-1)) + ∑ p, ((w p).val-2))

theorem hankelShiftWordSum_eq_preMultinomialSum (k : ℕ) (τ : ℕ → ℂ)
    (f : ℕ → ℂ) (i r : ℕ) :
    hankelShiftWordSum (hankelTraceStepShift k) (hankelTraceStepCoefficient k τ) f i r =
      hankelTracePreMultinomialSum k τ f i r :=
  hankelShiftWordSum_groupLast _ _ _ _ f i r


@[simp] theorem hankelTracePreMultinomialSum_zero (k : ℕ) (τ : ℕ → ℂ)
    (f : ℕ → ℂ) (r : ℕ) :
    hankelTracePreMultinomialSum k τ f 0 r = f r := by
  rw [← hankelShiftWordSum_eq_preMultinomialSum, hankelShiftWordSum_zero]

/-- Lemma 4.14 in the binomially grouped word-sum form of its proof, with
the term at stage zero split out as in the paper. -/
theorem shiftedHankelHigherDeriv_unroll_preMultinomial (ψ : ℂ → ℕ → ℂ)
    (N k : ℕ) (hN : 0 < N) (hk : 2 ≤ k) (q : ℕ) (hq : 2 ≤ q)
    (s : ℂ) (τ : ℕ → ℂ) (hT : τ 1+τ 2 ≠ 0)
    (hrec : HankelScalarTimeRecurrence (ψ (τ q)) N k s τ)
    (hψ : ∀ γ, HasDerivAt (fun u => ψ u γ) ((N : ℂ)⁻¹*ψ (τ q) (γ+q)) (τ q))
    (m : ℕ) (hm : 0 < m) :
    let T := shiftedHankelTrace (ψ (τ q)) N emptyHankelPartition
    let D := hankelTraceForcing (ψ (τ q)) N emptyHankelPartition s (τ 1)
    let a := 2*(τ 1+τ 2)
    (N : ℂ)*deriv (fun u => shiftedHankelDet (ψ u) N emptyHankelPartition) (τ q) =
      D (q-2)/a +
      (∑ i ∈ Icc 2 m, (1/a^i)*hankelTracePreMultinomialSum k τ D (i-1) (q-2)) +
      (1/a^m)*hankelTracePreMultinomialSum k τ (fun j => T (j+2)) m (q-2) := by
  let T := shiftedHankelTrace (ψ (τ q)) N emptyHankelPartition
  let D := hankelTraceForcing (ψ (τ q)) N emptyHankelPartition s (τ 1)
  let a := 2*(τ 1+τ 2)
  let V := (N : ℂ)*deriv (fun u => shiftedHankelDet (ψ u) N emptyHankelPartition) (τ q)
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) hT
  have h := shiftedHankelHigherDeriv_unroll_timeSteps ψ N k hN hk q hq s τ hT hrec hψ m
  dsimp only at h
  simp_rw [hankelShiftWordSum_eq_preMultinomialSum] at h
  change a^m*V = (∑ i ∈ range m, a^(m-1-i)*hankelTracePreMultinomialSum k τ D i (q-2)) +
    hankelTracePreMultinomialSum k τ (fun j => T (j+2)) m (q-2) at h
  let f (i : ℕ) := (1/a^(i+1))*hankelTracePreMultinomialSum k τ D i (q-2)
  have hterm (i : ℕ) (hi : i ∈ range m) :
      a^(m-1-i)*hankelTracePreMultinomialSum k τ D i (q-2)/a^m = f i := by
    rw [unroll_forcing_div _ _ ha m i (Finset.mem_range.mp hi)]
    dsimp [f]
    ring
  have hSum : (∑ i ∈ range m, f i) = D (q-2)/a +
      ∑ i ∈ Icc 2 m, (1/a^i)*hankelTracePreMultinomialSum k τ D (i-1) (q-2) := by
    rw [sum_range_eq_first_add_Icc f m hm]
    simp only [f, zero_add, pow_one, hankelTracePreMultinomialSum_zero]
    have hBase : (1/a)*D (q-2) = D (q-2)/a := by ring
    rw [hBase]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hi).1; omega : 1 ≤ i)]
  change V = D (q-2)/a +
    (∑ i ∈ Icc 2 m, (1/a^i)*hankelTracePreMultinomialSum k τ D (i-1) (q-2)) +
    (1/a^m)*hankelTracePreMultinomialSum k τ (fun j => T (j+2)) m (q-2)
  calc
    V = a^m*V/a^m := by rw [mul_div_cancel_left₀ _ (pow_ne_zero m ha)]
    _ = _ := by
      rw [h, add_div, Finset.sum_div, Finset.sum_congr rfl hterm, hSum]
      ring

end

end ExchangeableArrays
