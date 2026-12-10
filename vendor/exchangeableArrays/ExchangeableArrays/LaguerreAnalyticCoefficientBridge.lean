module

public import ExchangeableArrays.LaguerreAnalyticHankel
public import ExchangeableArrays.HankelTwoTimeCoefficients
public import Mathlib.Algebra.MvPolynomial.Derivation

/-! Actual coordinate derivatives of the summed higher-time expansions. -/

@[expose] public section

noncomputable section

namespace ExchangeableArrays

open MvPowerSeries

/-- Differentiate in coordinate `j` with every other entry of the tuple fixed. -/
def laguerreCoordinateDeriv {l : ℕ} (j : Fin l) (f : (Fin l → ℂ) → ℂ)
    (z : Fin l → ℂ) : ℂ :=
  deriv (fun u => f (Function.update z j u)) (z j)

/-- Polynomials in the scalar Hankel entries and the higher times. -/
abbrev LaguerreTimePolynomial (l : ℕ) := MvPolynomial (ℕ ⊕ Fin l) ℂ

/-- The variable for a Hankel entry. -/
def laguerreTimeEntry {l : ℕ} (m : ℕ) : LaguerreTimePolynomial l :=
  MvPolynomial.X (Sum.inl m)

/-- The variable for the higher time with paper index `j+2`. -/
def laguerreTimeVariable {l : ℕ} (j : Fin l) : LaguerreTimePolynomial l :=
  MvPolynomial.X (Sum.inr j)

/-- The higher-time derivative acts by normalized shifts on entry variables and by the
usual partial derivative on the time variables. -/
def laguerreTimeDerivation {l : ℕ} (N : ℕ) (j : Fin l) :
    Derivation ℂ (LaguerreTimePolynomial l) (LaguerreTimePolynomial l) :=
  MvPolynomial.mkDerivation ℂ (Sum.elim
    (fun m => MvPolynomial.C ((N : ℂ)⁻¹) * laguerreTimeEntry (m + (j.val + 2)))
    (fun k => if k = j then 1 else 0))

@[simp] theorem laguerreTimeDerivation_entry {l N : ℕ} (j : Fin l) (m : ℕ) :
    laguerreTimeDerivation N j (laguerreTimeEntry m) =
      MvPolynomial.C ((N : ℂ)⁻¹) * laguerreTimeEntry (m + (j.val + 2)) := by
  simp [laguerreTimeDerivation, laguerreTimeEntry]

@[simp] theorem laguerreTimeDerivation_variable {l N : ℕ} (j k : Fin l) :
    laguerreTimeDerivation N j (laguerreTimeVariable k) = if k = j then 1 else 0 := by
  simp [laguerreTimeDerivation, laguerreTimeVariable]

/-- Evaluate the entries as summed higher-time series and the time variables at `z`. -/
def laguerreTimeAnalyticEval (l N d : ℕ) (t : ℂ) (z : Fin l → ℂ) :
    LaguerreTimePolynomial l →+* ℂ :=
  MvPolynomial.eval (Sum.elim (fun m => integerLaguerreSeries l N d m t z) z)

/-- Evaluate the entries as formal jets and the time variables as formal indeterminates. -/
def laguerreTimeFormalEval (l N d : ℕ) (t : ℂ) :
    LaguerreTimePolynomial l →ₐ[ℂ] MvPowerSeries (Fin l) ℂ :=
  MvPolynomial.aeval (Sum.elim (fun m => integerLaguerreJet l N d m t) X)

@[simp] theorem laguerreTimeAnalyticEval_C (l N d : ℕ) (t c : ℂ) (z : Fin l → ℂ) :
    laguerreTimeAnalyticEval l N d t z (MvPolynomial.C c) = c :=
  MvPolynomial.eval_C c

@[simp] theorem laguerreTimeFormalEval_C (l N d : ℕ) (t c : ℂ) :
    laguerreTimeFormalEval l N d t (MvPolynomial.C c) = C c :=
  MvPolynomial.aeval_C _ c

@[simp] theorem laguerreTimeAnalyticEval_entry (l N d m : ℕ) (t : ℂ) (z : Fin l → ℂ) :
    laguerreTimeAnalyticEval l N d t z (laguerreTimeEntry m) =
      integerLaguerreSeries l N d m t z :=
  MvPolynomial.eval_X (Sum.inl m)

@[simp] theorem laguerreTimeFormalEval_entry (l N d m : ℕ) (t : ℂ) :
    laguerreTimeFormalEval l N d t (laguerreTimeEntry m) = integerLaguerreJet l N d m t :=
  MvPolynomial.aeval_X _ (Sum.inl m)

@[simp] theorem laguerreTimeAnalyticEval_variable (l N d : ℕ) (t : ℂ) (z : Fin l → ℂ)
    (j : Fin l) : laguerreTimeAnalyticEval l N d t z (laguerreTimeVariable j) = z j :=
  MvPolynomial.eval_X (Sum.inr j)

@[simp] theorem laguerreTimeFormalEval_variable (l N d : ℕ) (t : ℂ) (j : Fin l) :
    laguerreTimeFormalEval l N d t (laguerreTimeVariable j) = X j :=
  MvPolynomial.aeval_X _ (Sum.inr j)

private theorem series_zero (l N d m : ℕ) (t : ℂ) :
    integerLaguerreSeries l N d m t 0 = constantCoeff (integerLaguerreJet l N d m t) := by
  rw [integerLaguerreSeries, tsum_eq_single 0, ← coeff_zero_eq_constantCoeff]
  · simp
  · intro α hα
    obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
      by_contra! h
      exact hα (Finsupp.ext h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hk]

private theorem hasDerivAt_laguerreTimeAnalyticEval_X
    (l N d : ℕ) (hN : 0 < N) (t : ℂ) (z : Fin l → ℂ) (j : Fin l) (m : ℕ ⊕ Fin l) :
    HasDerivAt (fun u => laguerreTimeAnalyticEval l N d t (Function.update z j u)
        (MvPolynomial.X m))
      (laguerreTimeAnalyticEval l N d t z (laguerreTimeDerivation N j (MvPolynomial.X m)))
      (z j) := by
  cases m with
  | inl m =>
    change HasDerivAt
      (fun u => laguerreTimeAnalyticEval l N d t (Function.update z j u) (laguerreTimeEntry m))
      (laguerreTimeAnalyticEval l N d t z (laguerreTimeDerivation N j (laguerreTimeEntry m))) (z j)
    simpa only [laguerreTimeDerivation_entry, map_mul, laguerreTimeAnalyticEval_C,
      laguerreTimeAnalyticEval_entry] using hasDerivAt_integerLaguerreSeries_update l N d m hN t z j
  | inr k =>
    change HasDerivAt
      (fun u => laguerreTimeAnalyticEval l N d t (Function.update z j u) (laguerreTimeVariable k))
      (laguerreTimeAnalyticEval l N d t z (laguerreTimeDerivation N j (laguerreTimeVariable k))) (z j)
    simp only [laguerreTimeAnalyticEval_variable, laguerreTimeDerivation_variable]
    by_cases hkj : k = j
    · subst k
      simpa only [ite_true, map_one, Function.update_self] using hasDerivAt_id' (z j)
    · simpa only [ite_eq_right hkj, map_zero, Function.update_of_ne hkj] using
        hasDerivAt_const (z j) (z k)

theorem hasDerivAt_laguerreTimeAnalyticEval (l N d : ℕ) (hN : 0 < N) (t : ℂ)
    (z : Fin l → ℂ) (j : Fin l) (P : LaguerreTimePolynomial l) :
    HasDerivAt (fun u => laguerreTimeAnalyticEval l N d t (Function.update z j u) P)
      (laguerreTimeAnalyticEval l N d t z (laguerreTimeDerivation N j P)) (z j) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (z j) c
  | add P Q hP hQ => simpa only [map_add] using hP.fun_add hQ
  | mul_X P m hP =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    simpa only [Function.update_eq_self, mul_comm, add_comm] using
      hP.fun_mul (hasDerivAt_laguerreTimeAnalyticEval_X l N d hN t z j m)

theorem laguerreCoordinateDeriv_laguerreTimeAnalyticEval (l N d : ℕ) (hN : 0 < N) (t : ℂ)
    (j : Fin l) (P : LaguerreTimePolynomial l) :
    laguerreCoordinateDeriv j (fun z => laguerreTimeAnalyticEval l N d t z P) =
      fun z => laguerreTimeAnalyticEval l N d t z (laguerreTimeDerivation N j P) := by
  funext z
  exact (hasDerivAt_laguerreTimeAnalyticEval l N d hN t z j P).deriv

private theorem pderiv_laguerreTimeFormalEval_X (l N d : ℕ) (hN : 0 < N) (t : ℂ)
    (j : Fin l) (m : ℕ ⊕ Fin l) :
    pderiv j (laguerreTimeFormalEval l N d t (MvPolynomial.X m)) =
      laguerreTimeFormalEval l N d t (laguerreTimeDerivation N j (MvPolynomial.X m)) := by
  cases m with
  | inl m =>
    change pderiv j (laguerreTimeFormalEval l N d t (laguerreTimeEntry m)) =
      laguerreTimeFormalEval l N d t (laguerreTimeDerivation N j (laguerreTimeEntry m))
    simpa only [laguerreTimeFormalEval_entry, laguerreTimeDerivation_entry, map_mul,
      laguerreTimeFormalEval_C] using pderiv_integerLaguerreJet l N d m hN t j
  | inr k =>
    change pderiv j (laguerreTimeFormalEval l N d t (laguerreTimeVariable k)) =
      laguerreTimeFormalEval l N d t (laguerreTimeDerivation N j (laguerreTimeVariable k))
    simp only [laguerreTimeFormalEval_variable, laguerreTimeDerivation_variable]
    by_cases hkj : k = j
    · subst k
      simp
    · simp [hkj, pderiv_X_of_ne]

theorem pderiv_laguerreTimeFormalEval (l N d : ℕ) (hN : 0 < N) (t : ℂ)
    (j : Fin l) (P : LaguerreTimePolynomial l) :
    pderiv j (laguerreTimeFormalEval l N d t P) =
      laguerreTimeFormalEval l N d t (laguerreTimeDerivation N j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P m hP =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hP,
      pderiv_laguerreTimeFormalEval_X l N d hN t j m]

private theorem laguerreTimeAnalyticEval_zero (l N d : ℕ) (t : ℂ)
    (P : LaguerreTimePolynomial l) :
    laguerreTimeAnalyticEval l N d t 0 P = constantCoeff (laguerreTimeFormalEval l N d t P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [laguerreTimeAnalyticEval_C, laguerreTimeFormalEval_C, constantCoeff_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P m hP =>
    have hX : laguerreTimeAnalyticEval l N d t 0 (MvPolynomial.X m) =
        constantCoeff (laguerreTimeFormalEval l N d t (MvPolynomial.X m)) := by
      cases m with
      | inl m =>
        change laguerreTimeAnalyticEval l N d t 0 (laguerreTimeEntry m) =
          constantCoeff (laguerreTimeFormalEval l N d t (laguerreTimeEntry m))
        rw [laguerreTimeAnalyticEval_entry, laguerreTimeFormalEval_entry]
        exact series_zero l N d m t
      | inr k =>
        change laguerreTimeAnalyticEval l N d t 0 (laguerreTimeVariable k) =
          constantCoeff (laguerreTimeFormalEval l N d t (laguerreTimeVariable k))
        rw [laguerreTimeAnalyticEval_variable, laguerreTimeFormalEval_variable]
        exact (constantCoeff_X k).symm
    simp only [map_mul, hP, hX]

theorem map_shiftedHankelMatrix {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    f.mapMatrix (shiftedHankelMatrix ψ N lam h) =
      shiftedHankelMatrix (fun m => f (ψ m)) N lam h := by
  by_cases hlen : lam.length ≤ N
  · ext i j
    simp only [shiftedHankelMatrix, ite_eq_left hlen, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply]
  · simp [shiftedHankelMatrix, hlen]

theorem map_weightedShiftedHankelMatrix {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    f.mapMatrix (weightedShiftedHankelMatrix ψ N lam h) =
      weightedShiftedHankelMatrix (fun m => f (ψ m)) N lam h := by
  by_cases hlen : lam.length ≤ N
  · ext i j
    simp only [weightedShiftedHankelMatrix, ite_eq_left hlen, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, map_mul, map_natCast]
  · simp [weightedShiftedHankelMatrix, hlen]

/-- Ring homomorphisms preserve the shifted determinant and its partition-length cutoff. -/
theorem map_shiftedHankelDet {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) :
    f (shiftedHankelDet ψ N lam) = shiftedHankelDet (fun m => f (ψ m)) N lam := by
  by_cases h : lam.length ≤ N
  · simp only [shiftedHankelDet, ite_eq_left h, RingHom.map_det, map_shiftedHankelMatrix]
  · simp [shiftedHankelDet, h]

private theorem map_adjugate_mul_trace {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {N : ℕ} (A B : Matrix (Fin N) (Fin N) R) :
    f (A.adjugate * B).trace = ((f.mapMatrix A).adjugate * f.mapMatrix B).trace := by
  rw [AddMonoidHom.map_trace, Matrix.map_mul, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  rfl

theorem map_shiftedHankelTrace {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    f (shiftedHankelTrace ψ N lam h) = shiftedHankelTrace (fun m => f (ψ m)) N lam h := by
  simp only [shiftedHankelTrace, map_adjugate_mul_trace, map_shiftedHankelMatrix]

theorem map_weightedShiftedHankelTrace {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    f (weightedShiftedHankelTrace ψ N lam h) =
      weightedShiftedHankelTrace (fun m => f (ψ m)) N lam h := by
  simp only [weightedShiftedHankelTrace, map_adjugate_mul_trace, map_shiftedHankelMatrix,
    map_weightedShiftedHankelMatrix]

theorem map_hankelTraceForcing {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (s t : R) (r : ℕ) :
    f (hankelTraceForcing ψ N lam s t r) =
      hankelTraceForcing (fun m => f (ψ m)) N lam (f s) (f t) r := by
  simp only [hankelTraceForcing, map_add, map_sub, map_mul, map_natCast, map_one, map_ofNat,
    map_shiftedHankelTrace, map_weightedShiftedHankelTrace]

@[simp] theorem laguerreTimeAnalyticEval_shiftedHankelDet (l N d : ℕ) (t : ℂ)
    (z : Fin l → ℂ) (lam : HankelPartition) :
    laguerreTimeAnalyticEval l N d t z (shiftedHankelDet laguerreTimeEntry N lam) =
      integerLaguerreAnalyticHankel l N d lam t z := by
  rw [map_shiftedHankelDet]
  simp only [laguerreTimeAnalyticEval_entry, integerLaguerreAnalyticHankel]

@[simp] theorem laguerreTimeFormalEval_shiftedHankelDet (l N d : ℕ) (t : ℂ)
    (lam : HankelPartition) :
    laguerreTimeFormalEval l N d t (shiftedHankelDet laguerreTimeEntry N lam) =
      shiftedHankelDet (fun m => integerLaguerreJet l N d m t) N lam := by
  rw [← AlgHom.coe_toRingHom, map_shiftedHankelDet]
  simp only [AlgHom.coe_toRingHom, laguerreTimeFormalEval_entry]

@[simp] theorem laguerreTimeAnalyticEval_shiftedHankelTrace (l N d : ℕ) (t : ℂ)
    (z : Fin l → ℂ) (lam : HankelPartition) (h : ℕ) :
    laguerreTimeAnalyticEval l N d t z (shiftedHankelTrace laguerreTimeEntry N lam h) =
      shiftedHankelTrace (fun m => integerLaguerreSeries l N d m t z) N lam h := by
  rw [map_shiftedHankelTrace]
  simp only [laguerreTimeAnalyticEval_entry]

@[simp] theorem laguerreTimeFormalEval_shiftedHankelTrace (l N d : ℕ) (t : ℂ)
    (lam : HankelPartition) (h : ℕ) :
    laguerreTimeFormalEval l N d t (shiftedHankelTrace laguerreTimeEntry N lam h) =
      shiftedHankelTrace (fun m => integerLaguerreJet l N d m t) N lam h := by
  rw [← AlgHom.coe_toRingHom, map_shiftedHankelTrace]
  simp only [AlgHom.coe_toRingHom, laguerreTimeFormalEval_entry]

@[simp] theorem laguerreTimeAnalyticEval_weightedShiftedHankelTrace (l N d : ℕ) (t : ℂ)
    (z : Fin l → ℂ) (lam : HankelPartition) (h : ℕ) :
    laguerreTimeAnalyticEval l N d t z (weightedShiftedHankelTrace laguerreTimeEntry N lam h) =
      weightedShiftedHankelTrace (fun m => integerLaguerreSeries l N d m t z) N lam h := by
  rw [map_weightedShiftedHankelTrace]
  simp only [laguerreTimeAnalyticEval_entry]

@[simp] theorem laguerreTimeFormalEval_weightedShiftedHankelTrace (l N d : ℕ) (t : ℂ)
    (lam : HankelPartition) (h : ℕ) :
    laguerreTimeFormalEval l N d t (weightedShiftedHankelTrace laguerreTimeEntry N lam h) =
      weightedShiftedHankelTrace (fun m => integerLaguerreJet l N d m t) N lam h := by
  rw [← AlgHom.coe_toRingHom, map_weightedShiftedHankelTrace]
  simp only [AlgHom.coe_toRingHom, laguerreTimeFormalEval_entry]

/-- Apply the coordinate derivatives in the listed order. -/
def laguerreCoordinateDerivs {l : ℕ} :
    List (Fin l) → ((Fin l → ℂ) → ℂ) → (Fin l → ℂ) → ℂ
  | [], f => f
  | j :: js, f => laguerreCoordinateDerivs js (laguerreCoordinateDeriv j f)

/-- The multidegree of a list of higher-time derivatives. -/
def laguerreCoordinateOrder {l : ℕ} (marks : List (Fin l)) : Fin l →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => marks.count j)

@[simp] theorem laguerreCoordinateOrder_apply {l : ℕ} (marks : List (Fin l)) (j : Fin l) :
    laguerreCoordinateOrder marks j = marks.count j := rfl

private theorem laguerreCoordinateOrder_cons {l : ℕ} (j : Fin l) (js : List (Fin l)) :
    laguerreCoordinateOrder (j :: js) = laguerreCoordinateOrder js + Finsupp.single j 1 := by
  ext i
  by_cases hij : j = i
  · subst i
    simp
  · simp [hij]

private def factorialCoeff {l : ℕ} (α : Fin l →₀ ℕ) (f : MvPowerSeries (Fin l) ℂ) : ℂ :=
  (∏ j : Fin l, ((α j).factorial : ℂ)) * coeff α f

private theorem factorialCoeff_pderiv {l : ℕ} (α : Fin l →₀ ℕ) (j : Fin l)
    (f : MvPowerSeries (Fin l) ℂ) :
    factorialCoeff α (pderiv j f) = factorialCoeff (α + Finsupp.single j 1) f := by
  let p (i : Fin l) : ℂ := ((α i).factorial : ℂ)
  let q (i : Fin l) : ℂ := (((α + Finsupp.single j 1 : Fin l →₀ ℕ) i).factorial : ℂ)
  have hprod : (∏ i, q i) = ((α j : ℂ) + 1) * ∏ i, p i := by
    rw [← Finset.mul_prod_erase _ q (Finset.mem_univ j), ← Finset.mul_prod_erase _ p
      (Finset.mem_univ j)]
    have he : (∏ i ∈ Finset.univ.erase j, q i) = ∏ i ∈ Finset.univ.erase j, p i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hji : j ≠ i := (Finset.ne_of_mem_erase hi).symm
      simp [q, p, Finsupp.single_apply, hji]
    rw [he]
    simp only [q, p, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
  unfold factorialCoeff
  rw [coeff_pderiv, hprod]
  ring

private theorem coordinateDerivs_analyticEval_at_zero (l N d : ℕ) (hN : 0 < N) (t : ℂ)
    (marks : List (Fin l)) (P : LaguerreTimePolynomial l) :
    laguerreCoordinateDerivs marks (fun z => laguerreTimeAnalyticEval l N d t z P) 0 =
      factorialCoeff (laguerreCoordinateOrder marks) (laguerreTimeFormalEval l N d t P) := by
  induction marks generalizing P with
  | nil =>
    have hz : laguerreCoordinateOrder ([] : List (Fin l)) = 0 := by ext i; simp
    simp only [laguerreCoordinateDerivs, hz, factorialCoeff, Finsupp.zero_apply,
      Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, one_mul,
      coeff_zero_eq_constantCoeff, laguerreTimeAnalyticEval_zero]
  | cons j js ih =>
    rw [laguerreCoordinateDerivs, laguerreCoordinateDeriv_laguerreTimeAnalyticEval l N d hN t, ih,
      ← pderiv_laguerreTimeFormalEval l N d hN t, factorialCoeff_pderiv, laguerreCoordinateOrder_cons]

/-- The mixed higher-time derivative of a shifted analytic Hankel determinant at zero is
its formal coefficient multiplied by one factorial per coordinate, as in (52)–(53). -/
theorem laguerreCoordinateDerivs_integerLaguerreAnalyticHankel_at_zero
    (l N d : ℕ) (hN : 0 < N) (lam : HankelPartition) (t : ℂ) (marks : List (Fin l)) :
    laguerreCoordinateDerivs marks (integerLaguerreAnalyticHankel l N d lam t) 0 =
      (∏ j : Fin l, ((marks.count j).factorial : ℂ)) * coeff (laguerreCoordinateOrder marks)
        (shiftedHankelDet (fun m => integerLaguerreJet l N d m t) N lam) := by
  simpa only [laguerreTimeAnalyticEval_shiftedHankelDet, factorialCoeff, laguerreCoordinateOrder_apply,
    laguerreTimeFormalEval_shiftedHankelDet] using coordinateDerivs_analyticEval_at_zero l N d hN t marks
      (shiftedHankelDet laguerreTimeEntry N lam)

/-- A coordinate list for a prescribed multidegree, read from the last time down to the second. -/
def laguerreCoordinateMarks {l : ℕ} (α : Fin l →₀ ℕ) : List (Fin l) :=
  (List.finRange l).reverse.flatMap (fun j => List.replicate (α j) j)

private theorem count_flatMap_replicate {l : ℕ} (n : Fin l → ℕ) (j : Fin l)
    (js : List (Fin l)) (h : js.Nodup) :
    (js.flatMap fun i => List.replicate (n i) i).count j = if j ∈ js then n j else 0 := by
  induction js with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp h
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hs]
    by_cases hij : i = j
    · subst i
      simp [hi]
    · simp [hij, Ne.symm hij]

@[simp] theorem laguerreCoordinateMarks_count {l : ℕ} (α : Fin l →₀ ℕ) (j : Fin l) :
    (laguerreCoordinateMarks α).count j = α j := by
  rw [laguerreCoordinateMarks, count_flatMap_replicate _ _ _ (List.nodup_reverse.mpr (List.nodup_finRange l))]
  simp

@[simp] theorem laguerreCoordinateOrder_marks {l : ℕ} (α : Fin l →₀ ℕ) :
    laguerreCoordinateOrder (laguerreCoordinateMarks α) = α := by
  ext j
  simp

/-- Coordinate derivatives at zero recover the factorial-scaled formal coefficient of a
polynomial in both entries and times. -/
theorem laguerreCoordinateDerivs_laguerreTimeAnalyticEval_at_zero
    (l N d : ℕ) (hN : 0 < N) (t : ℂ) (marks : List (Fin l)) (P : LaguerreTimePolynomial l) :
    laguerreCoordinateDerivs marks (fun z => laguerreTimeAnalyticEval l N d t z P) 0 =
      (∏ j : Fin l, ((marks.count j).factorial : ℂ)) *
        coeff (laguerreCoordinateOrder marks) (laguerreTimeFormalEval l N d t P) := by
  simpa only [factorialCoeff, laguerreCoordinateOrder_apply] using
    coordinateDerivs_analyticEval_at_zero l N d hN t marks P

/-- An identity between analytic evaluations at all higher-time tuples remains an identity
between their formal evaluations. -/
theorem formalEval_eq_of_forall_analyticEval (l N d : ℕ) (hN : 0 < N) (t : ℂ)
    (P Q : LaguerreTimePolynomial l)
    (h : ∀ z, laguerreTimeAnalyticEval l N d t z P = laguerreTimeAnalyticEval l N d t z Q) :
    laguerreTimeFormalEval l N d t P = laguerreTimeFormalEval l N d t Q := by
  apply MvPowerSeries.ext
  intro α
  have hder := congrArg
    (fun f : (Fin l → ℂ) → ℂ => laguerreCoordinateDerivs (laguerreCoordinateMarks α) f 0)
    (funext h)
  have hcoeff :
      (∏ j : Fin l, ((α j).factorial : ℂ)) * coeff α (laguerreTimeFormalEval l N d t P) =
        (∏ j : Fin l, ((α j).factorial : ℂ)) * coeff α (laguerreTimeFormalEval l N d t Q) := by
    simpa only [laguerreCoordinateDerivs_laguerreTimeAnalyticEval_at_zero l N d hN t,
      laguerreCoordinateMarks_count, laguerreCoordinateOrder_marks] using hder
  have hfact : (∏ j : Fin l, ((α j).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by
      exact_mod_cast Nat.factorial_ne_zero (α j)
  exact mul_left_cancel₀ hfact hcoeff

/-- Mixed derivatives at a prescribed multidegree, indexed as in (53). -/
theorem laguerreCoordinateDerivs_integerLaguerreAnalyticHankel_multiIndex
    (l N d : ℕ) (hN : 0 < N) (lam : HankelPartition) (t : ℂ) (α : Fin l →₀ ℕ) :
    laguerreCoordinateDerivs (laguerreCoordinateMarks α)
      (integerLaguerreAnalyticHankel l N d lam t) 0 =
      (∏ j : Fin l, ((α j).factorial : ℂ)) * coeff α
        (shiftedHankelDet (fun m => integerLaguerreJet l N d m t) N lam) := by
  simpa only [laguerreCoordinateMarks_count, laguerreCoordinateOrder_marks] using
    laguerreCoordinateDerivs_integerLaguerreAnalyticHankel_at_zero l N d hN lam t
      (laguerreCoordinateMarks α)

private theorem restrict_coordinateDeriv {l : ℕ} (j : Fin l) (f : (Fin l → ℂ) → ℂ)
    (z : Fin l → ℂ) :
    deriv (fun u => f (Function.update z j u)) =
      fun u => laguerreCoordinateDeriv j f (Function.update z j u) := by
  funext u
  unfold laguerreCoordinateDeriv
  rw [Function.update_self]
  congr 1
  funext v
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]

private theorem iteratedDeriv_restrict {l : ℕ} (j : Fin l) (f : (Fin l → ℂ) → ℂ)
    (z : Fin l → ℂ) (n : ℕ) :
    iteratedDeriv n (fun u => f (Function.update z j u)) =
      fun u => laguerreCoordinateDerivs (List.replicate n j) f (Function.update z j u) := by
  induction n generalizing f with
  | zero => simp [laguerreCoordinateDerivs]
  | succ n ih =>
    rw [iteratedDeriv_succ', restrict_coordinateDeriv, ih, List.replicate_succ,
      laguerreCoordinateDerivs]

private theorem factorialCoeff_replicate {l : ℕ} (j : Fin l) (n : ℕ)
    (F : MvPowerSeries (Fin l) ℂ) :
    factorialCoeff (laguerreCoordinateOrder (List.replicate n j)) F =
      (n.factorial : ℂ) * coeff (Finsupp.single j n) F := by
  have horder : laguerreCoordinateOrder (List.replicate n j) = Finsupp.single j n := by
    ext i
    simp [List.count_replicate, Finsupp.single_apply]
  unfold factorialCoeff
  rw [horder]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · simp

private theorem iteratedDeriv_analyticEval_at_zero (l N d : ℕ) (hN : 0 < N) (t : ℂ)
    (j : Fin l) (n : ℕ) (P : LaguerreTimePolynomial l) :
    iteratedDeriv n (fun u => laguerreTimeAnalyticEval l N d t (Function.update 0 j u) P) 0 =
      (n.factorial : ℂ) * coeff (Finsupp.single j n) (laguerreTimeFormalEval l N d t P) := by
  have h := congrFun (iteratedDeriv_restrict j (fun z => laguerreTimeAnalyticEval l N d t z P) 0 n) 0
  change _ = laguerreCoordinateDerivs (List.replicate n j) _ (Function.update 0 j 0) at h
  have hz : Function.update (0 : Fin l → ℂ) j 0 = 0 := Function.update_eq_self j 0
  rw [hz, coordinateDerivs_analyticEval_at_zero l N d hN t, factorialCoeff_replicate] at h
  exact h

/-- Repeated derivatives along a single higher time, with the other higher times zero. -/
theorem iteratedDeriv_integerLaguerreAnalyticHankel_at_zero (l N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (j : Fin l) (n : ℕ) :
    iteratedDeriv n
      (fun u => integerLaguerreAnalyticHankel l N d lam t (Function.update 0 j u)) 0 =
      (n.factorial : ℂ) * coeff (Finsupp.single j n)
        (shiftedHankelDet (fun m => integerLaguerreJet l N d m t) N lam) := by
  simpa only [laguerreTimeAnalyticEval_shiftedHankelDet, laguerreTimeFormalEval_shiftedHankelDet] using
    iteratedDeriv_analyticEval_at_zero l N d hN t j n
      (shiftedHankelDet laguerreTimeEntry N lam)

/-- The forcing term of (50) evaluated on the summed higher-time entries. -/
def integerLaguerreAnalyticForcing (l N d : ℕ) (lam : HankelPartition)
    (s t : ℂ) (r : ℕ) (z : Fin l → ℂ) : ℂ :=
  hankelTraceForcing (fun m => integerLaguerreSeries l N d m t z) N lam s t r

@[simp] theorem laguerreTimeAnalyticEval_forcing (l N d : ℕ) (lam : HankelPartition)
    (s t : ℂ) (r : ℕ) (z : Fin l → ℂ) :
    laguerreTimeAnalyticEval l N d t z
      (hankelTraceForcing laguerreTimeEntry N lam (MvPolynomial.C s) (MvPolynomial.C t) r) =
      integerLaguerreAnalyticForcing l N d lam s t r z := by
  rw [map_hankelTraceForcing]
  simp only [laguerreTimeAnalyticEval_entry, laguerreTimeAnalyticEval_C, integerLaguerreAnalyticForcing]

@[simp] theorem laguerreTimeFormalEval_forcing (l N d : ℕ) (lam : HankelPartition)
    (s t : ℂ) (r : ℕ) :
    laguerreTimeFormalEval l N d t
      (hankelTraceForcing laguerreTimeEntry N lam (MvPolynomial.C s) (MvPolynomial.C t) r) =
      hankelTraceForcing (fun m => integerLaguerreJet l N d m t) N lam (C s) (C t) r := by
  rw [← AlgHom.coe_toRingHom, map_hankelTraceForcing]
  simp only [AlgHom.coe_toRingHom, laguerreTimeFormalEval_entry, laguerreTimeFormalEval_C]

/-- The analogue of (52)–(53) for the forcing term in the trace recurrence. -/
theorem laguerreCoordinateDerivs_integerLaguerreAnalyticForcing_at_zero
    (l N d : ℕ) (hN : 0 < N) (lam : HankelPartition) (s t : ℂ) (r : ℕ)
    (marks : List (Fin l)) :
    laguerreCoordinateDerivs marks (integerLaguerreAnalyticForcing l N d lam s t r) 0 =
      (∏ j : Fin l, ((marks.count j).factorial : ℂ)) * coeff (laguerreCoordinateOrder marks)
        (hankelTraceForcing (fun m => integerLaguerreJet l N d m t) N lam (C s) (C t) r) := by
  simpa only [laguerreTimeAnalyticEval_forcing, factorialCoeff, laguerreCoordinateOrder_apply,
    laguerreTimeFormalEval_forcing] using coordinateDerivs_analyticEval_at_zero l N d hN t marks
      (hankelTraceForcing laguerreTimeEntry N lam (MvPolynomial.C s) (MvPolynomial.C t) r)

/-- The forcing derivatives in a single higher time, used in (60). -/
theorem iteratedDeriv_integerLaguerreAnalyticForcing_at_zero
    (l N d : ℕ) (hN : 0 < N) (lam : HankelPartition) (s t : ℂ) (r : ℕ)
    (j : Fin l) (n : ℕ) :
    iteratedDeriv n
      (fun u => integerLaguerreAnalyticForcing l N d lam s t r (Function.update 0 j u)) 0 =
      (n.factorial : ℂ) * coeff (Finsupp.single j n)
        (hankelTraceForcing (fun m => integerLaguerreJet l N d m t) N lam (C s) (C t) r) := by
  simpa only [laguerreTimeAnalyticEval_forcing, laguerreTimeFormalEval_forcing] using
    iteratedDeriv_analyticEval_at_zero l N d hN t j n
      (hankelTraceForcing laguerreTimeEntry N lam (MvPolynomial.C s) (MvPolynomial.C t) r)

/-- Proposition 4.15 for the derivatives of the summed two-time analytic determinant at zero
second time, with a nonzero first time. -/
theorem integerLaguerreAnalyticHankel_eq_secondTimeExpansion (N d n : ℕ)
    (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) :
    let D (i : ℕ) (u : ℂ) :=
      integerLaguerreAnalyticForcing 1 N d emptyHankelPartition ((d : ℂ) + 1 - N) t i (fun _ => u)
    iteratedDeriv (n + 1)
      (fun u => integerLaguerreAnalyticHankel 1 N d emptyHankelPartition t (fun _ => u)) 0 =
      1 / (2 * (N : ℂ)) * ∑ i ∈ Finset.range (n + 1), (n.factorial : ℂ) *
        ∑ j ∈ Finset.range (n + 1 - i),
          ((n - j).choose i : ℂ) * (-1) ^ (n - i - j) / (j.factorial : ℂ) *
            iteratedDeriv j (D i) 0 / t ^ (n + 1 - j) := by
  dsimp only
  have hH := iteratedDeriv_integerLaguerreAnalyticHankel_at_zero 1 N d hN
    emptyHankelPartition t 0 (n + 1)
  have hD (i j : ℕ) := iteratedDeriv_integerLaguerreAnalyticForcing_at_zero 1 N d hN
    emptyHankelPartition ((d : ℂ) + 1 - N) t i 0 j
  simp only [Function.update_eq_const_of_subsingleton] at hH hD
  unfold Function.const at hH hD
  rw [hH]
  simp_rw [hD]
  exact integerLaguerreFormalHankel_eq_secondTimeExpansion N d n hN t ht

end ExchangeableArrays
