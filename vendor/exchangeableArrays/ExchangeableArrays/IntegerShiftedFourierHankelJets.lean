import ExchangeableArrays.IntegerShiftedFourierHankel
import ExchangeableArrays.LaguerreFormalJets
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! The assignment expansion in Proposition 4.2 is the factorial-scaled
coefficient of the determinant of the formal higher-time series (45). -/

open scoped BigOperators

noncomputable section
namespace ExchangeableArrays

private theorem pderiv_finsetProd {l : ℕ} {J : Type*} [DecidableEq J]
    (q : Fin l) (s : Finset J) (f : J → MvPowerSeries (Fin l) ℂ) :
    MvPowerSeries.pderiv q (∏ j ∈ s, f j) =
      ∑ k ∈ s, ∏ j ∈ s, Function.update f k (MvPowerSeries.pderiv q (f k)) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert ha, Finset.mul_sum]
    simp only [Finset.prod_insert ha, Function.update_self, Finset.prod_update_of_notMem ha]
    rw [add_comm]
    apply congrArg₂ (· + ·) (mul_comm _ _) ?_
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (show a ≠ k from fun h => ha (h ▸ hk))]

private theorem pderiv_hankelColumns {l N : ℕ} (q : Fin l) (ψ : ℕ → MvPowerSeries (Fin l) ℂ)
    (hψ : ∀ m, MvPowerSeries.pderiv q (ψ m) =
      MvPowerSeries.C ((N : ℂ)⁻¹) * ψ (m + q.val + 2)) (s : Fin N → ℕ) :
    MvPowerSeries.pderiv q (Matrix.of fun i j : Fin N => ψ (i.val+j.val+s j)).det =
      MvPowerSeries.C ((N : ℂ)⁻¹) *
        ∑ k : Fin N, (Matrix.of fun i j : Fin N =>
          ψ (i.val+j.val+s j+(if k = j then q.val+2 else 0))).det := by
  classical
  let c := MvPowerSeries.C ((N : ℂ)⁻¹) (σ := Fin l)
  have hProd (σ : Equiv.Perm (Fin N)) (k : Fin N) :
      (∏ j, Function.update (fun j : Fin N => ψ ((σ j).val+j.val+s j)) k
        (MvPowerSeries.pderiv q (ψ ((σ k).val+k.val+s k))) j) =
        c * ∏ j : Fin N, ψ ((σ j).val+j.val+s j+(if k = j then q.val+2 else 0)) := by
    let f := fun j : Fin N => ψ ((σ j).val+j.val+s j)
    let g := fun j : Fin N => ψ ((σ j).val+j.val+s j+(if k = j then q.val+2 else 0))
    rw [Finset.prod_update_of_mem (Finset.mem_univ k) f, hψ]
    rw [← Finset.prod_erase_mul _ g (Finset.mem_univ k)]
    have h : (∏ j ∈ Finset.univ.erase k, f j) = ∏ j ∈ Finset.univ.erase k, g j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne : k ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [f, g, hne]
    rw [Finset.sdiff_singleton_eq_erase, h]
    have hg : g k = ψ ((σ k).val+k.val+s k+q.val+2) := by
      simp [g, Nat.add_assoc]
    rw [hg]
    change _ = c * (_ * _)
    ring
  simp only [Matrix.det_apply', Matrix.of_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Derivation.map_intCast, mul_zero, add_zero, pderiv_finsetProd, hProd, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro σ _
  change _ = c * _
  ring

private def formalHankelPartials {l : ℕ} : List (Fin l) → MvPowerSeries (Fin l) ℂ →
    MvPowerSeries (Fin l) ℂ
  | [], p => p
  | q :: marks, p => MvPowerSeries.pderiv q (formalHankelPartials marks p)

private theorem formalHankelPartials_det {l N : ℕ} (ψ : ℕ → MvPowerSeries (Fin l) ℂ)
    (hψ : ∀ (q : Fin l) m, MvPowerSeries.pderiv q (ψ m) =
      MvPowerSeries.C ((N : ℂ)⁻¹) * ψ (m + q.val + 2))
    (marks : List (Fin l)) (s : Fin N → ℕ) :
    formalHankelPartials marks (Matrix.of fun i j : Fin N => ψ (i.val+j.val+s j)).det =
      MvPowerSeries.C ((N : ℂ)⁻¹) ^ marks.length *
        ∑ ρ : Fin marks.length → Fin N, (Matrix.of fun i j : Fin N =>
          ψ (i.val+j.val+s j+∑ a : Fin marks.length, if ρ a = j then (marks[a]).val+2 else 0)).det := by
  classical
  induction marks generalizing s with
  | nil =>
    let : Unique (Fin ([] : List (Fin l)).length → Fin N) :=
      ⟨⟨fun a => Fin.elim0 a⟩, fun f => funext fun a => Fin.elim0 a⟩
    simp [formalHankelPartials]
  | cons q qs ih =>
    let c := MvPowerSeries.C ((N : ℂ)⁻¹) (σ := Fin l)
    simp only [formalHankelPartials, ih, Derivation.leibniz, smul_eq_mul, map_sum]
    have hc : MvPowerSeries.pderiv q (c ^ qs.length) = 0 := by rw [MvPowerSeries.pderiv_pow]; simp [c]
    simp only [← show c = MvPowerSeries.C ((N : ℂ)⁻¹) from rfl, hc, mul_zero, add_zero,
      List.length_cons]
    have hsum (ρ : Fin qs.length → Fin N) : MvPowerSeries.pderiv q
        (Matrix.of fun i j : Fin N =>
          ψ (i.val+j.val+s j+∑ a : Fin qs.length, if ρ a = j then (qs[a]).val+2 else 0)).det =
        c * ∑ k : Fin N, (Matrix.of fun i j : Fin N =>
          ψ (i.val+j.val+s j + (∑ a : Fin qs.length, if ρ a = j then (qs[a]).val+2 else 0)
            + (if k = j then q.val+2 else 0))).det := by
      simpa only [Nat.add_assoc] using pderiv_hankelColumns q ψ (hψ q)
        (fun j => s j + ∑ a : Fin qs.length, if ρ a = j then (qs[a]).val+2 else 0)
    simp only [hsum, ← Finset.mul_sum, pow_succ, ← mul_assoc]
    congr 1
    let e := Fin.consEquiv (fun _ : Fin (qs.length+1) => Fin N)
    rw [← Equiv.sum_comp e (fun (ρ : Fin (qs.length+1) → Fin N) =>
      (Matrix.of fun i j : Fin N =>
        ψ (i.val+j.val+s j+∑ a : Fin (qs.length+1), if ρ a = j then ((q :: qs)[a]).val+2 else 0)).det)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ρ _
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ext i j
    simp [e, Fin.sum_univ_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]


private def hankelJetFactorial {l : ℕ} (α : Fin l →₀ ℕ) : ℂ :=
  ∏ q : Fin l, ((α q).factorial : ℂ)

private def factorialScaledCoeff {l : ℕ} (α : Fin l →₀ ℕ) (p : MvPowerSeries (Fin l) ℂ) : ℂ :=
  hankelJetFactorial α * MvPowerSeries.coeff α p

private theorem hankelJetFactorial_add_single {l : ℕ} (α : Fin l →₀ ℕ) (q : Fin l) :
    hankelJetFactorial (α + Finsupp.single q 1) = ((α q : ℂ)+1) * hankelJetFactorial α := by
  classical
  let f : Fin l → ℂ := fun j => ((α j).factorial : ℂ)
  let g : Fin l → ℂ := fun j => (((α + Finsupp.single q 1 : Fin l →₀ ℕ) j).factorial : ℂ)
  change (∏ j, g j) = ((α q : ℂ)+1) * ∏ j, f j
  rw [← Finset.mul_prod_erase _ g (Finset.mem_univ q),
    ← Finset.mul_prod_erase _ f (Finset.mem_univ q)]
  have he : (∏ j ∈ Finset.univ.erase q, g j) = ∏ j ∈ Finset.univ.erase q, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : q ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [f, g, Finsupp.single_apply, hne]
  rw [he]
  simp only [g, f, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_assoc]

private theorem factorialScaledCoeff_pderiv {l : ℕ} (α : Fin l →₀ ℕ) (q : Fin l)
    (p : MvPowerSeries (Fin l) ℂ) :
    factorialScaledCoeff α (MvPowerSeries.pderiv q p) =
      factorialScaledCoeff (α+Finsupp.single q 1) p := by
  unfold factorialScaledCoeff
  rw [MvPowerSeries.coeff_pderiv, hankelJetFactorial_add_single]
  ring

private def formalHankelOrder {l : ℕ} (marks : List (Fin l)) : Fin l →₀ ℕ :=
  ∑ i : Fin marks.length, Finsupp.single (marks[i]) 1

private theorem factorialScaledCoeff_formalHankelPartials {l : ℕ}
    (α : Fin l →₀ ℕ) (marks : List (Fin l)) (p : MvPowerSeries (Fin l) ℂ) :
    factorialScaledCoeff α (formalHankelPartials marks p) =
      factorialScaledCoeff (α + formalHankelOrder marks) p := by
  induction marks generalizing α with
  | nil => simp [formalHankelPartials, formalHankelOrder]
  | cons q qs ih =>
    rw [formalHankelPartials, factorialScaledCoeff_pderiv, ih]
    simp [formalHankelOrder, Fin.sum_univ_succ, add_assoc]


/-- The multidegree of a mixed Hankel jet. -/
def hankelJetMultiIndex {l : ℕ} (n : Fin l → ℕ) : Fin l →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm n

@[simp]
theorem hankelJetMultiIndex_apply {l : ℕ} (n : Fin l → ℕ) (q : Fin l) :
    hankelJetMultiIndex n q = n q := rfl

private theorem coeff_integerLaguerreHankelColumns {l : ℕ}
    (n : Fin l → ℕ) (N d : ℕ) (hN : 0 < N) (t : ℂ) (s : Fin N → ℕ) :
    (∏ q : Fin l, ((n q).factorial : ℂ)) *
      MvPowerSeries.coeff (hankelJetMultiIndex n)
        (Matrix.of fun i j : Fin N => integerLaguerreJet l N d (i.val+j.val+s j) t).det =
      ((N : ℂ)^shiftedTotalMultiplicity n)⁻¹ * ∑ ρ : HankelJetLabels n → Fin N,
        (Matrix.of fun i j : Fin N =>
          integerLaguerreEntry N d (i.val+j.val+s j+hankelJetColumnDegree ρ j) t).det := by
  classical
  let e := Fintype.equivFin (HankelJetLabels n)
  let marks := List.ofFn (fun a => (e.symm a).1)
  let E : HankelJetLabels n ≃ Fin marks.length := e.trans
    (Fin.castOrderIso List.length_ofFn.symm).toEquiv
  have hm (a : HankelJetLabels n) : marks[(E a).val] = a.1 := by
    simp [marks, E]
  have hLength : marks.length = shiftedTotalMultiplicity n := by
    simp [marks, shiftedTotalMultiplicity, HankelJetLabels, Fintype.card_sigma]
  have hOrder : formalHankelOrder marks = hankelJetMultiIndex n := by
    ext q
    simp only [formalHankelOrder, Finsupp.finsetSum_apply, hankelJetMultiIndex_apply]
    rw [← Equiv.sum_comp E (fun a : Fin marks.length => Finsupp.single marks[a] 1 q)]
    calc
      _ = ∑ a : HankelJetLabels n, Finsupp.single a.1 1 q := by
        apply Finset.sum_congr rfl
        intro a _
        exact congrArg (fun j => Finsupp.single j 1 q) (hm a)
      _ = _ := by
        simp only [Finsupp.single_apply, HankelJetLabels, Fintype.sum_sigma]
        have h (j : Fin l) : (∑ _ : Fin (n j), if j = q then 1 else 0) =
            if j = q then n j else 0 := by split_ifs <;> simp_all
        simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let ψ := fun m => integerLaguerreJet l N d m t
  let A := Matrix.of fun i j : Fin N => ψ (i.val+j.val+s j)
  have hDiff := formalHankelPartials_det ψ
    (fun q m => by simpa only [Nat.add_assoc] using pderiv_integerLaguerreJet l N d m hN t q)
    marks s
  have hDer := congrArg (MvPowerSeries.constantCoeff (σ := Fin l) (R := ℂ)) hDiff
  have hCoef := factorialScaledCoeff_formalHankelPartials 0 marks A.det
  rw [zero_add, hOrder] at hCoef
  simp only [factorialScaledCoeff, hankelJetFactorial, Finsupp.zero_apply, Nat.factorial_zero,
    Nat.cast_one, Finset.prod_const_one, one_mul, hankelJetMultiIndex_apply,
    MvPowerSeries.coeff_zero_eq_constantCoeff] at hCoef
  change (_ * MvPowerSeries.coeff (hankelJetMultiIndex n) A.det) = _
  rw [← hCoef]
  rw [hDer]
  simp only [map_mul, map_pow, map_sum, MvPowerSeries.constantCoeff_C, ← inv_pow, hLength]
  congr 1
  let G := Equiv.arrowCongr E (Equiv.refl (Fin N))
  rw [← Equiv.sum_comp G (fun (ρ : Fin marks.length → Fin N) =>
    MvPowerSeries.constantCoeff (Matrix.of fun i j : Fin N =>
      ψ (i.val+j.val+s j+∑ a : Fin marks.length,
        if ρ a = j then (marks[a]).val+2 else 0)).det)]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [RingHom.map_det (MvPowerSeries.constantCoeff (σ := Fin l) (R := ℂ))]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ψ,
    constantCoeff_integerLaguerreJet]
  congr 1
  rw [← Equiv.sum_comp E (fun a : Fin marks.length =>
    if G ρ a = j then (marks[a]).val+2 else 0)]
  unfold hankelJetColumnDegree assignedHankelColumnDegree
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change (if ρ (E.symm (E a)) = j then (marks[(E a).val]).val + 2 else 0) = _
  rw [E.symm_apply_apply, hm a]

/-- A partition shifts each column before the same labeled Leibniz expansion.
The zero value for partitions that exceed the rank is preserved. -/
theorem factorialMul_coeff_shiftedHankelDet_integerLaguerreJet {l : ℕ}
    (n : Fin l → ℕ) (N d : ℕ) (hN : 0 < N) (lam : HankelPartition) (t : ℂ) :
    (∏ q : Fin l, ((n q).factorial : ℂ)) *
      MvPowerSeries.coeff (hankelJetMultiIndex n)
        (shiftedHankelDet (fun m => integerLaguerreJet l N d m t) N lam) =
      if lam.length ≤ N then
        ((N : ℂ)^shiftedTotalMultiplicity n)⁻¹ * ∑ ρ : HankelJetLabels n → Fin N,
          (Matrix.of fun i j : Fin N =>
            integerLaguerreEntry N d (shiftedHankelIndex N lam i j + hankelJetColumnDegree ρ j) t).det
      else 0 := by
  by_cases h : lam.length ≤ N
  · simpa only [shiftedHankelDet, shiftedHankelMatrix, shiftedHankelIndex, h, ite_true, Nat.add_zero] using
      coeff_integerLaguerreHankelColumns n N d hN t (fun j => lam.part (N - 1 - j.val))
  · simp [shiftedHankelDet, h]

/-- The finite assignment formula is the mixed derivative of the formal
Hankel determinant in (45), evaluated at zero higher times. -/
theorem integerLaguerreMultitimeJet_eq_coeff {l : ℕ} (n : Fin l → ℕ) (N d : ℕ)
    (hN : 0 < N) (t : ℂ) :
    integerLaguerreMultitimeJet n N d t =
      (∏ q : Fin l, ((n q).factorial : ℂ)) *
        MvPowerSeries.coeff (hankelJetMultiIndex n)
          (shiftedHankelDet (fun m => integerLaguerreJet l N d m t) N emptyHankelPartition) := by
  simpa [integerLaguerreMultitimeJet, shiftedHankelDet, shiftedHankelMatrix,
    shiftedHankelIndex, HankelPartition.length, HankelPartition.part, emptyHankelPartition] using
    (coeff_integerLaguerreHankelColumns n N d hN t (fun _ => 0)).symm

/-- Proposition 4.2 expressed directly with the formal series determinant (45). -/
theorem proposal_shiftedFiniteMoment_eq_integerLaguerreHankel_coeff {l : ℕ}
    (n : Fin l → ℕ) (N S : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (hs : shiftedWeightedDegree n < 2*S+1) :
    Proposal.shiftedFiniteMoment n N (S : ℂ) t =
      ((∏ q : Fin l, ((n q).factorial : ℂ)) *
        MvPowerSeries.coeff (hankelJetMultiIndex n)
          (shiftedHankelDet (fun m => integerLaguerreJet l N (N+S-1) m (t : ℂ)) N
            emptyHankelPartition)) /
        shiftedHankelDet (fun m => integerLaguerreEntry N (N+S-1) m 0) N emptyHankelPartition := by
  rw [proposal_shiftedFiniteMoment_eq_integerLaguerreMultitimeJet_ratio n N S hN t ht hs,
    integerLaguerreMultitimeJet_eq_coeff n N _ hN]

end ExchangeableArrays
