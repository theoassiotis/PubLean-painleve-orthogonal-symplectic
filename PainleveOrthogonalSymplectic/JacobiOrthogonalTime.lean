import PainleveOrthogonalSymplectic.JacobiFIKDifferential
import PainleveOrthogonalSymplectic.JacobiPairingTime
import PainleveOrthogonalSymplectic.JacobiGramPartition
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Batteries.Tactic.OpenPrivate

/-! Positive-time variation of the actual monic Jacobi orthogonal polynomials. -/
open Filter MeasureTheory Set Polynomial Matrix Finset
open scoped Topology BigOperators Matrix.Norms.Operator
open private hasDerivAt_det_real_of_entry_jets from PainleveOrthogonalSymplectic.JacobiGramPartition

namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 800000

/-- The coefficient below the monic leading term, with degree zero normalized to zero. -/
def jacobiSubleadingCoeff {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (j : ℕ) : ℝ :=
  if j = 0 then 0 else (jacobiOrthogonalPolynomial ha hb ht j).coeff (j-1)

@[simp] theorem jacobiSubleadingCoeff_zero {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) :
    jacobiSubleadingCoeff ha hb ht 0 = 0 := by simp [jacobiSubleadingCoeff]

@[simp] theorem jacobiSubleadingCoeff_succ {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    jacobiSubleadingCoeff ha hb ht (n+1) = (jacobiOrthogonalPolynomial ha hb ht (n+1)).coeff n := by
  simp [jacobiSubleadingCoeff]

/-- A coefficient of the monic polynomial, extended by zero to negative times. -/
def jacobiOrthogonalCoeffTime {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (N k : ℕ) (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then (jacobiOrthogonalPolynomial ha hb hs N).coeff k else 0

private theorem pairing_comm (a b s : ℝ) (P Q : ℝ[X]) :
    inverseJacobiPairing a b s P Q = inverseJacobiPairing a b s Q P := by
  unfold inverseJacobiPairing
  congr 1
  funext v
  ring

private theorem pairing_eq_sum_coeff {a b s : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hs : 0 ≤ s) (P Q : ℝ[X]) (N : ℕ) (hP : P.natDegree ≤ N) :
    inverseJacobiPairing a b s P Q = ∑ j ∈ range (N+1),
      P.coeff j * inverseJacobiPairing a b s (X^j) Q := by
  have he (v : ℝ) : P.eval v * Q.eval v * inverseJacobiWeight a b s v =
      ∑ j ∈ range (N+1), P.coeff j * ((X^j : ℝ[X]).eval v * Q.eval v * inverseJacobiWeight a b s v) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [Finset.sum_mul,Polynomial.eval_pow,Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  unfold inverseJacobiPairing
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (integrableOn_inverseJacobiPairing ha hb hs (X^j) Q).const_mul _)]
  simp only [integral_const_mul]

private theorem pairing_monic_sum {a b s : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hs : 0 ≤ s) (N : ℕ) (Q : ℝ[X]) :
    inverseJacobiPairing a b s (jacobiOrthogonalPolynomial ha hb hs N) Q =
      (∑ j ∈ range N, (jacobiOrthogonalPolynomial ha hb hs N).coeff j *
        inverseJacobiPairing a b s (X^j) Q) + inverseJacobiPairing a b s (X^N) Q := by
  obtain ⟨hmon,hdeg⟩ := jacobiOrthogonalPolynomial_monic_natDegree ha hb hs N
  have hc : (jacobiOrthogonalPolynomial ha hb hs N).coeff N = 1 := by
    simpa only [hdeg] using hmon.coeff_natDegree
  rw [pairing_eq_sum_coeff ha hb hs _ Q N hdeg.le,Finset.sum_range_succ,hc,one_mul]

private theorem monic_coefficient_system {a b s : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hs : 0 ≤ s) (N : ℕ) :
    (Matrix.of (fun i j : Fin N => inverseJacobiPairing a b s (X^i.val) (X^j.val))).mulVec
      (fun j => (jacobiOrthogonalPolynomial ha hb hs N).coeff j.val) =
      -(fun i : Fin N => inverseJacobiPairing a b s (X^N) (X^i.val)) := by
  funext i
  have he := pairing_monic_sum ha hb hs N (X^i.val)
  rw [jacobiOrthogonalPolynomial_monomial_orthogonal ha hb hs N i.val i.isLt] at he
  change ∑ j : Fin N, inverseJacobiPairing a b s (X^i.val) (X^j.val) *
    (jacobiOrthogonalPolynomial ha hb hs N).coeff j.val = -inverseJacobiPairing a b s (X^N) (X^i.val)
  have hsum : (∑ j : Fin N, inverseJacobiPairing a b s (X^i.val) (X^j.val) *
      (jacobiOrthogonalPolynomial ha hb hs N).coeff j.val) =
      ∑ j ∈ range N, (jacobiOrthogonalPolynomial ha hb hs N).coeff j * inverseJacobiPairing a b s (X^j) (X^i.val) := by
    calc
      _ = ∑ j : Fin N, (jacobiOrthogonalPolynomial ha hb hs N).coeff j.val * inverseJacobiPairing a b s (X^j.val) (X^i.val) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [pairing_comm a b s (X^i.val) (X^j.val)]
        ring
      _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ => (jacobiOrthogonalPolynomial ha hb hs N).coeff j * inverseJacobiPairing a b s (X^j) (X^i.val)) N
  rw [hsum]
  linarith

private theorem differentiableAt_det_entries (N : ℕ) (f : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ) (hf : ∀ i j, DifferentiableAt ℝ (fun s => f s i j) t) :
    DifferentiableAt ℝ (fun s => (f s).det) t := by
  exact (hasDerivAt_det_real_of_entry_jets (fun i j => (hf i j).hasDerivAt)).differentiableAt

private theorem differentiableAt_matrix_inverse_entries (N : ℕ)
    (f : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (hf : ∀ i j, DifferentiableAt ℝ (fun s => f s i j) t) (hdet : (f t).det ≠ 0) :
    ∀ i j, DifferentiableAt ℝ (fun s => (f s)⁻¹ i j) t := by
  have hD := differentiableAt_det_entries N f t hf
  intro i j
  have hA : DifferentiableAt ℝ (fun s => ((f s).updateRow j (Pi.single i 1)).det) t := by
    apply differentiableAt_det_entries
    intro k l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact differentiableAt_const _
    · simpa only [Matrix.updateRow_ne hk] using hf k l
  have hh := (hD.inv hdet).mul hA
  apply hh.congr_of_eventuallyEq
  exact .of_forall fun s => by
    simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply,Pi.mul_apply,Pi.inv_apply]

private theorem monic_coefficient_inverse_formula {a b s : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hs : 0 ≤ s) (N : ℕ)
    (hdet : (Matrix.of (fun i j : Fin N => inverseJacobiPairing a b s (X^i.val) (X^j.val))).det ≠ 0) :
    (fun j : Fin N => (jacobiOrthogonalPolynomial ha hb hs N).coeff j.val) =
      -((Matrix.of (fun i j : Fin N => inverseJacobiPairing a b s (X^i.val) (X^j.val)))⁻¹.mulVec
        (fun i : Fin N => inverseJacobiPairing a b s (X^N) (X^i.val))) := by
  let M := Matrix.of (fun i j : Fin N => inverseJacobiPairing a b s (X^i.val) (X^j.val))
  let c := fun j : Fin N => (jacobiOrthogonalPolynomial ha hb hs N).coeff j.val
  let v := fun i : Fin N => inverseJacobiPairing a b s (X^N) (X^i.val)
  have he : M.mulVec c = -v := monic_coefficient_system ha hb hs N
  have hh := congrArg (fun u => M⁻¹.mulVec u) he
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec,Matrix.mulVec_neg] at hh
  exact hh

/-- Every coefficient below the leading one varies differentiably at positive time. -/
theorem differentiableAt_jacobiOrthogonalCoeffTime {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (N : ℕ) (i : Fin N) :
    DifferentiableAt ℝ (jacobiOrthogonalCoeffTime ha hb N i.val) t := by
  let M := fun s => inverseJacobiMonomialGram N a b s
  have hm (i j : Fin N) : DifferentiableAt ℝ (fun s => M s i j) t :=
    (hasDerivAt_inverseJacobiPairing ha hb ht (X^i.val) (X^j.val)).differentiableAt
  have hdet : (M t).det ≠ 0 := (det_inverseJacobiMonomialGram_pos N ha hb ht).ne'
  have hInv := differentiableAt_matrix_inverse_entries N M t hm hdet
  have hDdet := differentiableAt_det_entries N M t hm
  have hne : ∀ᶠ s in 𝓝 t, (M s).det ≠ 0 := by
    exact hDdet.continuousAt.tendsto.eventually (isOpen_compl_singleton.mem_nhds hdet)
  have hg := (DifferentiableAt.sum (u := (univ : Finset (Fin N)))
    (fun j _ => (hInv i j).mul (hasDerivAt_inverseJacobiPairing ha hb ht (X^N) (X^j.val)).differentiableAt)).neg
  apply hg.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht,hne] with s hs hdetS
  change 0 < s at hs
  simp only [jacobiOrthogonalCoeffTime,dite_eq_left hs.le,Finset.sum_apply,Pi.neg_apply,Pi.mul_apply]
  have he := congrFun (monic_coefficient_inverse_formula ha hb hs.le N hdetS) i
  simpa only [M,inverseJacobiMonomialGram,Matrix.mulVec,dotProduct,Pi.neg_apply] using he

/-- The monic leading coefficient is identically one near every positive time. -/
theorem hasDerivAt_jacobiOrthogonalCoeffTime_leading {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (N : ℕ) :
    HasDerivAt (jacobiOrthogonalCoeffTime ha hb N N) 0 t := by
  apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  change 0 < s at hs
  simp only [jacobiOrthogonalCoeffTime,dite_eq_left hs.le]
  obtain ⟨hmon,hdeg⟩ := jacobiOrthogonalPolynomial_monic_natDegree ha hb hs.le N
  simpa only [hdeg] using hmon.coeff_natDegree

private def reciprocalPairing (a b t : ℝ) (P Q : ℝ[X]) : ℝ :=
  ∫ v in Ioo (0:ℝ) 1, P.eval v * Q.eval v * inverseJacobiWeight a b t v / v

private theorem reciprocalPairing_eq_sum_coeff {a b t : ℝ}
    (hb : -1 < b) (ht : 0 < t) (P Q : ℝ[X]) (N : ℕ) (hP : P.natDegree ≤ N) :
    reciprocalPairing a b t P Q = ∑ j ∈ range (N+1), P.coeff j * reciprocalPairing a b t (X^j) Q := by
  have he (v : ℝ) : P.eval v * Q.eval v * inverseJacobiWeight a b t v / v =
      ∑ j ∈ range (N+1), P.coeff j * ((X^j : ℝ[X]).eval v * Q.eval v * inverseJacobiWeight a b t v / v) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [Finset.sum_mul,Finset.sum_div,Polynomial.eval_pow,Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hi (j : ℕ) : IntegrableOn (fun v => (X^j : ℝ[X]).eval v * Q.eval v * inverseJacobiWeight a b t v / v)
      (Ioo (0:ℝ) 1) := by
    have hh := integrableOn_inverseJacobiWeight_div_mul_polynomial a hb ht ((X^j : ℝ[X])*Q)
    apply hh.congr
    exact .of_forall fun v => by
      change ((X^j : ℝ[X])*Q).eval v * inverseJacobiWeight a b t v / v = _
      rw [Polynomial.eval_mul]
  unfold reciprocalPairing
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  simp only [integral_const_mul]

private theorem reciprocalPairing_monic_sum {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) (N : ℕ) (Q : ℝ[X]) :
    reciprocalPairing a b t (jacobiOrthogonalPolynomial ha hb ht.le N) Q =
      (∑ j ∈ range N, (jacobiOrthogonalPolynomial ha hb ht.le N).coeff j *
        reciprocalPairing a b t (X^j) Q) + reciprocalPairing a b t (X^N) Q := by
  obtain ⟨hmon,hdeg⟩ := jacobiOrthogonalPolynomial_monic_natDegree ha hb ht.le N
  have hc : (jacobiOrthogonalPolynomial ha hb ht.le N).coeff N = 1 := by
    simpa only [hdeg] using hmon.coeff_natDegree
  rw [reciprocalPairing_eq_sum_coeff hb ht _ Q N hdeg.le,Finset.sum_range_succ,hc,one_mul]

/-- Positive-time variation of the subleading monic coefficient. Differentiating the
weight inserts minus `1/v`, so differentiating orthogonality gives the positive pairing. -/
theorem hasDerivAt_jacobiOrthogonalCoeffTime_subleading {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ) :
    HasDerivAt (jacobiOrthogonalCoeffTime ha hb (n+1) n)
      ((∫ v in Ioo (0:ℝ) 1,
        (jacobiOrthogonalPolynomial ha hb ht.le (n+1)).eval v *
          (jacobiOrthogonalPolynomial ha hb ht.le n).eval v * inverseJacobiWeight a b t v / v) /
        jacobiOrthogonalNorm ha hb ht.le n) t := by
  let N := n+1
  let Q := jacobiOrthogonalPolynomial ha hb ht.le n
  let C := fun j : Fin N => jacobiOrthogonalCoeffTime ha hb N j.val
  let d := fun j : Fin N => deriv (C j) t
  let R := fun j : Fin N => reciprocalPairing a b t (X^j.val) Q
  let G := fun (j : Fin N) (s : ℝ) => inverseJacobiPairing a b s (X^j.val) Q
  let V := fun s : ℝ => inverseJacobiPairing a b s (X^N) Q
  let F := fun s : ℝ => (∑ j : Fin N, C j s * G j s)+V s
  have hCoeff (j : Fin N) : HasDerivAt (C j) (d j) t :=
    (differentiableAt_jacobiOrthogonalCoeffTime ha hb ht N j).hasDerivAt
  have hPair (j : Fin N) : HasDerivAt (G j) (-R j) t :=
    hasDerivAt_inverseJacobiPairing ha hb ht (X^j.val) Q
  have hV : HasDerivAt V (-reciprocalPairing a b t (X^N) Q) t :=
    hasDerivAt_inverseJacobiPairing ha hb ht (X^N) Q
  have hraw := (HasDerivAt.sum (u := (univ : Finset (Fin N)))
    (fun j _ => (hCoeff j).mul (hPair j))).add hV
  have hF : HasDerivAt F
      ((∑ j : Fin N, (d j * G j t + C j t * (-R j)))-reciprocalPairing a b t (X^N) Q) t := by
    apply hraw.congr_of_eventuallyEq
    exact .of_forall fun s => by simp only [F,Finset.sum_apply,Pi.add_apply,Pi.mul_apply]
  have hFzero : HasDerivAt F 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    change 0 < s at hs
    have hQdeg : Q.natDegree < N := by
      dsimp only [Q,N]
      rw [(jacobiOrthogonalPolynomial_monic_natDegree ha hb ht.le n).2]
      exact Nat.lt_succ_self n
    have hz := jacobiOrthogonalPolynomial_lowerDegree_orthogonal ha hb hs.le N Q hQdeg
    have hmon := pairing_monic_sum ha hb hs.le N Q
    have heq : F s = inverseJacobiPairing a b s (jacobiOrthogonalPolynomial ha hb hs.le N) Q := by
      rw [hmon]
      dsimp only [F,C,G,V]
      simp only [jacobiOrthogonalCoeffTime,dite_eq_left hs.le]
      congr 1
      exact Fin.sum_univ_eq_sum_range
        (fun j : ℕ => (jacobiOrthogonalPolynomial ha hb hs.le N).coeff j * inverseJacobiPairing a b s (X^j) Q) N
    rw [heq,hz]
  have hrel := hF.unique hFzero
  let j₀ : Fin N := ⟨n,by dsimp [N]; omega⟩
  have hGzero (j : Fin N) (hj : j ≠ j₀) : G j t = 0 := by
    have hjval : j.val ≠ n := by
      intro he
      apply hj
      exact Fin.ext he
    have hjlt : j.val < n := by have hh := j.isLt; dsimp only [N] at hh; omega
    dsimp only [G,Q]
    rw [pairing_comm]
    exact jacobiOrthogonalPolynomial_monomial_orthogonal ha hb ht.le n j.val hjlt
  have hGlast : G j₀ t = jacobiOrthogonalNorm ha hb ht.le n := by
    dsimp only [G,j₀,Q]
    rw [pairing_comm]
    exact jacobiOrthogonalPolynomial_leading_moment ha hb ht.le n
  have hfirst : (∑ j : Fin N, d j * G j t) = d j₀*jacobiOrthogonalNorm ha hb ht.le n := by
    rw [Finset.sum_eq_single j₀]
    · rw [hGlast]
    · intro j hj hne
      rw [hGzero j hne,mul_zero]
    · simp
  have hCt (j : Fin N) : C j t = (jacobiOrthogonalPolynomial ha hb ht.le N).coeff j.val := by
    simp only [C,jacobiOrthogonalCoeffTime,dite_eq_left ht.le]
  have hsecond : (∑ j : Fin N, C j t * R j) =
      ∑ j ∈ range N, (jacobiOrthogonalPolynomial ha hb ht.le N).coeff j * reciprocalPairing a b t (X^j) Q := by
    simp_rw [hCt]
    exact Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (jacobiOrthogonalPolynomial ha hb ht.le N).coeff j * reciprocalPairing a b t (X^j) Q) N
  have hsplit : ((∑ j : Fin N, (d j * G j t + C j t * (-R j)))-reciprocalPairing a b t (X^N) Q) =
      (∑ j : Fin N, d j * G j t)-((∑ j : Fin N, C j t * R j)+reciprocalPairing a b t (X^N) Q) := by
    rw [Finset.sum_add_distrib]
    simp only [mul_neg,Finset.sum_neg_distrib]
    ring
  rw [hsplit,hfirst,hsecond,← reciprocalPairing_monic_sum ha hb ht N Q] at hrel
  have hn := jacobiOrthogonalNorm_pos ha hb ht.le n
  have hdeq : d j₀ = reciprocalPairing a b t (jacobiOrthogonalPolynomial ha hb ht.le N) Q /
      jacobiOrthogonalNorm ha hb ht.le n := (eq_div_iff hn.ne').mpr (by linarith)
  have hc := hCoeff j₀
  rw [hdeq] at hc
  simpa only [C,j₀,N,Q,reciprocalPairing] using hc

/-- The same coefficient derivative in the literal conditional-polynomial form. -/
theorem hasDerivAt_jacobiOrthogonalPolynomial_subleading {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun s : ℝ => if hs : 0 ≤ s then
      (jacobiOrthogonalPolynomial ha hb hs (n+1)).coeff n else 0)
      ((∫ v in Ioo (0:ℝ) 1,
        (jacobiOrthogonalPolynomial ha hb ht.le (n+1)).eval v *
          (jacobiOrthogonalPolynomial ha hb ht.le n).eval v * inverseJacobiWeight a b t v / v) /
        jacobiOrthogonalNorm ha hb ht.le n) t :=
  hasDerivAt_jacobiOrthogonalCoeffTime_subleading ha hb ht n

end
end PainleveOrthogonalSymplectic
