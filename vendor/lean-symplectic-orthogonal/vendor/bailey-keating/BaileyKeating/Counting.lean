import BaileyKeating.PrintedConstraints

namespace BaileyKeating

/-- Reduced arrays have finitely many coordinates, each in `{0,…,N}`. -/
instance reducedPattern_finite (m N : ℕ) : Finite {y : Grid // ReducedPattern m N y} := by
  let encode : {y : Grid // ReducedPattern m N y} → Fin (2 * m) → Fin m → Fin (N + 1) :=
    fun y r j => ⟨y.val r.val j.val, Nat.lt_succ_of_le (y.property.bound _ _)⟩
  apply Finite.of_injective encode
  intro a b hab
  apply Subtype.ext
  funext r j
  by_cases hc : FreeCell m r j
  · have hr : r < 2 * m := by unfold FreeCell at hc; omega
    have hj : j < m := by unfold FreeCell at hc; omega
    exact congrArg Fin.val (congrFun (congrFun hab ⟨r, hr⟩) ⟨j, hj⟩)
  · rw [a.property.padding _ _ hc, b.property.padding _ _ hc]

instance rectPattern_finite (m N : ℕ) : Finite {x : Grid // RectPattern m N x} :=
  Finite.of_injective (rectReducedEquiv m N) (rectReducedEquiv m N).injective

instance gtSp_finite (N k β : ℕ) : Finite (GTSp N k β) := inferInstance

instance iSp_finite (N k β : ℕ) : Finite (ISp N k β) := inferInstance

noncomputable instance gtSp_fintype (N k β : ℕ) : Fintype (GTSp N k β) := Fintype.ofFinite _

noncomputable instance iSp_fintype (N k β : ℕ) : Fintype (ISp N k β) := Fintype.ofFinite _

theorem fintype_count_eq (N k β : ℕ) :
    Fintype.card (GTSp N k β) = Fintype.card (ISp N k β) :=
  Fintype.card_congr (gtSpArrayEquiv N k β)

/-- Reduced arrays using exactly the even/odd grouping of Definition 4.1(4). -/
abbrev PrintedISp (N k β : ℕ) :=
  {y : {y : Grid // ReducedPattern (2 * (k * β)) N y} //
    if k % 2 = 0 then PrintedEven (k / 2) β y.val else PrintedOdd (k / 2) β y.val}

def uniformPrintedEquiv (N k β : ℕ) : ISp N k β ≃ PrintedISp N k β :=
  (Equiv.refl _).subtypeEquiv fun y => balanced_printed_iff y.property

/-- Equation (19), with the reduced side in its printed even/odd form. -/
def gtSpPrintedEquiv (N k β : ℕ) : GTSp N k β ≃ PrintedISp N k β :=
  (gtSpArrayEquiv N k β).trans (uniformPrintedEquiv N k β)

instance printedISp_finite (N k β : ℕ) : Finite (PrintedISp N k β) := inferInstance

theorem printed_count_eq (N k β : ℕ) :
    Nat.card (GTSp N k β) = Nat.card (PrintedISp N k β) :=
  Nat.card_congr (gtSpPrintedEquiv N k β)

/-- Explicit agreement with the paper's coordinate relabelling (zero-based here). -/
theorem gtSpArrayEquiv_entry (N k β : ℕ) (x : GTSp N k β) (r j : ℕ)
    (hc : FreeCell (2 * (k * β)) r j) :
    (gtSpArrayEquiv N k β x).val.val r j = x.val.val r (j + shift (2 * (k * β)) r) := by
  exact if_pos hc

theorem gtSpArrayEquiv_symm_entry (N k β : ℕ) (y : ISp N k β) (r j : ℕ)
    (hc : FullCell (4 * (k * β)) r j) :
    ((gtSpArrayEquiv N k β).symm y).val.val r j =
      if j < shift (2 * (k * β)) r then N else y.val.val r (j - shift (2 * (k * β)) r) := by
  have hc' : FullCell (2 * (2 * (k * β))) r j := by simpa only [← Nat.mul_assoc] using hc
  exact if_pos hc'

end BaileyKeating
