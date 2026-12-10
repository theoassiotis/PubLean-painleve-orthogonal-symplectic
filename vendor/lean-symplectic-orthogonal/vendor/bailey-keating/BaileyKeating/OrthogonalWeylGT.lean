import BaileyKeating.OrthogonalAlternantBranching
import BaileyKeating.OrthogonalRankOneCharacter

/-! # The general signed orthogonal GT sum equals its cosine alternant

Both sides satisfy the proved magnitude-signature branching recurrence.
Induction starts from the literal signed rank-one pattern, including zero top.
No distinctness, noncollision, representation or Haar premise is needed.
-/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset Matrix
open TypeC (RectanglePartition)
variable {K : Type*} [Field K] [CharZero K]

def emptyTopPattern {N : ℕ} (lam : RectanglePartition 0 N) : TopPatterns lam :=
  ⟨fun _ _ => 0,{ toPattern := {
    interlacing := ⟨fun _ _ _ => rfl,fun _ _ _ _ => le_refl 0,fun _ _ _ _ => le_refl 0⟩,
    nonnegative := fun _ _ _ _ => le_refl 0 },top := fun j => Fin.elim0 j }⟩

instance topPatterns_zero_unique {N : ℕ} (lam : RectanglePartition 0 N) : Unique (TopPatterns lam) where
  default := emptyTopPattern lam
  uniq p := by
    apply Subtype.ext
    funext r j
    exact p.property.toPattern.padding r j (by unfold FullCell; omega)

omit [CharZero K] in
theorem gtOrthogonalSchur_zero_rank {N : ℕ} (lam : RectanglePartition 0 N) (x : Fin 0 → Kˣ) :
    gtOrthogonalSchur lam x=1 := by
  simp only [gtOrthogonalSchur,patternMonomial,Fin.prod_univ_zero,sum_const,card_univ,
    Fintype.card_unique,nsmul_eq_mul,Nat.cast_one,one_mul]

theorem gtOrthogonalSchur_alternant_positive {m N : ℕ} (lam : RectanglePartition (m+1) N)
    (x : Fin (m+1) → Kˣ) :
    (TypeD.normalizedDenominator x).det*gtOrthogonalSchur lam x=(TypeD.characterAlternant lam x).det := by
  induction m with
  | zero => exact gtOrthogonalSchur_alternant_rank_one lam x
  | succ m ih =>
    let y : Fin (m+1) → Kˣ := fun i => x i.castSucc
    let z := x (Fin.last (m+1))
    have hx : x=Fin.snoc y z := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; rfl
      · simp only [Fin.snoc_castSucc]; rfl
    rw [hx,gtOrthogonalSchur_branching_kernel,TypeD.normalizedDenominator_snoc,
      TypeD.characterAlternant_branching]
    rw [mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro nu _
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    rw [← mul_assoc,ih nu y]

theorem gtOrthogonalSchur_alternant {m N : ℕ} (lam : RectanglePartition m N) (x : Fin m → Kˣ) :
    (TypeD.normalizedDenominator x).det*gtOrthogonalSchur lam x=(TypeD.characterAlternant lam x).det := by
  cases m with
  | zero => rw [gtOrthogonalSchur_zero_rank]; simp only [Matrix.det_isEmpty,mul_one]
  | succ m => exact gtOrthogonalSchur_alternant_positive lam x

theorem gtOrthogonalSchur_eq_alternant_ratio {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → Kˣ) (hx : (TypeD.normalizedDenominator x).det ≠ 0) :
    gtOrthogonalSchur lam x=(TypeD.characterAlternant lam x).det/(TypeD.normalizedDenominator x).det := by
  apply (eq_div_iff hx).mpr
  rw [mul_comm,gtOrthogonalSchur_alternant]

/-- The printed cosine numerator has factor one at zero last part and two otherwise. -/
theorem gtOrthogonalSchur_printed_determinants {m N : ℕ} (lam : RectanglePartition (m+1) N)
    (x : Fin (m+1) → Kˣ) :
    (TypeD.weylDenominator x).det*gtOrthogonalSchur lam x=
      (if (lam.val (Fin.last m)).val=0 then 1 else 2)*(TypeD.printedCharacterAlternant lam x).det := by
  rw [TypeD.weylDenominator_det,if_neg (Nat.succ_ne_zero m),mul_assoc,gtOrthogonalSchur_alternant,
    TypeD.printedCharacterAlternant_det]
  split_ifs <;> ring

theorem gtOrthogonalSchur_eq_printed_ratio {m N : ℕ} (lam : RectanglePartition (m+1) N)
    (x : Fin (m+1) → Kˣ) (hx : (TypeD.weylDenominator x).det ≠ 0) :
    gtOrthogonalSchur lam x=(if (lam.val (Fin.last m)).val=0 then 1 else 2)*
      ((TypeD.printedCharacterAlternant lam x).det/(TypeD.weylDenominator x).det) := by
  have hn : (TypeD.normalizedDenominator x).det ≠ 0 := by
    rw [TypeD.weylDenominator_det] at hx
    exact (mul_ne_zero_iff.mp hx).2
  rw [gtOrthogonalSchur_eq_alternant_ratio lam x hn]
  exact TypeD.printedCharacterAlternant_div lam x hx

theorem rectangularOrthogonalSchur_alternant (N m : ℕ) (x : Fin m → ℂˣ) :
    (TypeD.normalizedDenominator x).det*rectangularOrthogonalSchur N m x=
      (TypeD.characterAlternant (TypeC.rectangleSignature m N) x).det := by
  rw [← gtOrthogonalSchur_rectangle]
  exact gtOrthogonalSchur_alternant _ x

end BaileyKeating.Orthogonal
