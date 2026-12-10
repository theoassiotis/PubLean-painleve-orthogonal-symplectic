import SymplecticOrthogonal.JacobiHankelScaledHookInitial
import SymplecticOrthogonal.JacobiPolynomialDerivative
import ExchangeableArrays.HankelHookInductionOrder

/-! The coefficient grades for the Jacobi hook proof in §4.4. The order on
higher derivatives and hook sizes is from the exchangeable-arrays proof. -/

open Finset ExchangeableArrays.HankelHookInduction

namespace SymplecticOrthogonal.JacobiHankelDegree

noncomputable section

abbrev Moment := ℕ → ℝ → ℝ → ℝ → ℝ

/-- A polynomial expansion after clearing a prescribed power of time. -/
abbrev Cleared (W D B : ℕ) (J : JacobiMomentJets) (F : Moment) : Prop :=
  JacobiMonomialExpansion W D B J (fun N a b t => t^W * F N a b t)

/-- The polynomial witness at one size and one set of higher-time marks.
A normalized nonempty hook has one less unit of rank and parameter degree. -/
def HookExpanded {k : ℕ} (J : JacobiMomentJets) (x : Index k) : Prop :=
  (x.size = 0 → Cleared x.weight x.coefficientDegree x.rank J
    (fun N a b t => jacobiScaledEmptyJet N a b x.times t)) ∧
  ∀ i : Fin x.size, Cleared x.weight x.coefficientDegree x.rank J
    (fun N a b t => jacobiScaledHookJet N a b x.times x.size i t)

namespace Cleared

protected theorem congr {W D B : ℕ} {J : JacobiMomentJets} {F G : Moment}
    (h : Cleared W D B J F)
    (heq : ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t → G N a b t = F N a b t) :
    Cleared W D B J G :=
  JacobiMonomialExpansion.congr h fun N a b t hN hb ha ht =>
    congrArg (fun x : ℝ => t^W * x) (heq N a b t hN hb ha ht)

protected theorem add {W D B : ℕ} {J : JacobiMomentJets} {F G : Moment}
    (hF : Cleared W D B J F) (hG : Cleared W D B J G) :
    Cleared W D B J (fun N a b t => F N a b t + G N a b t) :=
  JacobiMonomialExpansion.congr (JacobiMonomialExpansion.add hF hG)
    fun _ _ _ _ _ _ _ _ => mul_add _ _ _

protected theorem sum {W D B : ℕ} {J : JacobiMomentJets} {ι : Type*}
    {s : Finset ι} {F : ι → Moment} (hF : ∀ i ∈ s, Cleared W D B J (F i)) :
    Cleared W D B J (fun N a b t => ∑ i ∈ s, F i N a b t) :=
  JacobiMonomialExpansion.congr (JacobiMonomialExpansion.sum hF)
    fun _ _ _ _ _ _ _ _ => mul_sum _ _ _

protected theorem zero {W D B : ℕ} {J : JacobiMomentJets} :
    Cleared W D B J (fun _ _ _ _ => 0) := by
  refine ⟨[], by simp, ?_⟩
  simp

/-- Add a single Laurent monomial to a lower jet. The time factor used
to clear its pole is included in the top-rank time estimate. -/
theorem poleMonomial {W D B W' D' B' : ℕ} {J : JacobiMomentJets} {F : Moment}
    (hF : Cleared W' D' B' J F) (c : ℝ) {p v n r s : ℕ}
    (hW : W'+p ≤ W) (hv : v ≤ p) (hPos : 0 < W → 0 < W' ∨ 0 < W-(W'+p)+v)
    (hn : n+2*D' ≤ 2*D) (hShape : r+s+D' ≤ D) (hB : B' ≤ B)
    (hTop : n+2*D' = 2*D → W-(W'+p)+v+B' ≤ B)
    (hInd : n+2*D' = 2*D → s = 0) :
    Cleared W D B J (fun N a b t => c * t^v * (N:ℝ)^n * a^r * b^s * F N a b t / t^p) := by
  let d := W-(W'+p)
  have hd : d+W'+p = W := by omega
  refine JacobiMonomialExpansion.congr
    (JacobiMonomialExpansion.multiply hF c (i := d+v) (j := n) (r := r) (s := s)
      (by omega) hPos hn hShape hB hTop hInd) ?_
  intro N a b t hN hb ha ht
  dsimp only
  rw [← hd, pow_add, pow_add, pow_add]
  field_simp

protected theorem scale {W D B : ℕ} {J : JacobiMomentJets} {F : Moment}
    (hF : Cleared W D B J F) (c : ℝ) : Cleared W D B J (fun N a b t => c * F N a b t) := by
  refine (poleMonomial hF c (W:=W) (D:=D) (B:=B) (p:=0) (v:=0) (n:=0) (r:=0) (s:=0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).congr ?_
  intro N a b t _ _ _ _
  simp

protected theorem sub {W D B : ℕ} {J : JacobiMomentJets} {F G : Moment}
    (hF : Cleared W D B J F) (hG : Cleared W D B J G) :
    Cleared W D B J (fun N a b t => F N a b t - G N a b t) :=
  (hF.add (hG.scale (-1))).congr fun _ _ _ _ _ _ _ _ => by ring

/-- Base jets differentiate to the next member of the same family. -/
def SuccessorJets (J : JacobiMomentJets) : Prop :=
  ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t → ∀ m : ℕ,
    HasDerivAt (J N a b m) (J N a b (m+1) t) t

/-- The source term budget doubles in the Jacobi rank, where a first-time
rescaling contributes `N²`. The shape and time estimates are unchanged. -/
theorem termBudget {k : ℕ} {x y : Index k} {J : JacobiMomentJets} {F : Moment}
    {pole d v n s np a b : ℕ} (hF : Cleared y.weight y.coefficientDegree y.rank J F)
    (hJ : SuccessorJets J) (C : ℝ) (h : TermBudget y x pole d v n s)
    (hn : np ≤ 2*n) (hab : a+b ≤ s) (hy : 0 < y.weight ∨ 0 < d)
    (hbInd : b = 0 ∨ np < 2*n) :
    Cleared x.weight x.coefficientDegree x.rank J
      (fun N A B t => C*t^v*(N:ℝ)^np*A^a*B^b*iteratedDeriv d (F N A B) t / t^pole) := by
  have hD := JacobiMonomialExpansion.iteratedDeriv hF hJ d
  have hW := h.weight
  have hT := h.time
  have hB := h.jet
  have hR := h.rank
  have hS := h.parameter
  refine poleMonomial hD C (p := pole) (v := v) (n := np) (r := a) (s := b)
    (by omega) hT (fun _ => Or.inl (by omega)) (by omega) (by omega) hB ?_ ?_
  · intro hR'
    have heq : y.coefficientDegree+n = x.coefficientDegree := by omega
    have htop := h.top heq
    simp only [Index.weight] at *
    omega
  · intro hR'
    rcases hbInd with hb | hb
    · exact hb
    · omega

end Cleared
end
end SymplecticOrthogonal.JacobiHankelDegree
