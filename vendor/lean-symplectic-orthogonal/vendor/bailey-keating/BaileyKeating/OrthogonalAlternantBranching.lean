import BaileyKeating.OrthogonalGeometricExpansion
import BaileyKeating.OrthogonalGeneralReflection

/-! # The matching type-D cosine-alternant branching recurrence

The two interval expansions combine by the exact geometric boundary identity.
The general intermediate-row reflection supplies the reciprocal Laurent term.
The constant-column factor is retained until the final cancellation.
-/

noncomputable section
namespace BaileyKeating.TypeD
open Matrix Finset
open TypeC (RectanglePartition bordered)
variable {K : Type*} [Field K] {m N : ℕ}

theorem geometricKernel_complement (d : ℕ) (z : Kˣ) :
    2*(z : K)-((z : K)-(z : K)⁻¹)*TypeC.geometricKernel d z=
      (z : K)*(1+(z : K)^(-2*(d : ℤ))) := by
  rw [geometricKernel_boundary,mul_add,mul_one]
  have h : (z : K)*(z : K)^(-2*(d : ℤ))=(z : K)^(1-2*(d : ℤ)) := by
    calc
      _ = (z : K)^(1 : ℤ)*(z : K)^(-2*(d : ℤ)) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ (Units.ne_zero z)]; rfl
  rw [h]
  ring

theorem printedCharacterAlternant_branching (lam : RectanglePartition (m+2) N)
    (x : Fin (m+1) → Kˣ) (z : Kˣ) :
    (printedCharacterAlternant lam (Fin.snoc x z)).det =
      (if (lam.val (Fin.last (m+1))).val=0 then 2 else 1)*
        (∏ j,(TypeC.spectralCoordinate x j-TypeC.spectralCoordinate (fun _ : Fin 1 => z) 0))*
        ∑ nu : RectanglePartition (m+1) N,
          (characterAlternant nu x).det*Orthogonal.branchingKernel lam nu z := by
  let a := characterDegree lam
  let V : K := ∏ j,(TypeC.spectralCoordinate x j-TypeC.spectralCoordinate (fun _ : Fin 1 => z) 0)
  let P : K := ∏ i,(z : K)^((a i : ℤ)-1)
  let A : K := (bordered (fun i j => outerKernel (a i) z (x j)) (fun _ => 1)).det
  let B : K := (bordered (fun i j => outerKernel (a i) z (x j)) (fun i => TypeC.geometricKernel (a i) z)).det
  let f (b : Orthogonal.Branch lam) : K := (characterAlternant b.nu x).det*(z : K)^b.exponent
  let d (b : Orthogonal.Branch lam) : ℕ := min (lam.val (Fin.last (m+1))).val (b.nu.val (Fin.last m)).val
  have hA : P*(z : K)*A=∑ b : Orthogonal.Branch lam,f b := outer_ones_det_eq_branches lam z x
  have hB : P*(z : K)*B=∑ b : Orthogonal.Branch lam,f b*TypeC.geometricKernel (d b) z :=
    outer_geometric_det_eq_branches lam z x
  have hm : printedCharacterAlternant lam (Fin.snoc x z)=
      bordered (fun i j => powerSum (a i) (x j)) (fun i => powerSum (a i) z) := by
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp only [printedCharacterAlternant,of_apply,Fin.snoc_last,Fin.snoc_castSucc,
        TypeC.bordered_last,TypeC.bordered_castSucc,powerSum,a]
  have hraw : (printedCharacterAlternant lam (Fin.snoc x z)).det=
      V*(∑ b : Orthogonal.Branch lam,f b*(1+(z : K)^(-2*(d b : ℤ)))) := by
    apply mul_right_cancel₀ (Units.ne_zero z)
    rw [hm,kernelMatrix_det,kernelMatrix_det_split]
    calc
      _ = V*(2*(z : K)*(P*(z : K)*A)-((z : K)-(z : K)⁻¹)*(P*(z : K)*B)) := by
        dsimp only [V,P,A,B]
        ring
      _ = V*(2*(z : K)*(∑ b,f b)-((z : K)-(z : K)⁻¹)*(∑ b,f b*TypeC.geometricKernel (d b) z)) := by rw [hA,hB]
      _ = V*(∑ b : Orthogonal.Branch lam,f b*(2*(z : K)-
          ((z : K)-(z : K)⁻¹)*TypeC.geometricKernel (d b) z)) := by
        simp only [mul_sum,mul_sub,← sum_sub_distrib]
        apply sum_congr rfl
        intro b _
        ring
      _ = _ := by
        simp_rw [geometricKernel_complement]
        simp only [mul_sum,Finset.sum_mul]
        apply sum_congr rfl
        intro b _
        ring
  have hs : (∑ b : Orthogonal.Branch lam,f b*(1+(z : K)^(-2*(d b : ℤ))))=
      (if (lam.val (Fin.last (m+1))).val=0 then 2 else 1)*
        ∑ nu : RectanglePartition (m+1) N,(characterAlternant nu x).det*Orthogonal.branchingKernel lam nu z := by
    rw [← Equiv.sum_comp (Orthogonal.branchByNuEquiv lam).symm,Fintype.sum_sigma,mul_sum]
    apply sum_congr rfl
    intro nu _
    change (∑ q : Orthogonal.Intermediate lam nu,(characterAlternant nu x).det*
      (z : K)^Orthogonal.intermediateExponent lam nu q*(1+(z : K)^(-2*
        (min (α := ℕ) (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val : ℤ))))=_
    simp only [mul_assoc]
    rw [← mul_sum,Orthogonal.intermediate_cosine_coefficient]
    ring
  rw [hraw,hs]
  ring

theorem characterAlternant_branching [CharZero K] (lam : RectanglePartition (m+2) N)
    (x : Fin (m+1) → Kˣ) (z : Kˣ) :
    (characterAlternant lam (Fin.snoc x z)).det =
      (∏ j,(TypeC.spectralCoordinate x j-TypeC.spectralCoordinate (fun _ : Fin 1 => z) 0))*
        ∑ nu : RectanglePartition (m+1) N,(characterAlternant nu x).det*Orthogonal.branchingKernel lam nu z := by
  let c : K := if (lam.val (Fin.last (m+1))).val=0 then 2 else 1
  have hc : c ≠ 0 := by dsimp [c]; split <;> norm_num
  apply mul_left_cancel₀ hc
  have h := printedCharacterAlternant_branching lam x z
  rw [printedCharacterAlternant_det] at h
  simpa only [mul_assoc,c] using h

theorem normalizedDenominator_snoc (x : Fin (m+1) → Kˣ) (z : Kˣ) :
    (normalizedDenominator (Fin.snoc x z)).det=
      (∏ j,(TypeC.spectralCoordinate x j-TypeC.spectralCoordinate (fun _ : Fin 1 => z) 0))*
        (normalizedDenominator x).det := by
  have h := normalizedDenominator_append x (fun _ : Fin 1 => z)
  rw [Fin.append_right_eq_snoc] at h
  have h1 : (normalizedDenominator (fun _ : Fin 1 => z)).det=1 := by
    simp only [Matrix.det_fin_one,normalizedDenominator,of_apply,Fin.val_zero,Nat.sub_self,
      normalizedLaurentPower,if_true]
  rw [h1,mul_one] at h
  simp only [Fin.prod_univ_one] at h
  exact h.trans (mul_comm _ _)

end BaileyKeating.TypeD
