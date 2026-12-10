module

public import SymplecticOrthogonal.JacobiMixedWardRules

/-! Conversion between multiplicity vectors and lists of insertion orders.
Order-one factors can be adjoined explicitly when passing to the hard edge. -/

open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open JacobiMixedPolynomialInduction

def jacobiPartitionOrders {k : ℕ} (n : Fin k → ℕ) : List ℕ :=
  (List.finRange k).flatMap fun j => List.replicate (n j) (j.val + 2)

private theorem two_le_of_mem_jacobiPartitionOrders {k : ℕ} {n : Fin k → ℕ} {a : ℕ}
    (ha : a ∈ jacobiPartitionOrders n) : 2 ≤ a := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ha
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hj
  omega

theorem jacobiPartitionOrders_positive {k : ℕ} (n : Fin k → ℕ) :
    Positive (jacobiPartitionOrders n) :=
  fun _ ha => (by decide : 0 < 2).trans_le (two_le_of_mem_jacobiPartitionOrders ha)

@[simp] theorem jacobiPartitionOrders_length {k : ℕ} (n : Fin k → ℕ) :
    (jacobiPartitionOrders n).length = ∑ j, n j := by
  simp [jacobiPartitionOrders, ← Fin.sum_univ_def]

@[simp] theorem jacobiPartitionOrders_weight {k : ℕ} (n : Fin k → ℕ) :
    weight (jacobiPartitionOrders n) = insertionWeight n := by
  simp [weight, jacobiPartitionOrders, List.flatMap_def, List.sum_flatten, List.map_map,
    Function.comp_def, insertionWeight, ← Fin.sum_univ_def, Nat.mul_comm]

@[simp] theorem jacobiPartitionOrders_higher {k : ℕ} (n : Fin k → ℕ) :
    higher (jacobiPartitionOrders n) = ∑ j, n j := by
  rw [← jacobiPartitionOrders_length n]
  exact List.countP_eq_length.mpr fun _ ha => by simpa using two_le_of_mem_jacobiPartitionOrders ha

private theorem insertionWeight_eq {k : ℕ} (n : Fin k → ℕ) :
    insertionWeight n = derivativeBound n + ∑ j, n j := by
  simp only [insertionWeight, derivativeBound, show ∀ j : Fin k, j.val + 2 = j.val + 1 + 1 from
    fun _ => rfl, Nat.add_mul, one_mul, Finset.sum_add_distrib]

theorem jacobiListProduct_jacobiPartitionOrders {N k : ℕ} (n : Fin k → ℕ) (x : Fin N → ℝ) :
    jacobiListProduct (jacobiPartitionOrders n) x = ∏ i, finitePowerSum (i.val+2) x ^ n i := by
  simp [jacobiListProduct, jacobiPartitionOrders, List.flatMap_def, List.map_flatten,
    List.prod_flatten, List.map_map, Function.comp_def, ← Fin.prod_univ_def]

/-- Lists of insertions with the first inverse power sum kept separately. -/
def jacobiOrdersWithOne {k : ℕ} (r : ℕ) (n : Fin k → ℕ) : List ℕ :=
  List.replicate r 1 ++ jacobiPartitionOrders n

theorem jacobiOrdersWithOne_positive {k : ℕ} (r : ℕ) (n : Fin k → ℕ) :
    Positive (jacobiOrdersWithOne r n) := by
  intro j hj
  obtain hj | hj := List.mem_append.mp hj
  · simp [(List.mem_replicate.mp hj).2]
  · exact jacobiPartitionOrders_positive n j hj

@[simp] theorem jacobiOrdersWithOne_length {k : ℕ} (r : ℕ) (n : Fin k → ℕ) :
    (jacobiOrdersWithOne r n).length = r + ∑ j, n j := by
  simp [jacobiOrdersWithOne]

@[simp] theorem jacobiOrdersWithOne_weight {k : ℕ} (r : ℕ) (n : Fin k → ℕ) :
    weight (jacobiOrdersWithOne r n) = r + insertionWeight n := by
  change (List.replicate r 1 ++ jacobiPartitionOrders n).sum = _
  rw [List.sum_append]
  change weight (List.replicate r 1) + weight (jacobiPartitionOrders n) = _
  simp

@[simp] theorem jacobiOrdersWithOne_higher {k : ℕ} (r : ℕ) (n : Fin k → ℕ) :
    higher (jacobiOrdersWithOne r n) = ∑ j, n j := by
  change List.countP (fun x : ℕ => 2 ≤ x) (List.replicate r 1 ++ jacobiPartitionOrders n) = _
  rw [List.countP_append]
  change higher (List.replicate r 1) + higher (jacobiPartitionOrders n) = _
  simp

@[simp] theorem jacobiOrdersWithOne_excess {k : ℕ} (r : ℕ) (n : Fin k → ℕ) :
    excess (jacobiOrdersWithOne r n) = derivativeBound n := by
  simp only [excess, jacobiOrdersWithOne_weight, jacobiOrdersWithOne_length, insertionWeight_eq n]
  omega

@[simp] theorem jacobiOrdersWithOne_budget {k : ℕ} (r : ℕ) (n : Fin k → ℕ) :
    budget (jacobiOrdersWithOne r n) = r + derivativeBound n := by
  simp only [budget, jacobiOrdersWithOne_weight, jacobiOrdersWithOne_higher, insertionWeight_eq n]
  omega

theorem jacobiListProduct_jacobiOrdersWithOne {N k : ℕ} (r : ℕ) (n : Fin k → ℕ)
    (x : Fin N → ℝ) :
    jacobiListProduct (jacobiOrdersWithOne r n) x =
      (finitePowerSum 1 x)^r * ∏ i, finitePowerSum (i.val+2) x ^ n i := by
  rw [← jacobiListProduct_jacobiPartitionOrders n x]
  simp [jacobiOrdersWithOne, jacobiListProduct]

theorem jacobiNormalizedListMoment_ordersWithOne_zero {k : ℕ} (N : ℕ) (a b : ℝ)
    (n : Fin k → ℕ) (t : ℝ) :
    jacobiNormalizedListMoment N a b (jacobiOrdersWithOne 0 n) t = jacobiMixed N a b n t := by
  unfold jacobiNormalizedListMoment jacobiUnscaledListMoment jacobiDampedListProduct
    jacobiMixed jacobiMixedIntegrand
  simp only [jacobiOrdersWithOne_length, zero_add, jacobiListProduct_jacobiOrdersWithOne,
    pow_zero, one_mul, ← pow_mul, scaledJacobiPowerSum_eq, mul_one]
  congr 2
  funext x
  congr 2
  ring

end SymplecticOrthogonal
