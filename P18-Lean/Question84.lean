import P18.Bridge

/-! # Question 8.4 for unweighted graph-supported permutations
The only inputs are a finite type V and a simple graph G. No connectivity, order,
realizability, distinct-length, sign, or counting hypothesis is imposed.
-/

noncomputable section
open Equiv
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Test membership of the pair-product vectors in the space spanned by graph rows.
The test itself contains no total order, orientation, or polynomial of an order. -/
theorem classification :
    (Set.range (polyNat G)).ncard = N G ↔
      ∀ B : Block G, ∀ c d : Perm V, genuine G B c → genuine G B d →
        (relations G).mkQ (productRow B c d) ∈ words G (N G - 1) :=
  question84_natural G

/-- Number of distinct unweighted polynomials, including when strict inequality holds. -/
theorem number :
    (Set.range (polyNat G)).ncard = Module.finrank ℚ (words G (N G - 1)) :=
  count_natural G

/-- Equivalent test without computing the Tutte bound in advance. -/
theorem classification_stable :
    (Set.range (polyNat G)).ncard = N G ↔ ∃ k : ℕ, stable G k ∧ recoverAt G k :=
  ⟨fun h ↦ ⟨_,stable_by_bound G,(test_when_stable G (stable_by_bound G)).mp h⟩,
   fun h ↦ h.elim fun _ k ↦ early_recovery G k.2⟩

/-- Every collision between different similarity classes can be found by the
inhomogeneous equality on leading matching columns and the shorter-cycle correction. -/
theorem classification_layers :
    (Set.range (polyNat G)).ncard = N G ↔
      ∀ D E : Orient G, (∀ b ∈ box (Fintype.card V),
        lead D b - lead E b = correction E b - correction D b) → sameLong D E :=
  by
    rw [natural_count,← bound_eq_N,full_balance_iff]
    simp only [common_sign]

end P18
