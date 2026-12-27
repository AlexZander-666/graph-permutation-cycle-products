import P18.Similarity
import P18.Layers

/-! # The block upper bound and a test for equality using all corrected matching rows -/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def realize (a : Classes G) := (signature_onto G a).choose

lemma realize_spec (a : Classes G) : signature (realize G a) = a :=
  (signature_onto G a).choose_spec

def classValue (a : Classes G) : Set.range (packTable G) :=
  Set.rangeFactorization (packTable G) (realize G a)

lemma class_value (D : Orient G) :
    classValue G (signature D) = Set.rangeFactorization (packTable G) D :=
  Subtype.ext <| similar_table _ _ ((signature_iff _ _).mp (realize_spec G (signature D)))

lemma class_value_surjective : Function.Surjective (classValue G) :=
  fun y ↦ y.property.elim fun D h ↦ ⟨signature D,
    (class_value G D).trans (Subtype.ext h)⟩

lemma table_card : Nat.card (Set.range (packTable G)) = (Set.range (original G)).ncard :=
  (Nat.card_coe_set_eq _).trans (congrArg Set.ncard (same_range G).symm)

theorem upper_bound : (Set.range (eulerian G)).ncard ≤ bound G :=
  by
    rw [polynomial_count,← table_card,← classes_card]
    exact Nat.card_le_card_of_surjective _ (class_value_surjective G)

theorem attains_iff_class_injective :
    attains G ↔ Function.Injective (classValue G) :=
  have ha : attains G ↔ Nat.card (Classes G) = Nat.card (Set.range (packTable G)) :=
    by rw [classes_card,table_card,attains,eq_comm]
  ha.trans ⟨fun h ↦ ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨class_value_surjective G,h⟩).1,
    fun h ↦ Nat.card_congr (Equiv.ofBijective _ ⟨h,class_value_surjective G⟩)⟩

theorem attains_iff_separates :
    attains G ↔ ∀ D E : Orient G, packTable G D = packTable G E → similar D E :=
  (attains_iff_class_injective G).trans <|
    ⟨fun h D E he ↦ (signature_iff D E).mp <| h <| (class_value G D).trans <|
       (Subtype.ext he).trans (class_value G E).symm,
     fun h a b he ↦ (realize_spec G a).symm.trans <|
       ((signature_iff _ _).mpr (h (realize G a) (realize G b)
         (congrArg Subtype.val he))).trans (realize_spec G b)⟩

theorem attains_iff_matching :
    attains G ↔ ∀ D E : Orient G, matchedTable G D = matchedTable G E → similar D E :=
  by simp only [attains_iff_separates,packing_expansion]

theorem attains_iff_order_similar :
    (Set.range (eulerian G)).ncard = bound G ↔
      ∀ o p, eulerian G o = eulerian G p → similar (induce G o) (induce G p) :=
  by
    rw [polynomial_count]
    change attains G ↔ _
    rw [attains_iff_separates]
    constructor
    · intro h o p he
      exact h _ _ ((table_eq G o).symm.trans <| (eulerian_coeff G o).symm.trans <|
        (congrArg readCoeffs he).trans <| (eulerian_coeff G p).trans (table_eq G p))
    · intro h D E he
      obtain ⟨o,rfl⟩ := induce_surjective G D
      obtain ⟨p,rfl⟩ := induce_surjective G E
      exact h o p (readCoeffs_injective <| (eulerian_coeff G o).trans <|
        (table_eq G o).trans <| he.trans <| (table_eq G p).symm.trans (eulerian_coeff G p).symm)

end P18
