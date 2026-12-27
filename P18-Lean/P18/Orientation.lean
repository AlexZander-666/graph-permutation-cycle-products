import Mathlib.Order.Extension.Well
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Card

/-! # The orientation domain and its exact link to *all* vertex orders -/

noncomputable section

namespace P18

variable {V : Type*} (G : SimpleGraph V)

/-- A relation orients exactly the edges. On a finite set well-foundedness forbids cycles. -/
def Orient := {D : V → V → Prop // WellFounded D ∧
  ∀ u v, G.Adj u v ↔ D u v ∨ D v u}

instance [Finite V] : Finite (Orient G) :=
  inferInstanceAs (Finite {D : V → V → Prop // WellFounded D ∧
    ∀ u v, G.Adj u v ↔ D u v ∨ D v u})

variable [Finite V]

def induce (o : LinearOrder V) : Orient G :=
  letI : LinearOrder V := o
  ⟨fun u v ↦ G.Adj u v ∧ u < v,
    (Finite.wellFounded_of_trans_of_irrefl (· < · : V → V → Prop)).mono fun _ _ h ↦ h.2,
    fun _ _ ↦ ⟨fun h ↦ (lt_or_gt_of_ne h.ne).imp (And.intro h) (And.intro h.symm),
      fun h ↦ h.elim And.left fun m ↦ m.1.symm⟩⟩

lemma induce_surjective : Function.Surjective (induce G) :=
  fun D ↦
    letI : IsWellFounded V D.val := ⟨D.property.1⟩
    letI ord : LinearOrder V := IsWellFounded.wellOrderExtension D.val
    have extD : ∀ {u v}, D.val u v → u < v :=
      fun {_ _} h ↦ Prod.Lex.left _ _ (IsWellFounded.rank_lt_of_rel h)
    ⟨ord, Subtype.ext <| funext fun u ↦ funext fun v ↦ propext
      (show (G.Adj u v ∧ u < v) ↔ D.val u v from
        ⟨fun h ↦ ((D.property.2 u v).mp h.1).resolve_right (fun hv ↦ lt_asymm h.2 (extD hv)),
         fun h ↦ ⟨(D.property.2 u v).mpr (Or.inl h), extD h⟩⟩)⟩

end P18

