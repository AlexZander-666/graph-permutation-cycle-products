import P18.Layers

/-! # Casting the residual matching count to a subtype cardinality -/

noncomputable section
open Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

abbrev SwapJ (A : Core G) (j : ℕ) := {T : Residual G A // T.val.val.card = j}

lemma card_size {α : Type*} [Fintype α] (f : α → ℕ) (j : ℕ) :
    Nat.card {t // f t = j} = (univ.filter fun t ↦ f t = j).card :=
  Nat.card_eq_fintype_card.trans (Fintype.card_subtype (fun t ↦ f t = j))

lemma count_swapJ (A : Core G) (j : ℕ) :
    Nat.card (SwapJ A j) = matchingCount G A j :=
  card_size (fun T : Residual G A ↦ T.val.val.card) j

end P18
