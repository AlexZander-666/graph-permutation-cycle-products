import P18.Maximal
import P18.TuttePoly

/-! # All maximal blocks, including the one-vertex factors, exactly as in Section 3 -/

noncomputable section
open Equiv Equiv.Perm Finset MvPolynomial
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

abbrev SubgraphData (V : Type*) := Finset V × Finset (Sym2 V)

def allBlocks : Finset (SubgraphData V) :=
  univ.filter (fun H ↦ maximalBlock G H.1 H.2)

lemma allBlocks_iff {H : SubgraphData V} :
    H ∈ allBlocks G ↔ maximalBlock G H.1 H.2 :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- The standard subset expansion on the connected block H, using the full
vertex set H.1 for every spanning subset, including subsets with isolated vertices. -/
def tutteOn (H : SubgraphData V) : MvPolynomial Bool ℤ :=
  ∑ A ∈ H.2.powerset,
    let k := (parts H.1 A).card
    (X false - 1)^(k - 1) * (X true - 1)^(A.card + k - H.1.card)

def blockFactor (H : SubgraphData V) : ℕ :=
  ((MvPolynomial.eval at10 (tutteOn H)).toNat + 1) / 2

def N : ℕ := ∏ H ∈ allBlocks G, blockFactor H

lemma singleton_of_empty {H : SubgraphData V} (h : H ∈ allBlocks G) (he : H.2 = ∅) :
    ∃ x, H.1 = {x} :=
  by
    obtain ⟨x,hx⟩ := ((allBlocks_iff G).mp h).1.1
    refine ⟨x,(joins_closed ((allBlocks_iff G).mp h).1.2.2.1 (singleton_subset_iff.mpr hx)
      (singleton_nonempty _) ?_).symm⟩
    exact fun _ _ _ _ k ↦ (notMem_empty _ (he ▸ k)).elim

lemma singleton_tutte (x : V) : tutteOn ({x},∅) = 1 :=
  by simp [tutteOn,parts]

lemma empty_factor {H : SubgraphData V} (h : H ∈ allBlocks G) (he : H.2 = ∅) :
    blockFactor H = 1 :=
  by
    obtain ⟨x,hx⟩ := singleton_of_empty G h he
    have e : H = ({x},∅) := Prod.ext hx he
    rw [e,blockFactor,singleton_tutte,map_one]
    rfl

def nonemptyBlocks := (allBlocks G).filter fun H ↦ H.2.Nonempty

lemma tutte_product :
    tutteBound G = ∏ H ∈ nonemptyBlocks G, blockFactor H :=
  Finset.prod_bij (fun B _ ↦ (vertices B.val,B.val))
    (fun B _ ↦ mem_filter.mpr
      ⟨(allBlocks_iff G).mpr (block_maximal B),block_nonempty B⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Prod.snd h))
    (fun _ h ↦
      have k := mem_filter.mp h
      (maximal_block ((allBlocks_iff G).mp k.1) k.2).elim fun B e ↦
        ⟨B,mem_univ _, Prod.ext e.1.symm e.2.symm⟩)
    (fun _ _ ↦ rfl)

theorem bound_eq_N : bound G = N G :=
  (bound_eq_tutte G).trans <| (tutte_product G).trans <| prod_subset (filter_subset _ _)
    fun _ h hn ↦ empty_factor G h (not_nonempty_iff_eq_empty.mp
      fun k ↦ hn (mem_filter.mpr ⟨h,k⟩))

theorem all_similarity_classes :
    (Set.range (signature ∘ induce G)).ncard = N G :=
  (similarity_count G).trans (bound_eq_N G)

theorem all_upper : (Set.range (eulerian G)).ncard ≤ N G :=
  (upper_bound G).trans_eq (bound_eq_N G)

theorem exact_count :
    (Set.range (eulerian G)).ncard = Module.finrank ℚ (words G (N G - 1)) :=
  by rw [← bound_eq_N]; exact bounded_count G

theorem question_8_4 :
    (Set.range (eulerian G)).ncard = N G ↔
      ∀ B : Block G, ∀ c d : Perm V, (relations G).mkQ (productRow B c d) ∈ words G (N G - 1) :=
  by rw [← bound_eq_N]; exact full_recovery_iff G

end P18
