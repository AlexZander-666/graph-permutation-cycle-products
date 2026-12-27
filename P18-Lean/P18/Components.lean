import P18.Sources

/-! # A canonical decomposition of each edge subset by the component of a marked vertex -/

noncomputable section
open Finset Relation
open scoped Classical

namespace P18
variable {V : Type*} {G : SimpleGraph V} {S W : Finset V} {A B : Finset (Sym2 V)} {x : V}

def joins (W : Finset V) (A : Finset (Sym2 V)) : Prop :=
  ∀ S : Finset V, S ⊆ W → S.Nonempty → S ≠ W →
    ∃ u ∈ S, ∃ v ∈ W, v ∉ S ∧ s(u,v) ∈ A

lemma joins_closed (h : joins W A) (hs : S ⊆ W) (hn : S.Nonempty)
    (hc : ∀ ⦃u v⦄, u ∈ S → v ∈ W → s(u,v) ∈ A → v ∈ S) : S = W :=
  Classical.byContradiction fun he ↦
    (h S hs hn he).elim fun _ k ↦ k.2.elim fun _ m ↦ m.2.1 (hc k.1 m.1 m.2.2)

variable [Fintype V]
def comp (x : V) (A : Finset (Sym2 V)) : Finset V :=
  univ.filter (ReflTransGen (fun u v ↦ s(u,v) ∈ A) x)

lemma comp_iff {u : V} : u ∈ comp x A ↔ ReflTransGen (fun a b ↦ s(a,b) ∈ A) x u :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma comp_self (x : V) (A : Finset (Sym2 V)) : x ∈ comp x A := comp_iff.mpr .refl

lemma comp_step {u v : V} (hu : u ∈ comp x A) (he : s(u,v) ∈ A) : v ∈ comp x A :=
  comp_iff.mpr ((comp_iff.mp hu).tail he)

lemma comp_minimal (hx : x ∈ S)
    (h : ∀ ⦃u v⦄, u ∈ S → s(u,v) ∈ A → v ∈ S) : comp x A ⊆ S :=
  fun _ hv ↦ by
    have k := comp_iff.mp hv
    clear hv
    induction k with
    | refl => exact hx
    | tail _ he ih => exact h ih he

lemma comp_subset (hx : x ∈ W) (ha : A ⊆ ed G W) : comp x A ⊆ W :=
  comp_minimal hx fun _ _ _ he ↦ (ed_mem.mp (ha he)).2.1

lemma comp_constant (p : V → Prop)
    (h : ∀ ⦃u v⦄, u ∈ comp x A → s(u,v) ∈ A → (p u ↔ p v))
    {v : V} (hv : v ∈ comp x A) : p x ↔ p v :=
  by
    have k := comp_iff.mp hv
    clear hv
    induction k with
    | refl => exact Iff.rfl
    | tail k he ih => exact ih.trans (h (comp_iff.mpr k) he)

variable [DecidableEq V]

lemma comp_joins (x : V) (ha : A ⊆ ed G W) :
    joins (comp x A) (A ∩ ed G (comp x A)) :=
  fun S hs hn hne ↦ by
    by_contra h
    have keep : ∀ ⦃u v⦄, u ∈ comp x A → s(u,v) ∈ A → u ∈ S → v ∈ S :=
      fun u v hu he hm ↦ Classical.byContradiction fun hv ↦
        h ⟨u,hm,v,comp_step hu he,hv, mem_inter.mpr
          ⟨he,ed_mem.mpr ⟨hu,comp_step hu he,(ed_mem.mp (ha he)).2.2⟩⟩⟩
    have hc : ∀ v ∈ comp x A, x ∈ S ↔ v ∈ S :=
      fun _ hv ↦ comp_constant (· ∈ S) (fun _ _ hu he ↦
        ⟨keep hu he,keep (comp_step hu he) (Sym2.eq_swap ▸ he)⟩) hv
    obtain ⟨u,hu⟩ := hn
    exact hne (Subset.antisymm hs fun v hv ↦ (hc v hv).mp ((hc u (hs hu)).mpr hu))

lemma comp_split (x : V) (ha : A ⊆ ed G W) :
    (A ∩ ed G (comp x A)) ∪ (A ∩ ed G (W \ comp x A)) = A :=
  Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    fun e ↦ Sym2.inductionOn e fun u v he ↦
      have k := ed_mem.mp (ha he)
      if h : u ∈ comp x A then
        mem_union.mpr (Or.inl (mem_inter.mpr ⟨he, ed_mem.mpr
          ⟨h,comp_step h he,k.2.2⟩⟩))
      else
        have hv : v ∉ comp x A := fun hv ↦ h (comp_step hv (Sym2.eq_swap ▸ he))
        mem_union.mpr (Or.inr (mem_inter.mpr ⟨he, ed_mem.mpr
          ⟨mem_sdiff.mpr ⟨k.1,h⟩,mem_sdiff.mpr ⟨k.2.1,hv⟩,k.2.2⟩⟩))

lemma comp_recover (hx : x ∈ S) (ha : A ⊆ ed G S) (hb : B ⊆ ed G (W \ S))
    (hj : joins S A) : comp x (A ∪ B) = S :=
  have hs : comp x (A ∪ B) ⊆ S := comp_minimal hx fun _ _ h he ↦
    (mem_union.mp he).elim (fun k ↦ (ed_mem.mp (ha k)).2.1)
      fun k ↦ ((mem_sdiff.mp (ed_mem.mp (hb k)).1).2 h).elim
  joins_closed hj hs ⟨x,comp_self _ _⟩ fun _ _ hu _ he ↦
    comp_step hu (mem_union.mpr (Or.inl he))

lemma ed_disjoint (G : SimpleGraph V) (W S : Finset V) :
    Disjoint (ed G S) (ed G (W \ S)) :=
  disjoint_left.mpr fun {e} ↦ Sym2.inductionOn e fun _ _ a b ↦
    (mem_sdiff.mp (ed_mem.mp b).1).2 (ed_mem.mp a).1

omit [Fintype V] in
lemma take_left {α : Type*} [DecidableEq α] {a b s t : Finset α}
    (h : Disjoint s t) (ha : a ⊆ s) (hb : b ⊆ t) : (a ∪ b) ∩ s = a :=
  Finset.ext fun _ ↦ mem_inter.trans <|
    ⟨fun k ↦ (mem_union.mp k.1).resolve_right (fun m ↦ disjoint_left.mp h k.2 (hb m)),
     fun k ↦ ⟨mem_union.mpr (Or.inl k),ha k⟩⟩

end P18
