import P18.BlockGraph

/-! # Components of a spanning edge subset and the natural-number nullity -/

noncomputable section
open Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A : Finset (Sym2 V)} {W : Finset V}

def parts (W : Finset V) (A : Finset (Sym2 V)) := W.image fun x ↦ comp x A

lemma mem_parts {x : V} (hx : x ∈ W) (A : Finset (Sym2 V)) :
    comp x A ∈ parts W A :=
  mem_image_of_mem (fun u ↦ comp u A) hx

lemma parts_pos (hw : W.Nonempty) (A : Finset (Sym2 V)) : 0 < (parts W A).card :=
  card_pos.mpr (hw.image _)

omit [DecidableEq V] in
lemma connected_reach (ha : A ⊆ ed G W) (hj : joins W A) {x : V} (hx : x ∈ W) :
    comp x A = W :=
  joins_closed hj (comp_subset hx ha) ⟨x,comp_self x A⟩ (fun _ _ k _ h ↦ comp_step k h)

lemma one_part (hw : W.Nonempty) (ha : A ⊆ ed G W) :
    (parts W A).card = 1 ↔ joins W A :=
  by
    obtain ⟨x,hx⟩ := hw
    constructor
    · intro he
      obtain ⟨C,hC⟩ := card_eq_one.mp he
      have eq : ∀ v ∈ W, comp v A = C :=
        fun _ h ↦ mem_singleton.mp (hC ▸ mem_parts h A)
      intro S hs hn hne
      by_contra h
      obtain ⟨u,hu⟩ := hn
      have hsub : comp u A ⊆ S :=
        comp_minimal hu fun v w kv he' ↦ Classical.byContradiction fun kn ↦
          h ⟨v,kv,w,(ed_mem.mp (ha he')).2.1,kn,he'⟩
      exact hne (Subset.antisymm hs fun v hv ↦ hsub
        (((eq v hv).trans (eq u (hs hu)).symm) ▸ comp_self v A))
    · intro hj
      exact card_eq_one.mpr ⟨W,eq_singleton_iff_unique_mem.mpr
        ⟨connected_reach ha hj hx ▸ mem_parts hx A,fun _ h ↦
          (mem_image.mp h).elim fun _ k ↦ k.2 ▸ connected_reach ha hj k.1⟩⟩

def remaining (A : Finset (Sym2 V)) (S : Finset V) :=
  A.filter (fun e ↦ ¬both S e)

omit [Fintype V] in
lemma edge_consumed {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) (he : s(u,v) ∈ A) :
    remaining A (insert v S) ⊂ remaining A S :=
  have sub : remaining A (insert v S) ⊆ remaining A S :=
    fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,
      fun k ↦ (mem_filter.mp h).2 (fun _ hw ↦ mem_insert_of_mem (k _ hw))⟩
  (ssubset_iff_of_subset sub).mpr ⟨s(u,v),
    mem_filter.mpr ⟨he,fun k ↦ hv (k _ (Sym2.mem_mk_right _ _))⟩,
    fun h ↦ (mem_filter.mp h).2 (fun _ hw ↦ (Sym2.mem_iff.mp hw).elim
      (fun e ↦ e.symm ▸ mem_insert_of_mem hu) fun e ↦ mem_insert.mpr (Or.inl e))⟩

def covers (W : Finset V) (A : Finset (Sym2 V)) (S : Finset V) : Prop :=
  ∀ v ∈ W, ∃ u ∈ S, comp u A = comp v A

lemma covers_size (ha : A ⊆ ed G W) (S : Finset V) (hs : S ⊆ W) (hc : covers W A S) :
    W.card ≤ S.card + (remaining A S).card :=
  Finset.strongDownwardInductionOn (n := W.card)
    (p := fun T ↦ T ⊆ W → covers W A T → W.card ≤ T.card + (remaining A T).card)
    S (fun T ih _ hsub hcov ↦ by
      by_cases hTW : T = W
      · subst T; exact Nat.le_add_right _ _
      have he : ∃ u ∈ T, ∃ v ∈ W, v ∉ T ∧ s(u,v) ∈ A := by
        by_contra hn
        apply hTW
        refine Subset.antisymm hsub fun v hv ↦ ?_
        obtain ⟨x,hx,hc'⟩ := hcov v hv
        have hkeep : comp x A ⊆ T :=
          comp_minimal hx fun a b h1 h2 ↦ Classical.byContradiction fun h3 ↦
            hn ⟨a,h1,b,(ed_mem.mp (ha h2)).2.1,h3,h2⟩
        exact hkeep (hc'.symm ▸ comp_self v A)
      obtain ⟨u,hu,v,hv,hn,he⟩ := he
      have hnext := insert_subset hv hsub
      have hcov' : covers W A (insert v T) :=
        fun a k ↦ (hcov a k).elim fun b h ↦ ⟨b,mem_insert_of_mem h.1,h.2⟩
      have k := ih (card_le_card hnext) (ssubset_insert hn) hnext hcov'
      have hd := card_lt_card (edge_consumed hu hn he)
      rw [card_insert_of_notMem hn] at k
      omega) (card_le_card hs) hs hc

theorem nullity_nonneg (ha : A ⊆ ed G W) : W.card ≤ A.card + (parts W A).card :=
  by
    let T := parts W A
    have hrep : ∀ C : ↥T, ∃ u ∈ W, comp u A = C.val :=
      fun C ↦ mem_image.mp C.property
    let f := fun C ↦ (hrep C).choose
    let S := T.attach.image f
    have hs : S ⊆ W := fun _ h ↦
      (mem_image.mp h).elim fun C k ↦ k.2 ▸ (hrep C).choose_spec.1
    have hc : covers W A S := fun v hv ↦
      let C : ↥T := ⟨comp v A,mem_parts hv A⟩
      ⟨f C,mem_image_of_mem f (mem_attach _ _),(hrep C).choose_spec.2⟩
    have hk : S.card ≤ (parts W A).card := card_image_le.trans card_attach.le
    have he : (remaining A S).card ≤ A.card := card_le_card (filter_subset _ _)
    have h := covers_size ha S hs hc
    omega

end P18
