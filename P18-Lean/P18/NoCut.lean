import P18.BlockGraph

/-! # Deleting any one vertex of an edge block leaves no disconnected cut -/

noncomputable section
open Equiv Equiv.Perm Finset Relation
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S : Finset V} {w : V}

def sameSide (B : Block G) (w : V) (S : Finset V) : Prop :=
  ∀ ⦃u v⦄, (graphB B).Adj u v → u ≠ w → v ≠ w → (u ∈ S ↔ v ∈ S)

def touches (S : Finset V) (e : Sym2 V) : Prop := ∃ u ∈ e, u ∈ S

/-- The color at the removed vertex may be chosen to be the color of its successor.
Along the resulting path all remaining vertices have a single color. -/
lemma constant_after_delete (B : Block G) (hs : sameSide B w S) {c : Perm V}
    (hc : c.IsCycle) (ha : allowed (graphB B) c) {u v : V}
    (hu : u ∈ c.support) (hv : v ∈ c.support) (hu' : u ≠ w) (hv' : v ≠ w) :
    u ∈ S ↔ v ∈ S :=
  by
    by_cases hw : w ∈ c.support
    · let p := fun a ↦ a = w ∨ (a ∈ S ↔ c w ∈ S)
      have h : ∀ a ∈ c.support, p a → p (c a) :=
        fun a k j ↦ by
          by_cases h1 : a = w
          · subst a; exact Or.inr Iff.rfl
          by_cases h2 : c a = w
          · exact Or.inl h2
          exact Or.inr (((hs ((allowed_iff _ _).mp ha a k) h1 h2).symm).trans (j.resolve_left h1))
      exact ((closed_cycle hc p h hw hu (Or.inl rfl)).resolve_left hu').trans
        ((closed_cycle hc p h hw hv (Or.inl rfl)).resolve_left hv').symm
    · have h : ∀ a ∈ c.support, (u ∈ S ↔ a ∈ S) → (u ∈ S ↔ c a ∈ S) :=
        fun a k j ↦ j.trans (hs ((allowed_iff _ _).mp ha a k)
          (fun e ↦ hw (e ▸ k)) (fun e ↦ hw (e ▸ apply_mem_support.mpr k)))
      exact closed_cycle hc (fun a ↦ u ∈ S ↔ a ∈ S) h hu hv Iff.rfl

lemma spread_after_delete (B : Block G) (hw : w ∉ S) (hs : sameSide B w S)
    {c : Perm V} (hc : c.IsCycle) (ha : allowed G c) {e f : Sym2 V}
    (he : e ∈ used c) (hf : f ∈ used c) (hb : e ∈ B.val) (h : touches S e) :
    touches S f :=
  by
    have hca := in_block_allowed B (in_one_block B hc ha he hb)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    obtain ⟨z,hz,hS⟩ := h
    have hm : z ∈ c.support := (Sym2.mem_iff.mp hz).elim (fun e ↦ e.symm ▸ hu)
      fun e ↦ e.symm ▸ apply_mem_support.mpr hu
    have h1 : z ≠ w := fun e ↦ hw (e ▸ hS)
    by_cases h2 : v = w
    · have h3 : c v ≠ w := fun e ↦ mem_support.mp hv (e.trans h2.symm)
      exact ⟨c v,Sym2.mem_mk_right _ _,(constant_after_delete B hs hc hca hm
        (apply_mem_support.mpr hv) h1 h3).mp hS⟩
    · exact ⟨v,Sym2.mem_mk_left _ _,(constant_after_delete B hs hc hca hm hv h1 h2).mp hS⟩

lemma touch_connected (B : Block G) (hw : w ∉ S) (hs : sameSide B w S)
    {e f : Sym2 V} (h : EqvGen (coCycle G) e f) (hb : block G e = B.val) :
    touches S e ↔ touches S f :=
  by
    induction h with
    | rel e f h =>
      obtain ⟨c,hc,ha,he,hf⟩ := h
      have hm : e ∈ B.val := hb ▸ block_self (used_subset G ha he)
      exact ⟨spread_after_delete B hw hs hc ha he hf hm,
        spread_after_delete B hw hs hc ha hf he (in_one_block B hc ha he hm hf)⟩
    | refl => exact Iff.rfl
    | symm _ _ h ih => exact (ih ((block_eq G h).trans hb)).symm
    | trans _ _ _ h _ ih ik => exact (ih hb).trans (ik ((block_eq G h).symm.trans hb))

theorem block_no_cut (B : Block G) (w : V) :
    joins ((vertices B.val).erase w) B.val :=
  fun S hS hn hne ↦ by
    by_contra h
    have hw : w ∉ S := fun k ↦ notMem_erase w _ (hS k)
    have keep : ∀ ⦃u v⦄, (graphB B).Adj u v → v ≠ w → u ∈ S → v ∈ S :=
      fun u v hu hv i ↦ Classical.byContradiction fun k ↦ h
        ⟨u,i,v,mem_erase.mpr ⟨hv,(block_inside B hu).2⟩,k,(block_adj B).mp hu⟩
    have hs : sameSide B w S :=
      fun _ _ a u v ↦ ⟨keep a v,keep a.symm u⟩
    obtain ⟨u,hu⟩ := hn
    obtain ⟨v,he⟩ := vertex_iff.mp (mem_erase.mp (hS hu)).2
    have ht : touches S s(u,v) := ⟨u,Sym2.mem_mk_left _ _,hu⟩
    have hb := block_ident B he
    refine hne (Subset.antisymm hS fun z hz ↦ ?_)
    obtain ⟨a,ha⟩ := vertex_iff.mp (mem_erase.mp hz).2
    have k : s(z,a) ∈ block G s(u,v) := hb.symm ▸ ha
    obtain ⟨y,hy,kS⟩ := (touch_connected B hw hs ((mem_block G).mp k).2 hb).mp ht
    exact (Sym2.mem_iff.mp hy).elim (fun e ↦ e ▸ kS) fun e ↦
      keep ((block_adj B).mpr ha).symm (mem_erase.mp hz).1 (e ▸ kS)

end P18
