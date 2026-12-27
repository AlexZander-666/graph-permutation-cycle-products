import P18.Tutte

/-! # Edge blocks are connected, contain whole cycles, and have the specified Tutte count -/

noncomputable section
open Equiv Equiv.Perm Finset Relation
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

abbrev Block (G : SimpleGraph V) := {B // B ∈ blocks G}

def graphB (B : Block G) : SimpleGraph V := SimpleGraph.fromEdgeSet (B.val : Set (Sym2 V))

lemma block_self {e : Sym2 V} (he : e ∈ edgesOf G) : e ∈ block G e :=
  (mem_block G).mpr ⟨he,EqvGen.refl e⟩

def toBlock {e : Sym2 V} (he : e ∈ edgesOf G) : Block G :=
  ⟨block G e,mem_image_of_mem (block G) he⟩

lemma block_edges (B : Block G) : B.val ⊆ edgesOf G :=
  (mem_image.mp B.property).elim fun _ h ↦ h.2 ▸ filter_subset _ _

lemma block_nonempty (B : Block G) : B.val.Nonempty :=
  (mem_image.mp B.property).elim fun e h ↦ ⟨e,h.2 ▸ block_self h.1⟩

lemma block_ident (B : Block G) {e : Sym2 V} (he : e ∈ B.val) : block G e = B.val :=
  (mem_image.mp B.property).elim fun f h ↦
    (block_eq G ((mem_block G).mp (h.2.symm ▸ he) : _ ∧ EqvGen _ f e).2).symm.trans h.2

lemma unique_block (A B : Block G) {e : Sym2 V} (ha : e ∈ A.val) (hb : e ∈ B.val) :
    A = B := Subtype.ext ((block_ident A ha).symm.trans (block_ident B hb))

lemma block_adj (B : Block G) {u v : V} : (graphB B).Adj u v ↔ s(u,v) ∈ B.val :=
  (SimpleGraph.fromEdgeSet_adj _).trans <|
    and_iff_left_of_imp fun h ↦ ((edge_mem G).mp (block_edges B h)).ne

lemma block_le (B : Block G) : graphB B ≤ G :=
  fun _ _ h ↦ (edge_mem G).mp (block_edges B ((block_adj B).mp h))

lemma edges_graphB (B : Block G) : edgesOf (graphB B) = B.val :=
  Finset.ext fun e ↦ Sym2.inductionOn e fun _ _ ↦ (edge_mem _).trans (block_adj B)

omit [Fintype V] in
lemma vertex_iff {A : Finset (Sym2 V)} {u : V} :
    u ∈ vertices A ↔ ∃ v, s(u,v) ∈ A :=
  mem_biUnion.trans <|
    ⟨fun h ↦ h.elim fun _ k ↦ (Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp k.2)).elim
        fun v he ↦ ⟨v,he ▸ k.1⟩,
     fun h ↦ h.elim fun _ hv ↦ ⟨_,hv,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩⟩

lemma vertices_nonempty (B : Block G) : (vertices B.val).Nonempty :=
  (block_nonempty B).elim fun e ↦ Sym2.inductionOn e fun u v h ↦
    ⟨u,vertex_iff.mpr ⟨v,h⟩⟩

lemma block_inside (B : Block G) : inside (graphB B) (vertices B.val) :=
  fun u v h ↦ ⟨vertex_iff.mpr ⟨v,(block_adj B).mp h⟩,vertex_iff.mpr ⟨u,(block_adj B).mp h.symm⟩⟩

lemma edge_used {c : Perm V} {v : V} (h : v ∈ c.support) : s(v,c v) ∈ used c :=
  mem_image_of_mem (fun u ↦ s(u,c u)) h

lemma in_one_block (B : Block G) {c : Perm V} (hc : c.IsCycle) (ha : allowed G c)
    {e : Sym2 V} (he : e ∈ used c) (hb : e ∈ B.val) :
    used c ⊆ B.val :=
  fun f hf ↦
    have h : block G f = B.val := (used_same_block G hc ha hf he).trans (block_ident B hb)
    h ▸ block_self (used_subset G ha hf)

lemma in_block_allowed (B : Block G) {c : Perm V} (h : used c ⊆ B.val) :
    allowed (graphB B) c :=
  (allowed_iff _ _).mpr fun _ k ↦ (block_adj B).mpr (h (edge_used k))

lemma whole_cycle {c : Perm V} (hc : c.IsCycle) (ha : allowed G c) :
    ∃ B : Block G, allowed (graphB B) c :=
  hc.nonempty_support.elim fun _ hv ↦
    have he := used_subset G ha (edge_used hv)
    let B := toBlock he
    ⟨B, in_block_allowed B (in_one_block B hc ha (edge_used hv) (block_self he))⟩

def both (S : Finset V) (e : Sym2 V) : Prop := ∀ u ∈ e, u ∈ S

lemma spread_cycle (B : Block G) {S : Finset V}
    (hs : ∀ ⦃u v⦄, u ∈ S → (graphB B).Adj u v → v ∈ S)
    {c : Perm V} (hc : c.IsCycle) (ha : allowed G c) {e f : Sym2 V}
    (he : e ∈ used c) (hf : f ∈ used c) (hb : e ∈ B.val) (h : both S e) : both S f :=
  by
    have hca := in_block_allowed B (in_one_block B hc ha he hb)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    have k : ∀ w ∈ c.support, w ∈ S → c w ∈ S :=
      fun _ hw hw' ↦ hs hw' ((allowed_iff _ c).mp hca _ hw)
    have hm := closed_cycle hc (· ∈ S) k hu hv (h _ (Sym2.mem_mk_left _ _))
    exact fun w hw ↦ (Sym2.mem_iff.mp hw).elim (fun i ↦ i.symm ▸ hm)
      fun i ↦ i.symm ▸ k _ hv hm

lemma spread_block (B : Block G) {S : Finset V}
    (hs : ∀ ⦃u v⦄, u ∈ S → (graphB B).Adj u v → v ∈ S)
    {e f : Sym2 V} (h : EqvGen (coCycle G) e f) (hb : block G e = B.val) :
    both S e ↔ both S f :=
  by
    induction h with
    | rel e f h =>
      obtain ⟨c,hc,ha,he,hf⟩ := h
      have hm : e ∈ B.val := hb ▸ block_self (used_subset G ha he)
      exact ⟨spread_cycle B hs hc ha he hf hm,
        spread_cycle B hs hc ha hf he (in_one_block B hc ha he hm hf)⟩
    | refl => exact Iff.rfl
    | symm _ _ h ih => exact (ih ((block_eq G h).trans hb)).symm
    | trans _ _ _ h _ ih ik => exact (ih hb).trans (ik ((block_eq G h).symm.trans hb))

lemma block_connected (B : Block G) : connectedOn (graphB B) (vertices B.val) :=
  fun S hsub hn hne ↦ by
    by_contra h
    have hs : ∀ ⦃u v⦄, u ∈ S → (graphB B).Adj u v → v ∈ S :=
      fun u v hu k ↦ Classical.byContradiction fun hv ↦
        h ⟨u,hu,v,(block_inside B k).2,hv,k⟩
    obtain ⟨u,hu⟩ := hn
    obtain ⟨v,hv⟩ := vertex_iff.mp (hsub hu)
    have hm : both S s(u,v) := fun _ hk ↦
      (Sym2.mem_iff.mp hk).elim (fun i ↦ i.symm ▸ hu)
        fun i ↦ i.symm ▸ hs hu ((block_adj B).mpr hv)
    have he := block_ident B hv
    apply hne
    refine Subset.antisymm hsub fun w hw ↦ ?_
    obtain ⟨z,hz⟩ := vertex_iff.mp hw
    have eq : s(w,z) ∈ block G s(u,v) := he.symm ▸ hz
    exact ((spread_block B hs ((mem_block G).mp eq).2 he).mp hm) w (Sym2.mem_mk_left _ _)

lemma connected_block_sum (B : Block G) {x : V} (hx : x ∈ vertices B.val) :
    (connectedSum (graphB B) x (vertices B.val)).toNat = tutte10 B.val :=
  by
    have h : ed (graphB B) (vertices B.val) = B.val :=
      by rw [ed,on_full (block_inside B),edges_graphB]
    unfold connectedSum connectedChoices tutte10
    rw [h,Finset.sum_filter]
    simp only [hx,true_and]
    rfl

theorem block_profile_count (B : Block G) :
    (Set.range (profile (G := graphB B))).ncard = tutte10 B.val :=
  (vertices_nonempty B).elim fun _ hx ↦
    (profile_count _ (block_inside B) (block_connected B) hx).trans (connected_block_sum B hx)

end P18
