import P18.NoCut

/-! # The edge classes coincide with maximal connected subgraphs without a cut vertex -/

noncomputable section
open Equiv Equiv.Perm Finset Relation
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W : Finset V} {A : Finset (Sym2 V)}

def inseparable (G : SimpleGraph V) (W : Finset V) (A : Finset (Sym2 V)) : Prop :=
  W.Nonempty ∧ A ⊆ ed G W ∧ joins W A ∧ ∀ w ∈ W, joins (W.erase w) A

def maximalBlock (G : SimpleGraph V) (W : Finset V) (A : Finset (Sym2 V)) : Prop :=
  inseparable G W A ∧ ∀ W' A', inseparable G W' A' → W ⊆ W' → A ⊆ A' → W' = W ∧ A' = A

omit [Fintype V] [DecidableEq V] in
lemma path_in_set (hj : joins W A) {u v : V} (hu : u ∈ W) (hv : v ∈ W) :
    ReflTransGen (fun a b ↦ a ∈ W ∧ b ∈ W ∧ s(a,b) ∈ A) u v :=
  by
    let R := fun a b ↦ a ∈ W ∧ b ∈ W ∧ s(a,b) ∈ A
    let S := W.filter (ReflTransGen R u)
    have e : S = W := joins_closed hj (filter_subset _ _) ⟨u,mem_filter.mpr ⟨hu,.refl⟩⟩
      fun _ _ hm k h ↦ mem_filter.mpr ⟨k,(mem_filter.mp hm).2.tail ⟨(mem_filter.mp hm).1,k,h⟩⟩
    exact (mem_filter.mp (show v ∈ S from e.symm ▸ hv)).2

lemma incident_block (h : inseparable G W A) {w u v : V}
    (hu : s(w,u) ∈ A) (hv : s(w,v) ∈ A) : block G s(w,u) = block G s(w,v) :=
  by
    have a := ed_mem.mp (h.2.1 hu)
    have b := ed_mem.mp (h.2.1 hv)
    have p := path_in_set (h.2.2.2 w a.1)
      (mem_erase.mpr ⟨a.2.2.ne.symm,a.2.1⟩) (mem_erase.mpr ⟨b.2.2.ne.symm,b.2.1⟩)
    let R := fun x y ↦ (x = w ∧ y = u) ∨ (x = v ∧ y = w) ∨
      (x ∈ W.erase w ∧ y ∈ W.erase w ∧ s(x,y) ∈ A)
    have pr : ReflTransGen R u v := ReflTransGen.mono
      (r := fun x y ↦ x ∈ W.erase w ∧ y ∈ W.erase w ∧ s(x,y) ∈ A)
      (fun _ _ e ↦ Or.inr (Or.inr e)) _ _ p
    have hadj : ∀ ⦃x y⦄, R x y → G.Adj x y := fun _ _ e ↦
      e.elim (fun i ↦ i.1.symm ▸ i.2.symm ▸ a.2.2)
        fun k ↦ k.elim (fun i ↦ i.1.symm ▸ i.2.symm ▸ b.2.2.symm)
          fun i ↦ (ed_mem.mp (h.2.1 i.2.2)).2.2
    obtain ⟨c,hc,e,ar⟩ := cycle_through a.2.2.ne (show R w u from Or.inl ⟨rfl,rfl⟩)
      (pr.tail (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have ha : allowed G c := (allowed_iff _ _).mpr fun _ i ↦ hadj (ar _ i)
    have hw : w ∈ c.support := mem_support.mpr (e ▸ a.2.2.ne.symm)
    have hi : c⁻¹ w ∈ c.support := apply_mem_support.mp (by simpa using hw)
    have rt : R (c⁻¹ w) w := by simpa using ar _ hi
    have hi' : c⁻¹ w = v := rt.elim (fun k ↦ (a.2.2.ne k.2).elim)
      fun k ↦ k.elim And.left fun j ↦ (notMem_erase w _ j.2.1).elim
    have cv : c v = w := by rw [← hi']; simp
    exact used_same_block G hc ha (e ▸ edge_used hw)
      (show s(w,v) ∈ used c from by rw [Sym2.eq_swap,← cv]; exact edge_used (hi' ▸ hi))

lemma ed_endpoints {x : V} (h : A ⊆ ed G W) (hx : x ∈ vertices A) : x ∈ W :=
  (vertex_iff.mp hx).elim fun _ k ↦ (ed_mem.mp (h k)).1

lemma inc_sub (h : inseparable G W A) (B : Block G) (hn : (A ∩ B.val).Nonempty) :
    W ⊆ vertices B.val ∧ A ⊆ B.val :=
  by
    have hn' : (vertices (A ∩ B.val)).Nonempty :=
      hn.elim fun e ↦ Sym2.inductionOn e fun x y k ↦ ⟨x,vertex_iff.mpr ⟨y,k⟩⟩
    have step : ∀ ⦃u v⦄, u ∈ vertices (A ∩ B.val) → s(u,v) ∈ A → s(u,v) ∈ B.val :=
      fun u v hu hv ↦ (vertex_iff.mp hu).elim fun a ha ↦
        have k := mem_inter.mp ha
        have e : block G s(u,v) = B.val := (incident_block h hv k.1).trans (block_ident B k.2)
        e ▸ block_self ((edge_mem _).mpr (ed_mem.mp (h.2.1 hv)).2.2)
    have he : vertices (A ∩ B.val) = W :=
      joins_closed h.2.2.1 (fun _ hx ↦ ed_endpoints
        (inter_subset_left.trans h.2.1) hx) hn' fun u v hu _ hv ↦
          vertex_iff.mpr ⟨u,Sym2.eq_swap ▸ mem_inter.mpr ⟨hv,step hu hv⟩⟩
    refine ⟨fun u hu ↦ ?_,fun e ↦ Sym2.inductionOn e fun _ _ k ↦
      step (he.symm ▸ (ed_mem.mp (h.2.1 k)).1) k⟩
    exact (vertex_iff.mp (show u ∈ vertices (A ∩ B.val) from he.symm ▸ hu)).elim
      fun v k ↦ vertex_iff.mpr ⟨v,(mem_inter.mp k).2⟩

lemma block_insep (B : Block G) : inseparable G (vertices B.val) B.val :=
  ⟨vertices_nonempty B,
    (fun e ↦ Sym2.inductionOn e fun _ _ he ↦
      have h := (block_adj B).mpr he
      ed_mem.mpr ⟨(block_inside B h).1,(block_inside B h).2,block_le B h⟩),
    (fun S hs hn he ↦ (block_connected B S hs hn he).elim fun u h ↦
      h.2.elim fun v k ↦ ⟨u,h.1,v,k.1,k.2.1,(block_adj B).mp k.2.2⟩),
    fun w _ ↦ block_no_cut B w⟩

theorem block_maximal (B : Block G) : maximalBlock G (vertices B.val) B.val :=
  ⟨block_insep B, fun _ _ h hw ha ↦
    have hn := (block_nonempty B).elim fun e he ↦
      (show ∃ f, f ∈ _ ∩ B.val from ⟨e,mem_inter.mpr ⟨ha he,he⟩⟩)
    have hc := inc_sub h B hn
    ⟨Subset.antisymm hc.1 hw,Subset.antisymm hc.2 ha⟩⟩

theorem maximal_block (h : maximalBlock G W A) (hn : A.Nonempty) :
    ∃ B : Block G, W = vertices B.val ∧ A = B.val :=
  hn.elim fun e he ↦
    have hed : e ∈ edgesOf G := Sym2.inductionOn e (fun _ _ k ↦
      (edge_mem G).mpr (ed_mem.mp (h.1.2.1 k)).2.2) he
    let B := toBlock hed
    have hk := inc_sub h.1 B ⟨e,mem_inter.mpr ⟨he,block_self hed⟩⟩
    have hp := h.2 _ _ (block_insep B) hk.1 hk.2
    ⟨B,hp.1.symm,hp.2.symm⟩

end P18
