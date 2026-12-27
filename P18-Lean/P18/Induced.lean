import P18.Convolution

/-! # Spanning subgraphs and orientations with a prescribed subset of sources -/

noncomputable section
open Finset Equiv Relation
open scoped Classical

namespace P18
variable {V : Type*} {G H : SimpleGraph V} {W S : Finset V}

/-- Retain the original vertex type. Vertices outside W are isolated. -/
def onVerts (G : SimpleGraph V) (W : Finset V) : SimpleGraph V :=
  ⟨fun u v ↦ u ∈ W ∧ v ∈ W ∧ G.Adj u v,
    ⟨fun _ _ h ↦ ⟨h.2.1,h.1,h.2.2.symm⟩⟩, ⟨fun _ h ↦ h.2.2.ne rfl⟩⟩

lemma on_inside (G : SimpleGraph V) (W : Finset V) : inside (onVerts G W) W :=
  fun _ _ h ↦ ⟨h.1,h.2.1⟩

lemma on_full (h : inside G W) : onVerts G W = G :=
  SimpleGraph.ext <| funext fun _ ↦ funext fun _ ↦ propext <|
    ⟨fun k ↦ k.2.2, fun k ↦ ⟨(h k).1,(h k).2,k⟩⟩

lemma on_mono (G : SimpleGraph V) (h : S ⊆ W) : onVerts G S ≤ onVerts G W :=
  fun _ _ k ↦ ⟨h k.1,h k.2.1,k.2.2⟩

def restrictD (h : H ≤ G) (D : Orient G) : Orient H :=
  ⟨fun u v ↦ H.Adj u v ∧ D.val u v, D.property.1.mono fun _ _ k ↦ k.2,
    fun u v ↦ ⟨fun k ↦ ((D.property.2 u v).mp (h k)).imp (And.intro k) (And.intro k.symm),
      fun k ↦ k.elim And.left fun m ↦ m.1.symm⟩⟩

lemma orient_ext (D E : Orient G) (h : ∀ ⦃u v⦄, D.val u v → E.val u v) : D = E :=
  Subtype.ext <| funext fun u ↦ funext fun v ↦ propext <|
    ⟨fun k ↦ h k, fun k ↦ ((D.property.2 u v).mp (edge_of_orient E k)).resolve_right
      (fun l ↦ reverse_absent E k (h l))⟩

def sources (W : Finset V) (D : Orient G) : Finset V :=
  W.filter fun v ↦ ∀ u, ¬D.val u v

lemma src_iff (D : Orient G) {v : V} :
    v ∈ sources W D ↔ v ∈ W ∧ ∀ u, ¬D.val u v := mem_filter

lemma src_subset (W : Finset V) (D : Orient G) : sources W D ⊆ W :=
  filter_subset _ _

lemma src_nonempty (hi : inside G W) (D : Orient G) (hw : W.Nonempty) :
    (sources W D).Nonempty :=
  (D.property.1.has_min (W : Set V) hw).elim fun x hx ↦
    ⟨x,src_iff D |>.mpr ⟨hx.1, fun u hu ↦ hx.2 u (hi (edge_of_orient D hu)).1 hu⟩⟩

variable [DecidableEq V] [Fintype V]

omit [Fintype V] [DecidableEq V] in
lemma singleton_src (hi : inside G W) (hx : x ∈ W) (D : Orient G) :
    sources W D = {x} ↔ rooted W x D :=
  by
    constructor
    · intro he v hv
      induction v using D.property.1.induction with
      | h v ih =>
        by_cases hu : ∃ u, D.val u v
        · obtain ⟨u,hu⟩ := hu
          exact (ih u hu (hi (edge_of_orient D hu)).1).tail hu
        · have hv' : v ∈ sources W D := (src_iff D).mpr ⟨hv,not_exists.mp hu⟩
          exact (mem_singleton.mp (he ▸ hv')).symm ▸ ReflTransGen.refl
    · intro h
      have hs : ∀ v ∈ sources W D, v = x := fun v hv ↦ by
        have k := (src_iff D).mp hv
        cases h v k.1 with
        | refl => rfl
        | tail _ e => exact (k.2 _ e).elim
      obtain ⟨v,hv⟩ := src_nonempty hi D ⟨x,hx⟩
      exact Finset.ext fun z ↦ ⟨fun hz ↦ mem_singleton.mpr (hs z hz), fun hz ↦
          ((mem_singleton.mp hz).trans (hs v hv).symm).symm ▸ hv⟩

def ed (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := edgesOf (onVerts G S)

omit [DecidableEq V] in
lemma ed_mem {u v : V} :
    s(u,v) ∈ ed G S ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := edge_mem (onVerts G S)

omit [DecidableEq V] in
lemma ed_mono (G : SimpleGraph V) (h : S ⊆ W) : ed G S ⊆ ed G W :=
  fun e ↦ Sym2.inductionOn e (fun _ _ k ↦ (edge_mem _).mpr (on_mono G h ((edge_mem _).mp k)))

omit [DecidableEq V] in
lemma src_indep (D : Orient (onVerts G W)) (h : S ⊆ sources W D) : ed G S = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun e ↦ Sym2.inductionOn e fun u v he ↦
    have k := ed_mem.mp he
    have a := (src_iff _).mp (h k.1)
    have b := (src_iff _).mp (h k.2.1)
    ((D.property.2 u v).mp ⟨a.1,b.1,k.2.2⟩).elim (b.2 u) (a.2 v)

def putRel (G : SimpleGraph V) (W S : Finset V)
    (D : Orient (onVerts G (W \ S))) (u v : V) : Prop :=
  D.val u v ∨ u ∈ S ∧ (onVerts G W).Adj u v

lemma put_avoids (h0 : ed G S = ∅) (D : Orient (onVerts G (W \ S))) {u v : V}
    (hv : v ∈ S) : ¬putRel G W S D u v :=
  fun k ↦ k.elim
    (fun d ↦ (mem_sdiff.mp (edge_of_orient D d).2.1).2 hv)
    fun a ↦ notMem_empty s(u,v) (h0 ▸ ed_mem.mpr ⟨a.1,hv,a.2.2.2⟩)

lemma put_wf (h0 : ed G S = ∅) (D : Orient (onVerts G (W \ S))) :
    WellFounded (putRel G W S D) :=
  wf_of_no_cycle
    (fun u d ↦ d.elim (fun k ↦ (edge_of_orient D k).ne rfl) fun k ↦ k.2.ne rfl)
    fun c hc h ↦ no_cycle_of_wf D.property.1 hc fun u hu ↦
      have hmem : c⁻¹ u ∈ c.support := Equiv.Perm.apply_mem_support.mp (by simpa using hu)
      have hn : u ∉ S := fun k ↦ put_avoids h0 D k (u := c⁻¹ u) (by simpa using h _ hmem)
      (h u hu).resolve_right fun k ↦ hn k.1

omit [Fintype V] in
lemma put_direction (G : SimpleGraph V) (W S : Finset V)
    (D : Orient (onVerts G (W \ S))) (u v : V) :
    (onVerts G W).Adj u v ↔ putRel G W S D u v ∨ putRel G W S D v u :=
  have liftD : ∀ ⦃a b⦄, putRel G W S D a b → (onVerts G W).Adj a b :=
    fun _ _ h ↦ h.elim (fun k ↦ on_mono G sdiff_subset (edge_of_orient D k)) And.right
  ⟨fun k ↦
     if hu : u ∈ S then Or.inl (Or.inr ⟨hu,k⟩)
     else if hv : v ∈ S then Or.inr (Or.inr ⟨hv,k.symm⟩)
     else ((D.property.2 u v).mp
       ⟨mem_sdiff.mpr ⟨k.1,hu⟩,mem_sdiff.mpr ⟨k.2.1,hv⟩,k.2.2⟩).imp Or.inl Or.inl,
   fun h ↦ h.elim (fun k ↦ liftD k) fun k ↦ (liftD k).symm⟩

def putSources (h0 : ed G S = ∅) (D : Orient (onVerts G (W \ S))) :
    Orient (onVerts G W) :=
  ⟨putRel G W S D,put_wf h0 D,put_direction G W S D⟩

abbrev WithSources (G : SimpleGraph V) (W S : Finset V) :=
  {E : Orient (onVerts G W) // S ⊆ sources W E}

/-- Orient every edge at S outward. The remaining orientation is unrestricted. -/
def sourceEquiv (hs : S ⊆ W) (h0 : ed G S = ∅) :
    Orient (onVerts G (W \ S)) ≃ WithSources G W S where
  toFun D := ⟨putSources h0 D, fun _ hv ↦ (src_iff _).mpr
    ⟨hs hv, fun _ ↦ put_avoids h0 D hv⟩⟩
  invFun E := restrictD (on_mono G sdiff_subset) E.val
  left_inv D := (orient_ext D (restrictD (on_mono G sdiff_subset) (putSources h0 D)) fun _ _ k ↦ ⟨edge_of_orient D k, Or.inl k⟩).symm
  right_inv E := Subtype.ext (orient_ext (putSources h0 (restrictD (on_mono G sdiff_subset) E.val)) E.val fun u v h ↦ h.elim And.right
    fun k ↦ ((E.val.property.2 u v).mp k.2).resolve_right
      (((src_iff _).mp (E.property k.1)).2 v))

def acCount (G : SimpleGraph V) (W : Finset V) : ℤ :=
  Nat.card (Orient (onVerts G W))

def indSign (G : SimpleGraph V) (W : Finset V) : ℤ :=
  if ed G W = ∅ then (-1 : ℤ)^W.card else 0

lemma withSources_count (G : SimpleGraph V) (hs : S ⊆ W) :
    (Nat.card (WithSources G W S) : ℤ) =
      if ed G S = ∅ then acCount G (W \ S) else 0 :=
  by
    by_cases h0 : ed G S = ∅
    · rw [if_pos h0,acCount,Nat.card_congr (sourceEquiv hs h0)]
    · have : IsEmpty (WithSources G W S) := ⟨fun E ↦ h0 (src_indep E.val E.property)⟩
      simp [h0]

omit [DecidableEq V] [Fintype V] in
lemma acCount_empty (G : SimpleGraph V) : acCount G ∅ = 1 :=
  by
    have hn : Nonempty (Orient (onVerts G ∅)) :=
      ⟨⟨fun _ _ ↦ False, ⟨fun a ↦ Acc.intro a fun _ h ↦ h.elim⟩,
          fun _ _ ↦ ⟨fun h ↦ (notMem_empty _ h.1).elim,fun h ↦ (h.elim id id).elim⟩⟩⟩
    have hu : Subsingleton (Orient (onVerts G ∅)) :=
      ⟨fun D E ↦ orient_ext D E fun _ _ k ↦ (notMem_empty _ (edge_of_orient D k).1).elim⟩
    unfold acCount
    exact_mod_cast (Nat.card_unique (α := Orient (onVerts G ∅)))

end P18
