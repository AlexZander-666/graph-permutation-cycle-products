import P18.Reversal
import P18.Polynomial

/-! # The independent product of block orbits is exactly the set of similarity classes -/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

abbrev Family (G : SimpleGraph V) := (B : Block G) → Orient (graphB B)

def patch (F : Family G) (u v : V) : Prop := ∃ B : Block G, (F B).val u v

lemma patch_edge (F : Family G) {u v : V} (h : patch F u v) : G.Adj u v :=
  h.elim fun B k ↦ block_le B (edge_of_orient (F B) k)

lemma patch_at (F : Family G) (B : Block G) {u v : V} (ha : (graphB B).Adj u v)
    (h : patch F u v) : (F B).val u v :=
  h.elim fun A k ↦
    have he := unique_block A B ((block_adj A).mp (edge_of_orient (F A) k)) ((block_adj B).mp ha)
    he ▸ k

lemma patch_wf (F : Family G) : WellFounded (patch F) :=
  wf_of_no_cycle (fun _ h ↦ (patch_edge F h).ne rfl) fun c hc h ↦
    have hca : allowed G c := (allowed_iff _ _).mpr fun v hv ↦ patch_edge F (h v hv)
    (whole_cycle hc hca).elim fun B hb ↦
      no_cycle_of_wf (F B).property.1 hc fun v hv ↦
        patch_at F B ((allowed_iff _ _).mp hb v hv) (h v hv)

lemma patch_direction (F : Family G) (u v : V) :
    G.Adj u v ↔ patch F u v ∨ patch F v u :=
  ⟨fun ha ↦
    have he := (edge_mem G).mpr ha
    let B := toBlock he
    have hb := (block_adj B).mpr (block_self he)
    ((F B).property.2 u v).mp hb |>.imp (fun k ↦ ⟨B,k⟩) (fun k ↦ ⟨B,k⟩),
   fun h ↦ h.elim (patch_edge F) fun k ↦ (patch_edge F k).symm⟩

def patched (F : Family G) : Orient G := ⟨patch F,patch_wf F,patch_direction F⟩

def restriction (D : Orient G) (B : Block G) := restrictD (block_le B) D

lemma patch_restrict (F : Family G) (B : Block G) : restriction (patched F) B = F B :=
  orient_ext _ _ fun _ _ h ↦ patch_at F B h.1 h.2

lemma restrict_rises (D : Orient G) (B : Block G) {c : Perm V} (h : allowed (graphB B) c) :
    rises (restriction D B).val c = rises D.val c :=
  sum_congr rfl fun v hv ↦
    ite_congr (propext (and_iff_right ((allowed_iff _ _).mp h v hv))) (fun _ ↦ rfl) (fun _ ↦ rfl)

lemma restrict_profile (D : Orient G) (B : Block G) {c : Perm V}
    (hc : c.IsCycle) (ha : allowed (graphB B) c) :
    profile (restriction D B) c = circulation D.val c :=
  by simp only [profile, if_pos (And.intro hc ha), circulation, restrict_rises D B ha]

/-- A class has one orbit of the full signed vector per edge block. -/
abbrev Classes (G : SimpleGraph V) :=
  (B : Block G) → Set.range (orbit (G := graphB B))

def signature (D : Orient G) : Classes G := fun B ↦
  ⟨orbit (restriction D B),restriction D B,rfl⟩

def similar (D E : Orient G) : Prop :=
  ∀ B : Block G, profile (restriction D B) = profile (restriction E B) ∨
    profile (restriction D B) = -profile (restriction E B)

lemma signature_iff (D E : Orient G) : signature D = signature E ↔ similar D E :=
  ⟨fun h B ↦ (orbit_eq _ _).mp (congrArg Subtype.val (congrFun h B)),
   fun h ↦ funext fun B ↦ Subtype.ext ((orbit_eq _ _).mpr (h B))⟩

theorem signature_onto (G : SimpleGraph V) : Function.Surjective (signature (G := G)) :=
  fun a ↦
    let F : Family G := fun B ↦ (a B).property.choose
    ⟨patched F, funext fun B ↦ Subtype.ext <|
      (congrArg orbit (patch_restrict F B)).trans (a B).property.choose_spec⟩

lemma abs_of_similar (D E : Orient G) (h : similar D E) : sameAbs D E :=
  fun c hc ha ↦ (whole_cycle hc ha).elim fun B hb ↦
    (h B).elim
      (fun hp ↦ Or.inl <| (restrict_profile D B hc hb).symm.trans <|
        (congrFun hp c).trans (restrict_profile E B hc hb))
      (fun hp ↦ Or.inr <| (restrict_profile D B hc hb).symm.trans <|
        (congrFun hp c).trans (congrArg Neg.neg (restrict_profile E B hc hb)))

theorem similar_table (D E : Orient G) (h : similar D E) :
    packTable G D = packTable G E :=
  table_of_abs D E (abs_of_similar D E h)

theorem similar_eulerian (G : SimpleGraph V) (o p : LinearOrder V)
    (h : similar (induce G o) (induce G p)) : eulerian G o = eulerian G p :=
  readCoeffs_injective <| (eulerian_coeff G o).trans <| (table_eq G o).trans <|
    (similar_table _ _ h).trans <| (table_eq G p).symm.trans (eulerian_coeff G p).symm

theorem classes_card (G : SimpleGraph V) : Nat.card (Classes G) = bound G :=
  Nat.card_pi.trans <|
    (prod_congr rfl (g := fun B : Block G ↦ (tutte10 B.val + 1) / 2)
      fun B _ ↦ (Nat.card_coe_set_eq _).trans (block_orbit_count B)).trans <|
      prod_coe_sort (blocks G) (fun A ↦ (tutte10 A + 1) / 2)

theorem order_signature_onto (G : SimpleGraph V) :
    Function.Surjective (signature ∘ induce G) :=
  (signature_onto G).comp (induce_surjective G)

theorem similarity_count (G : SimpleGraph V) :
    (Set.range (signature ∘ induce G)).ncard = bound G :=
  by rw [(order_signature_onto G).range_eq,Set.ncard_univ,classes_card]

end P18
