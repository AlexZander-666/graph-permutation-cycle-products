import P18.Signs
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.List.Chain

/-! # Directed reachability, cyclic permutation witnesses and well-foundedness -/

noncomputable section
open Equiv Equiv.Perm Finset Relation
open scoped Classical

namespace P18

variable {V : Type*} {R : V → V → Prop} {x y : V}

lemma suffix_witness {L : List V} (hd : L.Nodup) (hc : L.IsChain R)
    (hn : L ≠ []) (he : L.getLast hn = y) (hx : x ∈ L) :
    ∃ l, (x :: l).Nodup ∧ (x :: l).IsChain R ∧ (x :: l).getLast (by simp) = y :=
  by
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
    exact ⟨b, (List.suffix_append a _).nodup hd, hc.suffix (List.suffix_append a _),
      (List.getLast_append_of_ne_nil hn (List.cons_ne_nil x b)).symm.trans he⟩

lemma simple_path (h : ReflTransGen R x y) :
    ∃ l, (x :: l).Nodup ∧ (x :: l).IsChain R ∧ (x :: l).getLast (by simp) = y :=
  ReflTransGen.head_induction_on h (motive := fun a _ ↦
    ∃ l, (a :: l).Nodup ∧ (a :: l).IsChain R ∧ (a :: l).getLast (by simp) = y)
    ⟨[], by simp⟩ fun {a b} hab _ ih ↦ ih.elim fun l hl ↦
      if hm : a ∈ b :: l then suffix_witness hl.1 hl.2.1 _ hl.2.2 hm else
        ⟨b :: l, List.nodup_cons.mpr ⟨hm, hl.1⟩, hl.2.1.cons_cons hab,
          (List.getLast_cons (List.cons_ne_nil b l)).trans hl.2.2⟩

variable [Fintype V] [DecidableEq V]

lemma path_follows {l : List V} (hd : (y :: l).Nodup) (hc : (y :: l).IsChain R)
    (he : (y :: l).getLast (by simp) = x) {v : V} (hv : v ∈ (y :: l).formPerm.support)
    (h : v ≠ x) : R v ((y :: l).formPerm v) :=
  by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp
      (List.mem_of_formPerm_apply_ne (mem_support.mp hv))
    have ne : i ≠ l.length := fun h' ↦ h ((List.getElem_cons_length h').trans he)
    have hn : i + 1 < (y :: l).length := by simp only [List.length_cons] at hi ⊢; omega
    rw [List.formPerm_apply_lt_getElem _ hd i hn]
    exact hc.getElem i hn

/-- A specified edge can be retained when erasing loops from a return path. -/
lemma cycle_through (hxy : x ≠ y) (he : R x y) (h : ReflTransGen R y x) :
    ∃ c : Perm V, c.IsCycle ∧ c x = y ∧ ∀ v ∈ c.support, R v (c v) :=
  (simple_path h).elim fun l hl ↦
    have hn : l ≠ [] := fun k ↦ hxy (by subst l; exact hl.2.2.symm)
    have hl2 : 2 ≤ (y :: l).length := by have := List.length_pos_of_ne_nil hn; simp only [List.length_cons]; omega
    have hx : (y :: l).formPerm x = y :=
      (congrArg (y :: l).formPerm hl.2.2.symm).trans (List.formPerm_apply_getLast y l)
    ⟨(y :: l).formPerm, List.isCycle_formPerm hl.1 hl2, hx, fun v hv ↦
      if e : v = x then by subst v; rw [hx]; exact he
      else path_follows hl.1 hl.2.1 hl.2.2 hv e⟩

/-- Finite directed relations without loops or directed simple cycles are well founded. -/
lemma wf_of_no_cycle (hn : ∀ x, ¬R x x)
    (hc : ∀ c : Perm V, c.IsCycle → (∀ v ∈ c.support, R v (c v)) → False) :
    WellFounded R :=
  haveI : Std.Irrefl (TransGen R) :=
    ⟨fun x h ↦ (TransGen.tail'_iff.mp h).elim fun y k ↦
      (cycle_through (show y ≠ x from fun e ↦ hn x (e ▸ k.2)) k.2 k.1).elim fun c d ↦ hc c d.1 d.2.2⟩
  (Finite.wellFounded_of_trans_of_irrefl (TransGen R)).mono fun _ _ h ↦ TransGen.single h

lemma no_cycle_of_wf (hw : WellFounded R) {c : Perm V} (hc : c.IsCycle)
    (h : ∀ v ∈ c.support, R v (c v)) : False :=
  (hw.has_min (c.support : Set V) hc.nonempty_support).elim fun v hv ↦
    have hm : c⁻¹ v ∈ c.support := apply_mem_support.mp (by simpa using (show v ∈ c.support from hv.1))
    hv.2 _ hm (by simpa using h _ hm)

end P18
