import P18.Induced

/-! # The acyclic orientation series and its marked version -/

noncomputable section
open Finset
open scoped Classical

namespace P18

lemma sum_pred_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (z : ℤ) :
    (∑ a : α, if p a then z else 0) = z * (Nat.card {a // p a} : ℤ) :=
  by rw [← sum_filter, sum_const, Nat.card_eq_fintype_card, Fintype.card_subtype,
      nsmul_eq_mul, mul_comm]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def overSources (G : SimpleGraph V) (W : Finset V) (f : Weight V) : ℤ :=
  ∑ S ∈ W.powerset, f S * (Nat.card (WithSources G W S) : ℤ)

omit [Fintype V] in
lemma source_sum (W : Finset V) (f : Weight V) [Fintype (Orient (onVerts G W))] :
    overSources G W f =
      ∑ D : Orient (onVerts G W), ∑ S ∈ (sources W D).powerset, f S :=
  by
    unfold overSources
    change (∑ S ∈ W.powerset,
      f S * (Nat.card {D : Orient (onVerts G W) // S ⊆ sources W D} : ℤ)) = _
    simp_rw [← sum_pred_card]
    rw [sum_comm]
    exact sum_congr rfl fun D _ ↦
      (sum_filter (fun S ↦ S ⊆ sources W D) f).symm.trans <|
        congrArg (fun t ↦ ∑ S ∈ t, f S) (Finset.ext fun S ↦
          mem_filter.trans <| (and_iff_right_of_imp fun k ↦
            mem_powerset.mpr (k.trans (src_subset W D))).trans mem_powerset.symm)

def alt (S : Finset V) := (-1 : ℤ)^S.card

lemma source_conv (W : Finset V) :
    conv (indSign G) (acCount G) W = overSources G W alt :=
  sum_congr rfl fun S hs ↦ by
    rw [withSources_count G (mem_powerset.mp hs)]
    unfold indSign alt
    split <;> simp

lemma source_mark (W : Finset V) (x : V) :
    conv (mark x (indSign G)) (acCount G) W = overSources G W (mark x alt) :=
  sum_congr rfl fun S hs ↦ by
    rw [withSources_count G (mem_powerset.mp hs)]
    unfold indSign alt mark
    by_cases hx : x ∈ S <;> by_cases e : ed G S = ∅ <;> simp [hx,e]

omit [DecidableEq V] in
lemma ed_empty : ed G ∅ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun e ↦ Sym2.inductionOn e fun u _ k ↦
    notMem_empty u (ed_mem.mp k).1

/-- Unmarked source inclusion-exclusion. -/
theorem source_inverse : conv (indSign G) (acCount G) = eps :=
  funext fun W ↦ by
    by_cases hw : W.Nonempty
    · let _ := Fintype.ofFinite (Orient (onVerts G W))
      rw [source_conv, source_sum]
      exact (sum_eq_zero fun D _ ↦
        (alternating (sources W D)).trans (if_neg
          (src_nonempty (on_inside G W) D hw).ne_empty)).trans (if_neg hw.ne_empty).symm
    · have e := not_nonempty_iff_eq_empty.mp hw
      simp [e,conv,indSign,eps,ed_empty,acCount_empty]

/-- The marked convolution counts orientations with one specified source. -/
theorem root_count (W : Finset V) {x : V} (hx : x ∈ W) :
    conv (mark x (indSign G)) (acCount G) W =
      (Nat.card (RootOr (onVerts G W) W x) : ℤ) :=
  by
    let _ := Fintype.ofFinite (Orient (onVerts G W))
    rw [source_mark, source_sum]
    refine (sum_congr rfl (g := fun D ↦ if rooted W x D then (1 : ℤ) else 0) ?_).trans ?_
    · intro D _
      exact (marked_alternating x _ (src_nonempty (on_inside G W) D ⟨x,hx⟩)).trans
        (by simp only [singleton_src (on_inside G W) hx D])
    · exact (sum_pred_card (fun D : Orient (onVerts G W) ↦ rooted W x D) 1).trans (one_mul _)

end P18
