import P18.Natural
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.GroupTheory.Perm.Finite

/-! # The literal supported permutations on a disjoint union -/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18
variable {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]

lemma add_cycles (p : Perm V) (q : Perm U) :
    (p.sumCongr q).cycleType = p.cycleType + q.cycleType :=
  by
    let i := Equiv.ofInjective (Sum.inl : V → V ⊕ U) Sum.inl_injective
    let j := Equiv.ofInjective (Sum.inr : U → V ⊕ U) Sum.inr_injective
    let a := p.extendDomain i
    let b := q.extendDomain j
    have hi (v : V) : a (.inl v) = .inl (p v) := extendDomain_apply_image p i v
    have hj (u : U) : b (.inr u) = .inr (q u) := extendDomain_apply_image q j u
    have ki (u : U) : a (.inr u) = .inr u := extendDomain_apply_not_subtype p i (by simp)
    have kj (v : V) : b (.inl v) = .inl v := extendDomain_apply_not_subtype q j (by simp)
    have hd : Perm.Disjoint a b := fun z ↦
      match z with
      | .inl v => Or.inr (kj v)
      | .inr u => Or.inl (ki u)
    have he : p.sumCongr q = a * b :=
      Equiv.ext fun z ↦ by
        cases z with
        | inl v => exact (show (a * b) (.inl v) = .inl (p v) from
            by rw [Perm.mul_apply,kj,hi]).symm
        | inr u => exact (show (a * b) (.inr u) = .inr (q u) from
            by rw [Perm.mul_apply,hj,ki]).symm
    rw [he,hd.cycleType_mul]
    exact congrArg₂ (· + ·) (cycleType_extendDomain i) (cycleType_extendDomain j)

lemma add_factors (p : Perm V) (q : Perm U) :
    (p.sumCongr q).cycleFactorsFinset.card = p.cycleFactorsFinset.card +
      q.cycleFactorsFinset.card :=
  by
    have h := congrArg Multiset.card (add_cycles p q)
    simpa only [Multiset.card_add,cycleType_def,Multiset.card_map,Finset.card_val] using h

lemma add_fixed (p : Perm V) (q : Perm U) :
    fixed (p.sumCongr q) = fixed p + fixed q :=
  have hp : p.cycleType.sum ≤ Fintype.card V := p.sum_cycleType.le.trans (card_le_univ _)
  have hq : q.cycleType.sum ≤ Fintype.card U := q.sum_cycleType.le.trans (card_le_univ _)
  by
    simp only [fixed,card_fixedPoints,add_cycles,Fintype.card_sum,Multiset.sum_add]
    omega

@[instance_reducible] def leftOrder (o : LinearOrder (V ⊕ U)) : LinearOrder V :=
  letI : LinearOrder (V ⊕ U) := o
  LinearOrder.lift' (Sum.inl : V → V ⊕ U) Sum.inl_injective

@[instance_reducible] def rightOrder (o : LinearOrder (V ⊕ U)) : LinearOrder U :=
  letI : LinearOrder (V ⊕ U) := o
  LinearOrder.lift' (Sum.inr : U → V ⊕ U) Sum.inr_injective

omit [DecidableEq V] [DecidableEq U] in
lemma add_exc (o : LinearOrder (V ⊕ U)) (p : Perm V) (q : Perm U) :
    exc o (p.sumCongr q) = exc (leftOrder o) p + exc (rightOrder o) q :=
  by
    let _ : LinearOrder (V ⊕ U) := o
    simp only [exc,card_filter,Fintype.sum_sum_type]
    rfl

variable (G : SimpleGraph V) (H : SimpleGraph U)

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
lemma supported_sum (p : Perm V) (q : Perm U) :
    allowed (G ⊕g H) (p.sumCongr q) ↔ allowed G p ∧ allowed H q :=
  by
    constructor
    · intro h
      exact ⟨fun v ↦ (h (.inl v)).imp Sum.inl.inj (fun k ↦ k),
        fun u ↦ (h (.inr u)).imp Sum.inr.inj (fun k ↦ k)⟩
    · rintro ⟨ha,hb⟩ (v|u)
      · exact (ha v).imp (congrArg Sum.inl) (fun k ↦ k)
      · exact (hb u).imp (congrArg Sum.inr) (fun k ↦ k)

def joinSupported (s : Supported G × Supported H) : Supported (G ⊕g H) :=
  ⟨s.1.val.sumCongr s.2.val,(supported_sum G H _ _).mpr ⟨s.1.property,s.2.property⟩⟩

omit [DecidableEq V] [DecidableEq U] in
lemma split_supported (s : Supported (G ⊕g H)) :
    ∃ p, joinSupported G H p = s :=
  by
    have h : Set.MapsTo s.val (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨v,rfl⟩
      rcases s.property (.inl v) with e|e
      · exact ⟨v,e.symm⟩
      · cases k : s.val (.inl v) with
        | inl u => exact ⟨u,rfl⟩
        | inr u => exact (SimpleGraph.not_adj_sum_inl_inr v u (k ▸ e)).elim
    obtain ⟨⟨p,q⟩,he⟩ := mem_sumCongrHom_range_of_perm_mapsTo_inl h
    change p.sumCongr q = s.val at he
    have k := (supported_sum G H p q).mp (he.symm ▸ s.property)
    exact ⟨(⟨p,k.1⟩,⟨q,k.2⟩),Subtype.ext he⟩

def supportedEquiv : (Supported G × Supported H) ≃ Supported (G ⊕g H) :=
  Equiv.ofBijective (joinSupported G H)
    ⟨fun a b h ↦
      have e : (a.1.val,a.2.val) = (b.1.val,b.2.val) :=
        sumCongrHom_injective (congrArg Subtype.val h)
      Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e)),
     split_supported G H⟩

end P18
