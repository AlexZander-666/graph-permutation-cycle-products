import P18.Components

/-!
# The connected-spanning Tutte evaluation counts signed profiles

Let Z(W) = (-1)^|W| when W is independent and 0 otherwise, A(W) count acyclic
orientations, and C_x(W) be the connected spanning sum with sign (-1)^(|E|+|W|+1)
on sets containing x. Then C_x * Z = mark x Z, while Z * A = eps. Multiplying
on the right by A leaves the exact number of orientations uniquely sourced at x.
-/

noncomputable section
open Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def connectedChoices (x : V) (S : Finset V) :=
  (ed G S).powerset.filter (fun A ↦ x ∈ S ∧ joins S A)

def connectedSum (x : V) (S : Finset V) : ℤ :=
  ∑ A ∈ connectedChoices G x S, (-1 : ℤ)^(A.card + S.card + 1)

abbrev Split (V : Type*) := Σ _ : Finset V, Finset (Sym2 V) × Finset (Sym2 V)

def splits (W : Finset V) (x : V) : Finset (Split V) :=
  W.powerset.sigma fun S ↦ connectedChoices G x S ×ˢ (ed G (W \ S)).powerset

def glue (p : Split V) := p.2.1 ∪ p.2.2

def unglue (W : Finset V) (x : V) (A : Finset (Sym2 V)) : Split V :=
  ⟨comp x A, A ∩ ed G (comp x A), A ∩ ed G (W \ comp x A)⟩

lemma mem_splits {p : Split V} {W : Finset V} {x : V} :
    p ∈ splits G W x ↔ p.1 ⊆ W ∧ (p.2.1 ⊆ ed G p.1 ∧ x ∈ p.1 ∧ joins p.1 p.2.1) ∧
      p.2.2 ⊆ ed G (W \ p.1) :=
  by simp only [splits,connectedChoices,mem_sigma,mem_powerset,mem_product,mem_filter]

lemma unglue_glue {p : Split V} {W : Finset V} {x : V} (h : p ∈ splits G W x) :
    unglue G W x (glue p) = p :=
  by
    rcases p with ⟨S,A,B⟩
    obtain ⟨_,⟨ha,hx,hj⟩,hb⟩ := (mem_splits G).mp h
    have e := comp_recover hx ha hb hj
    have h1 := take_left (ed_disjoint G W S) ha hb
    have h2 := take_left (ed_disjoint G W S).symm hb ha
    change comp x (A ∪ B) = S at e
    change (A ∪ B) ∩ ed G S = A at h1
    change (B ∪ A) ∩ ed G (W \ S) = B at h2
    rw [union_comm] at h2
    simp only [unglue,glue,e,h1,h2]

lemma sum_split {W : Finset V} {x : V} (hx : x ∈ W) (f : Finset (Sym2 V) → ℤ) :
    ∑ p ∈ splits G W x, f (glue p) = ∑ A ∈ (ed G W).powerset, f A :=
  sum_nbij' glue (unglue G W x)
    (fun _ h ↦
      have k := (mem_splits G).mp h
      mem_powerset.mpr (union_subset (k.2.1.1.trans (ed_mono _ k.1))
        (k.2.2.trans (ed_mono _ sdiff_subset))))
    (fun A h ↦
      have k := mem_powerset.mp h
      (mem_splits G).mpr ⟨comp_subset hx k,
        ⟨inter_subset_right,comp_self x A,comp_joins x k⟩,inter_subset_right⟩)
    (fun _ h ↦ unglue_glue G h)
    (fun _ h ↦ comp_split x (mem_powerset.mp h))
    (fun _ _ ↦ rfl)

lemma independent_sum (W : Finset V) :
    indSign G W = ∑ A ∈ (ed G W).powerset, (-1 : ℤ)^(A.card + W.card) :=
  by
    simp_rw [pow_add]
    rw [← sum_mul, sum_powerset_neg_one_pow_card]
    unfold indSign
    split <;> simp

lemma split_exponent {W : Finset V} {x : V} {p : Split V} (h : p ∈ splits G W x) :
    (-1 : ℤ)^(p.2.1.card + p.1.card + 1) * (-1 : ℤ)^(p.2.2.card + (W \ p.1).card)
       = -((-1 : ℤ)^((glue p).card + W.card)) :=
  by
    obtain ⟨hs,⟨ha,_,_⟩,hb⟩ := (mem_splits G).mp h
    have k := card_sdiff_add_card_eq_card hs
    have hc : (glue p).card = p.2.1.card + p.2.2.card :=
      card_union_of_disjoint ((ed_disjoint G W p.1).mono ha hb)
    rw [← pow_add, show p.2.1.card + p.1.card + 1 + (p.2.2.card + (W \ p.1).card)
      = (glue p).card + W.card + 1 by omega, pow_succ, mul_neg_one]

lemma connected_mark (x : V) :
    conv (connectedSum G x) (indSign G) = mark x (indSign G) :=
  funext fun W ↦ by
    by_cases hx : x ∈ W
    · unfold conv connectedSum mark
      rw [if_pos hx]
      simp_rw [independent_sum, sum_mul_sum, ← sum_product']
      rw [sum_sigma', ← sum_neg_distrib]
      exact (sum_congr rfl (fun _ h ↦ split_exponent G (W := W) (x := x) h)).trans
        (sum_split G hx (fun A ↦ -((-1 : ℤ)^(A.card + W.card))))
    · rw [mark,if_neg hx]
      refine sum_eq_zero fun S hs ↦ ?_
      have e : connectedChoices G x S = ∅ :=
        filter_eq_empty_iff.mpr (fun {_} _ h ↦ hx (mem_powerset.mp hs h.1))
      simp [connectedSum,e]

lemma connected_count (W : Finset V) {x : V} (hx : x ∈ W) :
    connectedSum G x W = (Nat.card (RootOr (onVerts G W) W x) : ℤ) :=
  have e : conv (mark x (indSign G)) (acCount G) = connectedSum G x :=
    by rw [← connected_mark, conv_assoc, source_inverse, conv_eps]
  (congrFun e W).symm.trans (root_count G W hx)

theorem profile_count {W : Finset V} (hi : inside G W) (hc : connectedOn G W)
    {x : V} (hx : x ∈ W) :
    (Set.range (profile (G := G))).ncard = (connectedSum G x W).toNat :=
  by
    rw [connected_count G W hx, on_full hi, Int.toNat_natCast,
      Nat.card_congr (rootEquiv hi hc hx), Nat.card_coe_set_eq]

end P18
