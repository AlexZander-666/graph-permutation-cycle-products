import P18.SwapCount
import P18.Blocks

/-! # Matching multiplicities as ordinary unordered sets of disjoint edges -/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def edgeSwap : Sym2 V → Perm V := Sym2.lift ⟨swap,swap_comm⟩

omit [Fintype V] in
lemma edgeSwap_pair (u v : V) : edgeSwap s(u,v) = swap u v := rfl

lemma edgeSwap_support {e : Sym2 V} (he : e ∈ edgesOf G) :
    (edgeSwap e).support = e.toFinset :=
  by
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [edgeSwap_pair,support_swap ((edge_mem G).mp he).ne]
      exact Finset.ext fun a ↦ by simp only [Sym2.mem_toFinset,Sym2.mem_iff,mem_insert,mem_singleton]

lemma edgeSwap_used {e : Sym2 V} (he : e ∈ edgesOf G) : used (edgeSwap e) = {e} :=
  by
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [used,edgeSwap_pair,support_swap ((edge_mem G).mp he).ne, image_insert,image_singleton,
        swap_apply_left,swap_apply_right,Sym2.eq_swap (a := v) (b := u)]
      simp

lemma edgeSwap_inj : Set.InjOn edgeSwap (edgesOf G : Set (Sym2 V)) :=
  fun _ he _ hf h ↦
    have k := (edgeSwap_used (G := G) he).symm.trans
      ((congrArg used h).trans (edgeSwap_used (G := G) hf))
    singleton_inj.mp k

lemma edgeSwap_properties {e : Sym2 V} (he : e ∈ edgesOf G) :
    (edgeSwap e).IsCycle ∧ allowed G (edgeSwap e) ∧ ¬isLong (edgeSwap e) :=
  by
    induction e using Sym2.inductionOn with
    | _ u v =>
      have ha := (edge_mem G).mp he
      rw [edgeSwap_pair]
      refine ⟨isCycle_swap ha.ne,?_,?_⟩
      · refine (allowed_iff _ _).mpr fun w hw ↦ ?_
        rw [support_swap ha.ne,mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl
        · rw [swap_apply_left]; exact ha
        · rw [swap_apply_right]; exact ha.symm
      · exact fun k ↦ k (card_support_eq_two.mpr ⟨u,v,ha.ne,rfl⟩)

lemma swap_witness {c : Perm V} (ha : allowed G c) (h : ¬isLong c) :
    ∃ e ∈ edgesOf G, edgeSwap e = c :=
  by
    obtain ⟨u,v,hn,e⟩ := card_support_eq_two.mp (not_not.mp h)
    subst c
    have adj : G.Adj u v :=
      (ha u).elim (fun k ↦ absurd ((swap_apply_left u v).symm.trans k) hn.symm)
        fun k ↦ (swap_apply_left u v) ▸ k
    exact ⟨s(u,v),(edge_mem G).mpr adj,rfl⟩

/-- A matching in the complement of the support of A. The edges are unordered. -/
abbrev EdgeMatching (A : Core G) := {M : Finset (Sym2 V) //
    M ⊆ edgesOf G ∧ (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset ∧
      ∀ c ∈ A.val.val, ∀ e ∈ M, _root_.Disjoint c.support e.toFinset}

def swapsOf (A : Core G) (M : EdgeMatching A) : Residual G A :=
  ⟨⟨M.val.image edgeSwap,
    fun _ h ↦ (mem_image.mp h).elim fun _ k ↦
      have he := edgeSwap_properties (M.property.1 k.1)
      k.2 ▸ And.intro he.1 he.2.1,
    fun _ hi _ hj hn ↦ (mem_image.mp hi).elim fun e he ↦ (mem_image.mp hj).elim fun f hf ↦
      have hne : e ≠ f := fun z ↦ hn (he.2.symm.trans ((congrArg edgeSwap z).trans hf.2))
      have dis : Perm.Disjoint (edgeSwap e) (edgeSwap f) :=
        disjoint_iff_disjoint_support.mpr <| by
          rw [edgeSwap_support (M.property.1 he.1),edgeSwap_support (M.property.1 hf.1)]
          exact M.property.2.1 he.1 hf.1 hne
      he.2 ▸ hf.2 ▸ dis⟩,
   fun _ h ↦ (mem_image.mp h).elim fun _ k ↦
     k.2 ▸ (edgeSwap_properties (M.property.1 k.1)).2.2,
   fun c hc _ h ↦ (mem_image.mp h).elim fun e k ↦
     have dis : Perm.Disjoint c (edgeSwap e) := disjoint_iff_disjoint_support.mpr <|
       by rw [edgeSwap_support (M.property.1 k.1)]; exact M.property.2.2 c hc e k.1
     k.2 ▸ dis⟩

def edgesOfSwaps (A : Core G) (T : Residual G A) : EdgeMatching A :=
  ⟨(edgesOf G).filter (fun e ↦ edgeSwap e ∈ T.val.val), filter_subset _ _,
    fun e h f k hn ↦
      have a := mem_filter.mp h
      have b := mem_filter.mp k
      have hd := T.val.property.2 a.2 b.2 (fun he ↦ hn (edgeSwap_inj a.1 b.1 he))
      by
        change _root_.Disjoint e.toFinset f.toFinset
        rw [← edgeSwap_support a.1,← edgeSwap_support b.1]
        exact hd.disjoint_support,
    fun c hc e h ↦
      have a := mem_filter.mp h
      by rw [← edgeSwap_support a.1]; exact (T.property.2 c hc _ a.2).disjoint_support⟩

def matchingEquiv (A : Core G) : EdgeMatching A ≃ Residual G A where
  toFun := swapsOf A
  invFun := edgesOfSwaps A
  left_inv M := Subtype.ext <| Finset.ext fun _ ↦ mem_filter.trans <|
    ⟨fun k ↦ (mem_image.mp k.2).elim fun _ h ↦ edgeSwap_inj (M.property.1 h.1) k.1 h.2 ▸ h.1,
      fun k ↦ ⟨M.property.1 k,mem_image_of_mem edgeSwap k⟩⟩
  right_inv T := Subtype.ext <| Subtype.ext <| Finset.ext fun c ↦ mem_image.trans <|
    ⟨fun k ↦ k.elim fun _ h ↦ h.2 ▸ (mem_filter.mp h.1).2,
      fun k ↦ (swap_witness (T.val.property.1 c k).2 (T.property.1 c k)).elim fun e h ↦
        ⟨e,mem_filter.mpr ⟨h.1,h.2.symm ▸ k⟩,h.2⟩⟩

lemma matching_card (A : Core G) (M : EdgeMatching A) :
    ((matchingEquiv A) M).val.val.card = M.val.card :=
  Finset.card_image_iff.mpr (edgeSwap_inj.mono M.property.1)

abbrev MatchJ (A : Core G) (j : ℕ) := {M : EdgeMatching A // M.val.card = j}
def matchJEquiv (A : Core G) (j : ℕ) : MatchJ A j ≃ SwapJ A j :=
  (matchingEquiv A).subtypeEquiv fun M ↦ (matching_card A M).symm ▸ Iff.rfl

/-- The multiplicity in a compressed row is exactly the ordinary matching number. -/
theorem residual_matching_number (A : Core G) (j : ℕ) :
    matchingCount G A j = Nat.card (MatchJ A j) :=
  (count_swapJ A j).symm.trans (Nat.card_congr (matchJEquiv A j)).symm

end P18
