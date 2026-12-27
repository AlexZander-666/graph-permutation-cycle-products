import P18.Stabilization

/-! # Evaluation of a singleton edge block and validity of the common sign convention -/

noncomputable section
open Finset Equiv Equiv.Perm MvPolynomial
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma cycle_vertices (B : Block G) {c : Perm V} (ha : allowed (graphB B) c) :
    c.support ⊆ vertices B.val :=
  fun v hv ↦ (block_inside B ((allowed_iff _ _).mp ha v hv)).1

lemma bridge_small (B : Block G) (hB : B.val.card = 1) :
    (vertices B.val).card ≤ 2 :=
  (card_eq_one.mp hB).elim fun e he ↦ by
    rw [vertices,he,singleton_biUnion,Sym2.card_toFinset]
    split <;> decide

omit [DecidableEq V] in
lemma orient_nonempty (H : SimpleGraph V) : Nonempty (Orient H) :=
  ⟨induce H (LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective)⟩

lemma bridge_profile (B : Block G) (hB : B.val.card = 1) (D : Orient (graphB B)) :
    profile D = 0 :=
  funext fun c ↦ by
    by_cases h : c.IsCycle ∧ allowed (graphB B) c
    · have hu := (card_le_card (cycle_vertices B h.2)).trans (bridge_small B hB)
      have he := le_antisymm hu h.1.two_le_card_support
      have h1 := short_rise _ D h.2 (fun k ↦ k he)
      simp only [profile,if_pos h,circulation,h1,he,Pi.zero_apply]
      decide
    · simp [profile,h]

theorem bridge_tutte (B : Block G) (hB : B.val.card = 1) :
    MvPolynomial.eval at10 (tuttePoly B) = 1 :=
  by
    have hn := orient_nonempty (graphB B)
    have e : profile (G := graphB B) = (fun _ ↦ 0) := funext (bridge_profile B hB)
    rw [tutte_signed,e,Set.range_const,Set.ncard_singleton,Int.ofNat_one]

theorem bridge_factor (B : Block G) (hB : B.val.card = 1) :
    blockFactor (vertices B.val,B.val) = 1 :=
  by
    change ((MvPolynomial.eval at10 (tuttePoly B)).toNat + 1) / 2 = 1
    rw [bridge_tutte B hB]
    rfl

/-- Similarity uses one sign for the whole block. Swaps do not impose extra equations. -/
def sameLong (D E : Orient G) : Prop :=
  ∀ B : Block G,
    (∀ c, genuine G B c → circulation D.val c = circulation E.val c) ∨
    (∀ c, genuine G B c → circulation D.val c = -circulation E.val c)

theorem common_sign (D E : Orient G) : similar D E ↔ sameLong D E :=
  by
    constructor
    · intro h B
      rcases h B with k|k
      · left; intro c hc
        exact (restrict_profile D B hc.1 hc.2.1).symm.trans
          ((congrFun k c).trans (restrict_profile E B hc.1 hc.2.1))
      · right; intro c hc
        exact (restrict_profile D B hc.1 hc.2.1).symm.trans
          ((congrFun k c).trans (congrArg Neg.neg (restrict_profile E B hc.1 hc.2.1)))
    · intro h B
      rcases h B with k|k
      · left; funext c
        by_cases hc : genuine G B c
        · rw [restrict_profile D B hc.1 hc.2.1,restrict_profile E B hc.1 hc.2.1,k c hc]
        · rw [profile_zero G B D c hc,profile_zero G B E c hc]
      · right; funext c
        by_cases hc : genuine G B c
        · rw [Pi.neg_apply,restrict_profile D B hc.1 hc.2.1,restrict_profile E B hc.1 hc.2.1,k c hc]
        · rw [Pi.neg_apply,profile_zero G B D c hc,profile_zero G B E c hc,neg_zero]

end P18
