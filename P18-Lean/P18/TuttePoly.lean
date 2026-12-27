import P18.ComponentRank
import P18.LinearLayer
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Direct evaluation of the usual two-variable Tutte subset expansion -/

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- B is connected. Keep the whole vertex set of B, including isolated vertices
of each spanning edge subset A. Variables false and true stand for X and Y. -/
def tuttePoly (B : Block G) : MvPolynomial Bool ℤ :=
  ∑ A ∈ B.val.powerset,
    let k := (parts (vertices B.val) A).card
    (X false - 1)^(k - 1) * (X true - 1)^(A.card + k - (vertices B.val).card)

def at10 : Bool → ℤ := fun b ↦ if b then 0 else 1

lemma on_block (B : Block G) : ed (graphB B) (vertices B.val) = B.val :=
  by rw [ed,on_full (block_inside B),edges_graphB]

lemma components_block (B : Block G) : (parts (vertices B.val) B.val).card = 1 :=
  (one_part (vertices_nonempty B) ((on_block B).ge : B.val ⊆ ed (graphB B) (vertices B.val))).mpr
    fun S hs hn he ↦ (block_connected B S hs hn he).elim fun u h ↦
      h.2.elim fun v k ↦ ⟨u,h.1,v,k.1,k.2.1,(block_adj B).mp k.2.2⟩

lemma tutte_term (B : Block G) {A : Finset (Sym2 V)} (ha : A ⊆ B.val) :
    let n := (vertices B.val).card
    let k := (parts (vertices B.val) A).card
    (0 : ℤ)^(k-1) * (-1 : ℤ)^(A.card + k - n) =
      if spans B.val A then (-1 : ℤ)^(A.card + n + 1) else 0 :=
  by
    have hsub : A ⊆ ed (graphB B) (vertices B.val) := by rw [on_block]; exact ha
    have h1 : (parts (vertices B.val) A).card = 1 ↔ spans B.val A :=
      one_part (vertices_nonempty B) hsub
    have h2 := parts_pos (vertices_nonempty B) A
    have h3 := nullity_nonneg hsub
    dsimp only
    by_cases h : spans B.val A
    · have hk := h1.mpr h
      rw [if_pos h,hk,Nat.sub_self,pow_zero,one_mul,
        neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (A.card + (vertices B.val).card + 1)]
      congr 1
      omega
    · have ne := mt h1.mp h
      rw [if_neg h,zero_pow (by omega),zero_mul]

theorem tutte_eval (B : Block G) :
    MvPolynomial.eval at10 (tuttePoly B) =
      ∑ A ∈ B.val.powerset, if spans B.val A then
        (-1 : ℤ) ^ (A.card + (vertices B.val).card + 1) else 0 :=
  by
    unfold tuttePoly
    rw [map_sum]
    refine sum_congr rfl fun A h ↦ ?_
    simp only [map_mul,map_pow,map_sub,eval_X,map_one,at10,Bool.false_eq_true,if_false,
      if_true,sub_self,zero_sub]
    exact tutte_term B (mem_powerset.mp h)

theorem tutte_signed (B : Block G) :
    MvPolynomial.eval at10 (tuttePoly B) = ((Set.range (profile (G := graphB B))).ncard : ℤ) :=
  by
    obtain ⟨x,hx⟩ := vertices_nonempty B
    have e := connected_count (graphB B) (vertices B.val) hx
    rw [on_full (block_inside B), Nat.card_congr (rootEquiv (block_inside B) (block_connected B) hx),
      Nat.card_coe_set_eq] at e
    rw [tutte_eval,← e,connectedSum,connectedChoices,on_block,sum_filter]
    simp only [hx,true_and]
    rfl

def tutteBound (G : SimpleGraph V) : ℕ :=
  ∏ B : Block G, ((MvPolynomial.eval at10 (tuttePoly B)).toNat + 1) / 2

theorem bound_eq_tutte (G : SimpleGraph V) : bound G = tutteBound G :=
  (classes_card G).symm.trans <| Nat.card_pi.trans <| prod_congr rfl fun B _ ↦
    (Nat.card_coe_set_eq _).trans <| (orbit_count (graphB B)).trans
      (by rw [tutte_signed,Int.toNat_natCast])

theorem original_question (G : SimpleGraph V) :
    (Set.range (eulerian G)).ncard = tutteBound G ↔ fullRecovery G :=
  by rw [← bound_eq_tutte]; exact full_recovery_iff G

end P18
