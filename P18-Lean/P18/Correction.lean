import P18.Bounded

/-!
# The lower-length correction and how it cancels at a first discrepancy

Changing each shorter directed cycle to its reverse when necessary induces a
bijection of the long-cycle families and preserves the *same* residual matchings.
In general higher layers retain an inhomogeneous term.
-/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def reverseCore (D E : Orient G) (A : Core G) : Core G :=
  ⟨turnPack D.val E.val A.val, fun _ h ↦ (mem_map.mp h).elim fun c k ↦
    k.2 ▸ (show isLong (turnEquiv D.val E.val c) from
      by rw [isLong,support_turn]; exact A.property c k.1)⟩

lemma rev_involutive (D E : Orient G) : Function.Involutive (reverseCore D E) :=
  fun A ↦ Subtype.ext <| pack_inv D.val E.val A.val

lemma rev_card (D E : Orient G) (A : Core G) :
    (reverseCore D E A).val.val.card = A.val.val.card := card_map _

lemma rev_moved (D E : Orient G) (A : Core G) :
    moved G (reverseCore D E A).val = moved G A.val :=
  (sum_map _ _ _).trans <| sum_congr rfl fun c _ ↦ congrArg Finset.card (support_turn _ _ c)

lemma rev_excess (D E : Orient G) (A : Core G) :
    excess G (reverseCore D E A) = excess G A :=
  (sum_map _ _ _).trans <| sum_congr rfl fun c _ ↦
    congrArg (fun s : Finset V ↦ s.card - 2) (support_turn _ _ c)

def revResidual (D E : Orient G) (A : Core G) :
    Residual G A ≃ Residual G (reverseCore D E A) where
  toFun T := ⟨T.val,T.property.1,fun _ h b hb ↦
    (mem_map.mp h).elim fun c hc ↦ hc.2 ▸
      (show Perm.Disjoint (turnEquiv D.val E.val c) b from
        disjoint_iff_disjoint_support.mpr
          (by rw [support_turn]; exact (T.property.2 c hc.1 b hb).disjoint_support))⟩
  invFun T := ⟨T.val,T.property.1,fun c hc b hb ↦
    have h : Perm.Disjoint (turnEquiv D.val E.val c) b :=
      T.property.2 _ (Finset.mem_map.mpr ⟨c,hc,rfl⟩) b hb
    disjoint_iff_disjoint_support.mpr
      (by rw [← support_turn D.val E.val c]; exact h.disjoint_support)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma rev_matching (D E : Orient G) (A : Core G) (j : ℕ) :
    matchingCount G (reverseCore D E A) j = matchingCount G A j :=
  by
    unfold matchingCount
    rw [card_filter,card_filter]
    exact (Fintype.sum_equiv (revResidual D E A)
      (fun T ↦ if T.val.val.card = j then (1 : ℕ) else 0)
      (fun T ↦ if T.val.val.card = j then (1 : ℕ) else 0) (fun _ ↦ rfl)).symm

def earlierAgree (D E : Orient G) (m : ℕ) : Prop :=
  ∀ c : Perm V, c.IsCycle → allowed G c → c.support.card < m →
    circulation D.val c = circulation E.val c ∨ circulation D.val c = -circulation E.val c

lemma earlier_rises (D E : Orient G) {m : ℕ} (h : earlierAgree D E m)
    (A : Core G) (hm : ∀ c ∈ A.val.val, c.support.card < m) :
    packRises G E (reverseCore D E A).val = packRises G D A.val :=
  (sum_map _ _ _).trans <| sum_congr rfl fun c hc ↦
    have k := A.val.property.1 c hc
    rise_turn D E k.2 (h c k.1 k.2 (hm _ hc))

def contribution (D : Orient G) (A : Core G) (j : ℕ) (b : Degree) : ℚ :=
  (matchingCount G A j : ℚ) * (if groupedDegree G D A j = b then 1 else 0)

lemma zero_wrong_layer (D : Orient G) (A : Core G) (j : ℕ) (b : Degree)
    (h : rowExcess (Fintype.card V) b ≠ excess G A) : contribution D A j b = 0 :=
  if hj : matchingCount G A j = 0 then by simp [contribution,hj]
  else
    have hn : groupedDegree G D A j ≠ b :=
      fun he ↦ h (he ▸ excess_of_row G D A hj)
    by simp [contribution,hn]

lemma non_single_short (A : Core G) (h : A.val.val.card ≠ 1)
    (c : Perm V) (hc : c ∈ A.val.val) :
    c.support.card < excess G A + 2 :=
  by
    by_contra hn
    have hm := excess_at G A hc
    have hl := long_len G A hc
    have hs := leading_singleton G A hc (by omega)
    exact h (hs ▸ card_singleton _)

lemma non_single_agree (D E : Orient G) (A : Core G) (j : ℕ) (b : Degree)
    (h : earlierAgree D E (rowExcess (Fintype.card V) b + 2)) (hk : A.val.val.card ≠ 1) :
    contribution D A j b = contribution E (reverseCore D E A) j b :=
  by
    by_cases he : rowExcess (Fintype.card V) b = excess G A
    · have hr := earlier_rises D E h A (by rw [he]; exact non_single_short A hk)
      have hd : groupedDegree G E (reverseCore D E A) j = groupedDegree G D A j :=
        by simp only [groupedDegree,rev_card,rev_moved,hr]
      simp only [contribution,rev_matching,hd]
    · rw [zero_wrong_layer D A j b he,
        zero_wrong_layer E _ j b (by rw [rev_excess]; exact he)]

/-- This includes the constant pure-matching term. -/
def correction (D : Orient G) (b : Degree) : ℚ :=
  ∑ A : Core G, if A.val.val.card = 1 then 0 else
    ∑ j ∈ range (Fintype.card V + 1), contribution D A j b

theorem correction_agree (D E : Orient G) (b : Degree)
    (h : earlierAgree D E (rowExcess (Fintype.card V) b + 2)) :
    correction D b = correction E b :=
  Fintype.sum_equiv ((rev_involutive D E).toPerm _)
    (fun A ↦ if A.val.val.card = 1 then 0 else
      ∑ j ∈ range (Fintype.card V + 1), contribution D A j b)
    (fun A ↦ if A.val.val.card = 1 then 0 else
      ∑ j ∈ range (Fintype.card V + 1), contribution E A j b)
    (fun A ↦ by
      change _ = if (reverseCore D E A).val.val.card = 1 then 0 else
        ∑ j ∈ range (Fintype.card V + 1), contribution E (reverseCore D E A) j b
      rw [rev_card]
      split
      · rfl
      · next hk => exact sum_congr rfl fun j _ ↦ non_single_agree D E A j b h hk)

end P18
