import P18.Rooted
import Mathlib.Data.Nat.Choose.Sum

/-! # Subset convolution and the two source inclusion-exclusion weights -/

noncomputable section
open Finset
open scoped Classical

namespace P18
variable {V : Type*} [DecidableEq V]

abbrev Weight (V : Type*) := Finset V → ℤ

def conv (f g : Weight V) (W : Finset V) : ℤ :=
  ∑ S ∈ W.powerset, f S * g (W \ S)

def eps (W : Finset V) : ℤ := if W = ∅ then 1 else 0

/-- Minus the part using the marked vertex. This convention absorbs the extra
sign in the connected-spanning expansion of the Tutte polynomial. -/
def mark (x : V) (f : Weight V) (W : Finset V) : ℤ := if x ∈ W then -f W else 0

lemma conv_eps (f : Weight V) : conv f eps = f :=
  funext fun W ↦ by
    unfold conv
    rw [sum_eq_single_of_mem W (mem_powerset.mpr (Subset.refl _))]
    · simp [eps]
    · intro S hs hn
      have hd : W \ S ≠ ∅ := fun e ↦ hn (Subset.antisymm (mem_powerset.mp hs)
        (sdiff_eq_empty_iff_subset.mp e))
      simp [eps,hd]

lemma diff_union_right {S T : Finset V} (h : Disjoint S T) : (S ∪ T) \ S = T :=
  Finset.ext fun x ↦ by
    simp only [mem_sdiff, mem_union]
    exact ⟨fun k ↦ k.1.resolve_left k.2, fun k ↦
      ⟨Or.inr k, fun i ↦ disjoint_left.mp h i k⟩⟩

lemma diff_decomp {S T : Finset V} (W : Finset V) (h : T ⊆ S) :
    (W \ T) \ (S \ T) = W \ S :=
  Finset.ext fun x ↦ by
    simp only [mem_sdiff]
    exact ⟨fun k ↦ ⟨k.1.1, fun i ↦ k.2 ⟨i,k.1.2⟩⟩,
      fun k ↦ ⟨⟨k.1,fun i ↦ k.2 (h i)⟩, fun i ↦ k.2 i.1⟩⟩

lemma conv_assoc (f g h : Weight V) : conv (conv f g) h = conv f (conv g h) :=
  funext fun W ↦ by
    simp only [conv, sum_mul, mul_sum, mul_assoc]
    rw [sum_sigma', sum_sigma' W.powerset]
    refine sum_nbij' (fun p ↦ ⟨p.2, p.1 \ p.2⟩) (fun q ↦ ⟨q.1 ∪ q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hs,ht⟩ := mem_sigma.mp ha
      exact mem_sigma.mpr ⟨mem_powerset.mpr ((mem_powerset.mp ht).trans (mem_powerset.mp hs)),
        mem_powerset.mpr (sdiff_subset_sdiff_left _ (mem_powerset.mp hs))⟩
    · intro a ha
      obtain ⟨hs,ht⟩ := mem_sigma.mp ha
      exact mem_sigma.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hs)
        ((mem_powerset.mp ht).trans sdiff_subset)), mem_powerset.mpr subset_union_left⟩
    · intro a ha
      have k := mem_powerset.mp (mem_sigma.mp ha).2
      exact Sigma.ext (union_sdiff_of_subset k) (HEq.refl _)
    · intro a ha
      have k := (subset_sdiff.mp (mem_powerset.mp (mem_sigma.mp ha).2)).2
      exact Sigma.ext rfl (heq_of_eq (diff_union_right k.symm))
    · intro a ha
      have k := mem_powerset.mp (mem_sigma.mp ha).2
      exact congrArg (fun z ↦ f a.2 * (g (a.1 \ a.2) * h z)) (diff_decomp W k).symm

lemma alternating (W : Finset V) :
    (∑ S ∈ W.powerset, (-1 : ℤ) ^ S.card) = eps W :=
  Finset.sum_powerset_neg_one_pow_card

lemma marked_alternating (x : V) (W : Finset V) (hw : W.Nonempty) :
    (∑ S ∈ W.powerset, if x ∈ S then -((-1 : ℤ) ^ S.card) else 0) =
      if W = {x} then 1 else 0 :=
  by
    have he : W.erase x = ∅ ↔ W = {x} := by
      constructor
      · intro h
        have hs : ∀ y ∈ W, y = x := fun y hy ↦ Classical.byContradiction
          fun hn ↦ (notMem_empty y) (h ▸ mem_erase.mpr ⟨hn,hy⟩)
        obtain ⟨y,hy⟩ := hw
        exact Finset.ext fun z ↦ ⟨fun hz ↦ mem_singleton.mpr (hs z hz),
            fun hz ↦ ((mem_singleton.mp hz).trans (hs y hy).symm).symm ▸ hy⟩
      · intro h
        simp [h]
    have hf : W.powerset.filter (fun S ↦ x ∉ S) = (W.erase x).powerset := by
      ext S
      simp only [mem_filter,mem_powerset]
      exact ⟨fun k _ i ↦ mem_erase.mpr ⟨fun h ↦ k.2 (h ▸ i), k.1 i⟩,
        fun k ↦ ⟨fun _ i ↦ (mem_erase.mp (k i)).2, fun i ↦ notMem_erase _ _ (k i)⟩⟩
    calc
      _ = ∑ S ∈ W.powerset, ((if x ∉ S then (-1 : ℤ) ^ S.card else 0) - (-1 : ℤ)^S.card) :=
        sum_congr rfl fun S _ ↦ by by_cases h : x ∈ S <;> simp [h]
      _ = _ := by
        rw [sum_sub_distrib, ← sum_filter, hf, alternating, alternating]
        simp [eps,hw.ne_empty,he]

end P18
