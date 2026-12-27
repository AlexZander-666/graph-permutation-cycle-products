import P18.Orientation
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Cycle packings, matchings, and the vertex statistics
A directed cycle is a cyclic permutation on its support, with all other points fixed.
Disjoint directed cycles of length two give each matching exactly once.
-/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def allowed (s : Perm V) : Prop := ∀ v, s v = v ∨ G.Adj v (s v)

abbrev Supported := {s : Perm V // allowed G s}

/-- Disjoint family of directed simple cycles, with swaps included. -/
abbrev Pack := {S : Finset (Perm V) // (∀ c ∈ S, c.IsCycle ∧ allowed G c) ∧
  (S : Set (Perm V)).Pairwise Perm.Disjoint}

lemma allowed_iff (s : Perm V) :
    allowed G s ↔ ∀ v ∈ s.support, G.Adj v (s v) :=
  ⟨fun h v hv ↦ (h v).resolve_left (mem_support.mp hv),
    fun h v ↦ or_iff_not_imp_left.mpr fun hn ↦ h v (mem_support.mpr hn)⟩

lemma factor_allowed {s c : Perm V} (h : allowed G s) (hc : c ∈ s.cycleFactorsFinset) :
    allowed G c :=
  (allowed_iff G c).mpr fun v hv ↦ (mem_cycleFactorsFinset_iff.mp hc).2 v hv |>.symm ▸
    (allowed_iff G s).mp h v (mem_cycleFactorsFinset_support_le hc hv)

lemma allowed_of_factors {s : Perm V} (h : ∀ c ∈ s.cycleFactorsFinset, allowed G c) :
    allowed G s :=
  (allowed_iff G s).mpr fun v hv ↦
    have hc := cycleOf_mem_cycleFactorsFinset_iff.mpr hv
    have hadj := (allowed_iff G _).mp (h _ hc) v
      (mem_support_cycleOf_iff.mpr ⟨SameCycle.refl s v, hv⟩)
    (s.cycleOf_apply_self v) ▸ hadj

def decompose (s : Supported G) : Pack G :=
  ⟨s.val.cycleFactorsFinset, fun _ h ↦
    ⟨(mem_cycleFactorsFinset_iff.mp h).1, factor_allowed G s.property h⟩,
    s.val.cycleFactorsFinset_pairwise_disjoint⟩

def assemble (P : Pack G) : Perm V :=
  P.val.noncommProd id (P.property.2.mono' fun _ _ ↦ Perm.Disjoint.commute)

lemma factors_assemble (P : Pack G) : (assemble G P).cycleFactorsFinset = P.val :=
  cycleFactorsFinset_eq_finset.mpr ⟨fun c hc ↦ (P.property.1 c hc).1, P.property.2, rfl⟩

lemma assemble_allowed (P : Pack G) : allowed G (assemble G P) :=
  allowed_of_factors G fun c h ↦ (P.property.1 c (factors_assemble G P ▸ h)).2

/-- Both constructions preserve the data, including the empty packing. -/
def cycleEquiv : Supported G ≃ Pack G where
  toFun := decompose G
  invFun P := ⟨assemble G P, assemble_allowed G P⟩
  left_inv s := Subtype.ext (s.val.cycleFactorsFinset_noncommProd)
  right_inv P := Subtype.ext (factors_assemble G P)


def moved (P : Pack G) := ∑ c ∈ P.val, c.support.card

def rises (D : V → V → Prop) (c : Perm V) : ℕ :=
  ∑ v ∈ c.support, if D v (c v) then 1 else 0

def packRises (D : Orient G) (P : Pack G) := ∑ c ∈ P.val, rises D.val c

def fixed (s : Perm V) := Fintype.card (Function.fixedPoints s)

def exc (o : LinearOrder V) (s : Perm V) :=
  letI : LinearOrder V := o
  (Finset.univ.filter fun v ↦ v < s v).card

lemma support_union (s : Perm V) :
    s.support = s.cycleFactorsFinset.biUnion Perm.support :=
  Finset.ext fun _ ↦ mem_support_iff_mem_support_of_mem_cycleFactorsFinset.trans
    Finset.mem_biUnion.symm

lemma disjoint_supports (s : Perm V) :
    (s.cycleFactorsFinset : Set (Perm V)).PairwiseDisjoint Perm.support :=
  fun _ ha _ hb hn ↦ (s.cycleFactorsFinset_pairwise_disjoint ha hb hn).disjoint_support

lemma moved_eq (s : Supported G) :
    moved G (decompose G s) = s.val.support.card :=
  (Finset.card_biUnion (disjoint_supports s.val)).symm.trans
    (congrArg Finset.card (support_union s.val).symm)

lemma fixed_eq (s : Supported G) :
    fixed s.val = Fintype.card V - moved G (decompose G s) :=
  (Perm.card_fixedPoints s.val).trans <| congrArg (Fintype.card V - ·)
    (s.val.sum_cycleType.trans (moved_eq G s).symm)

lemma sum_rises (D : V → V → Prop) (s : Perm V) :
    rises D s = ∑ c ∈ s.cycleFactorsFinset, rises D c :=
  let h := fun v ↦ if D v (s v) then 1 else 0
  (congrArg (fun r ↦ ∑ v ∈ r, h v) (support_union s)).trans <|
    (Finset.sum_biUnion (disjoint_supports s) (f := h)).trans <|
      Finset.sum_congr rfl fun _ hc ↦ Finset.sum_congr rfl fun v hv ↦
        congrArg (fun z ↦ if D v z then 1 else 0)
          ((mem_cycleFactorsFinset_iff.mp hc).2 v hv).symm


lemma exc_eq (o : LinearOrder V) (s : Supported G) :
    exc o s.val = packRises G (induce G o) (decompose G s) :=
  letI : LinearOrder V := o
  let w := fun v ↦ if v < s.val v then 1 else 0
  have h0 : ∀ v ∈ (univ : Finset V), v ∉ s.val.support → w v = 0 :=
    fun v _ hv ↦ if_neg (notMem_support.mp hv |>.symm ▸ lt_irrefl v)
  have hs : (∑ v ∈ s.val.support, w v) = rises (induce G o).val s.val :=
    Finset.sum_congr rfl fun v hv ↦
      ite_congr (propext (show v < s.val v ↔ G.Adj v (s.val v) ∧ v < s.val v from
        ⟨fun h ↦ ⟨(allowed_iff G s.val).mp s.property v hv, h⟩, And.right⟩))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
  (Finset.card_filter (fun v ↦ v < s.val v) Finset.univ).trans <|
    (Finset.sum_subset (Finset.subset_univ _) h0).symm.trans <|
      hs.trans (sum_rises (induce G o).val s.val)

/-- Coordinates are literally the exponents of x, y, t, in this order. -/
abbrev Degree := ℕ × ℕ × ℕ

def originalDegree (o : LinearOrder V) (s : Supported G) : Degree :=
  (fixed s.val + s.val.cycleFactorsFinset.card, fixed s.val, exc o s.val)

def packDegree (D : Orient G) (P : Pack G) : Degree :=
  let f := Fintype.card V - moved G P
  (f + P.val.card, f, packRises G D P)

lemma degree_preserved (o : LinearOrder V) (s : Supported G) :
    originalDegree G o s = packDegree G (induce G o) (cycleEquiv G s) :=
  congrArg₂ (fun f a ↦ (f + s.val.cycleFactorsFinset.card, f, a))
    (fixed_eq G s) (exc_eq G o s)

end P18

