import P18.Observations
import Mathlib.Data.Fintype.Sigma

/-! # Long cycles, residual matchings and the excess filtration -/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def isLong (c : Perm V) : Prop := c.support.card ≠ 2

abbrev Core := {A : Pack G // ∀ c ∈ A.val, isLong c}

/-- The matching consists of allowed swaps, disjoint from one another and all core cycles. -/
abbrev Residual (A : Core G) := {T : Pack G //
    (∀ c ∈ T.val, ¬isLong c) ∧ ∀ a ∈ A.val.val, ∀ b ∈ T.val, Perm.Disjoint a b}

def subpack (P : Pack G) (p : Perm V → Prop) [DecidablePred p] : Pack G :=
  ⟨P.val.filter p, fun c hc ↦ P.property.1 c (mem_filter.mp hc).1,
    fun _ hi _ hj h ↦ P.property.2 (mem_filter.mp hi).1 (mem_filter.mp hj).1 h⟩

def longPart (P : Pack G) : Core G :=
  ⟨subpack G P isLong, fun _ hc ↦ (mem_filter.mp hc).2⟩

def matchingPart (P : Pack G) : Residual G (longPart G P) :=
  ⟨subpack G P (fun c ↦ ¬isLong c), fun _ hc ↦ (mem_filter.mp hc).2,
    fun _ ha _ hb ↦ P.property.2 (mem_filter.mp ha).1 (mem_filter.mp hb).1
      (fun hab ↦ (mem_filter.mp hb).2 (hab ▸ (mem_filter.mp ha).2))⟩

lemma parts_disjoint (A : Core G) (T : Residual G A) :
    _root_.Disjoint A.val.val T.val.val :=
  Finset.disjoint_left.mpr fun c h k ↦ T.property.1 c k (A.property c h)

def combine (A : Core G) (T : Residual G A) : Pack G :=
  ⟨A.val.val ∪ T.val.val,
    fun c hc ↦ (mem_union.mp hc).elim (A.val.property.1 c) (T.val.property.1 c),
    (coe_union A.val.val T.val.val).symm ▸
      Set.pairwise_union.mpr ⟨A.val.property.2, T.val.property.2,
        fun a ha b hb _ ↦ ⟨T.property.2 a ha b hb,(T.property.2 a ha b hb).symm⟩⟩⟩

def joinParts (u : Σ A : Core G, Residual G A) : Pack G := combine G u.1 u.2

lemma joinParts_surjective : Function.Surjective (joinParts G) :=
  fun P ↦ ⟨⟨longPart G P,matchingPart G P⟩,
    Subtype.ext (filter_union_filter_not_eq isLong P.val)⟩


lemma recover_long (u : Σ A : Core G, Residual G A) :
    (joinParts G u).val.filter isLong = u.1.val.val :=
  (filter_union isLong u.1.val.val u.2.val.val).trans <|
    (congrArg₂ (· ∪ ·) (filter_eq_self.mpr u.1.property)
      (filter_eq_empty_iff.mpr fun {_} hc ↦ u.2.property.1 _ hc)).trans (union_empty _)

lemma recover_matching (u : Σ A : Core G, Residual G A) :
    (joinParts G u).val.filter (fun c ↦ ¬isLong c) = u.2.val.val :=
  (filter_union (fun c ↦ ¬isLong c) u.1.val.val u.2.val.val).trans <|
    (congrArg₂ (· ∪ ·)
      (filter_eq_empty_iff.mpr fun {_} hc hn ↦ hn (u.1.property _ hc))
      (filter_eq_self.mpr u.2.property.1)).trans (empty_union _)

lemma residual_heq {A B : Core G} (ha : A = B)
    {T : Residual G A} {U : Residual G B} (h : T.val.val = U.val.val) : HEq T U :=
  by subst B; exact heq_of_eq (Subtype.ext (Subtype.ext h))

lemma joinParts_injective : Function.Injective (joinParts G) :=
  fun u v h ↦
    have ha : u.1 = v.1 := Subtype.ext <| Subtype.ext <| (recover_long G u).symm.trans <|
      (congrArg (fun P : Pack G ↦ P.val.filter isLong) h).trans (recover_long G v)
    Sigma.ext ha (residual_heq G ha <| (recover_matching G u).symm.trans <|
      (congrArg (fun P : Pack G ↦ P.val.filter (fun c ↦ ¬isLong c)) h).trans
        (recover_matching G v))

def partsEquiv : (Σ A : Core G, Residual G A) ≃ Pack G :=
  Equiv.ofBijective _ ⟨joinParts_injective G,joinParts_surjective G⟩


lemma rises_swap (D : Orient G) {u v : V} (ha : G.Adj u v) :
    rises D.val (swap u v) = 1 :=
  ((D.property.2 u v).mp ha).elim
    (fun h ↦ by simp [rises, support_swap ha.ne, filter_insert, filter_singleton, h, D.property.1.asymmetric u v h])
    (fun h ↦ by simp [rises, support_swap ha.ne, filter_insert, filter_singleton, h, D.property.1.asymmetric v u h])

lemma short_rise (D : Orient G) {c : Perm V} (ha : allowed G c) (h : ¬isLong c) :
    rises D.val c = 1 :=
  have hs := card_support_eq_two.mp (not_not.mp h)
  hs.elim fun u hu ↦ hu.elim fun v hv ↦
    have hj : G.Adj u v := (show allowed G (swap u v) from hv.2 ▸ ha) u |>.elim
      (fun he ↦ absurd ((swap_apply_left u v).symm.trans he) hv.1.symm)
      (fun he ↦ (swap_apply_left u v) ▸ he)
    hv.2.symm ▸ rises_swap G D hj

lemma matching_moved {A : Core G} (T : Residual G A) :
    moved G T.val = 2 * T.val.val.card :=
  (Finset.sum_congr (s₁ := T.val.val) (f := fun c : Perm V ↦ c.support.card) rfl (g := fun _ ↦ (2 : ℕ))
    fun c hc ↦ (show c.support.card = 2 from Classical.byContradiction (T.property.1 c hc))).trans <|
    by simp [mul_comm]

lemma matching_rises (D : Orient G) {A : Core G} (T : Residual G A) :
    packRises G D T.val = T.val.val.card :=
  (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℕ))
    fun c hc ↦ short_rise G D (T.val.property.1 c hc).2 (T.property.1 c hc)).trans
    (Finset.card_eq_sum_ones _).symm

lemma combine_moved (A : Core G) (T : Residual G A) :
    moved G (combine G A T) = moved G A.val + 2 * T.val.val.card :=
  (Finset.sum_union (parts_disjoint G A T) (f := fun c ↦ c.support.card)).trans
    (congrArg (moved G A.val + ·) (matching_moved G T))

lemma combine_rises (D : Orient G) (A : Core G) (T : Residual G A) :
    packRises G D (combine G A T) = packRises G D A.val + T.val.val.card :=
  (Finset.sum_union (parts_disjoint G A T) (f := rises D.val)).trans
    (congrArg (packRises G D A.val + ·) (matching_rises G D T))


lemma moved_le (P : Pack G) : moved G P ≤ Fintype.card V :=
  let s := (cycleEquiv G).symm P
  have he : decompose G s = P := (cycleEquiv G).apply_symm_apply P
  (congrArg (moved G) he.symm).le.trans <|
    (moved_eq G s).le.trans (card_le_univ s.val.support)

def groupedDegree (D : Orient G) (A : Core G) (j : ℕ) : Degree :=
  let f := Fintype.card V - (moved G A.val + 2 * j)
  (f + (A.val.val.card + j), f, packRises G D A.val + j)

lemma grouped_eq (D : Orient G) (A : Core G) (T : Residual G A) :
    packDegree G D (combine G A T) = groupedDegree G D A T.val.val.card :=
  have hcard : (combine G A T).val.card = A.val.val.card + T.val.val.card :=
    card_union_of_disjoint (parts_disjoint G A T)
  by simp only [packDegree, groupedDegree, hcard, combine_moved, combine_rises]

def matchingCount (A : Core G) (j : ℕ) : ℕ :=
  (univ.filter fun T : Residual G A ↦ T.val.val.card = j).card

lemma count_by_matching (A : Core G) (f : ℕ → ℚ) :
    (∑ T : Residual G A, f T.val.val.card) =
    ∑ j ∈ range (Fintype.card V + 1), (matchingCount G A j : ℚ) * f j :=
  have h : ∀ T ∈ (univ : Finset (Residual G A)),
      T.val.val.card ∈ range (Fintype.card V + 1) :=
    fun T _ ↦ mem_range.mpr <|
      have hm := moved_le G T.val
      have he := matching_moved G T
      by omega
  (sum_fiberwise_of_maps_to' (g := fun T : Residual G A ↦ T.val.val.card) h f).symm.trans
    (sum_congr rfl fun _ _ ↦ (sum_const _).trans (nsmul_eq_mul _ _))

/-- Sum over the directed non-swap family first, then multiply by the matching count. -/
def matchedTable (D : Orient G) (b : Degree) : ℚ :=
  ∑ A : Core G, ∑ j ∈ range (Fintype.card V + 1),
    (matchingCount G A j : ℚ) * (if groupedDegree G D A j = b then 1 else 0)

theorem packing_expansion (D : Orient G) : packTable G D = matchedTable G D :=
  letI : ∀ A : Core G, Fintype (Residual G A) := fun _ ↦ inferInstance
  funext fun b ↦
    let f := fun (A : Core G) (j : ℕ) ↦ if groupedDegree G D A j = b then (1 : ℚ) else 0
    let g := fun u : Σ A : Core G, Residual G A ↦ f u.1 u.2.val.val.card
    (Fintype.sum_equiv (partsEquiv G) g
      (fun P ↦ if packDegree G D P = b then (1 : ℚ) else 0)
      fun u ↦ congrArg (fun t ↦ if t = b then (1 : ℚ) else 0)
        (grouped_eq G D u.1 u.2).symm).symm.trans <|
    (Fintype.sum_sigma g).trans <|
    Finset.sum_congr rfl fun A _ ↦ count_by_matching G A (f A)


/-- Excess of a long-cycle family. -/
def excess (A : Core G) := ∑ c ∈ A.val.val, (c.support.card - 2)

lemma long_len (A : Core G) {c : Perm V} (hc : c ∈ A.val.val) :
    3 ≤ c.support.card :=
  have ht := (A.val.property.1 c hc).1.two_le_card_support
  have hn : c.support.card ≠ 2 := A.property c hc
  by omega

lemma moved_excess (A : Core G) :
    moved G A.val = excess G A + 2 * A.val.val.card :=
  have ht : ∀ c ∈ A.val.val, 2 ≤ c.support.card :=
    fun c hc ↦ (A.val.property.1 c hc).1.two_le_card_support
  have hs : (∑ c ∈ A.val.val, c.support.card) =
      ∑ c ∈ A.val.val, (c.support.card - 2 + 2) :=
    Finset.sum_congr rfl fun c hc ↦ (Nat.sub_add_cancel (ht c hc)).symm
  hs.trans <| by simp [excess, sum_add_distrib, mul_comm]

lemma excess_at (A : Core G) {c : Perm V} (hc : c ∈ A.val.val) :
    excess G A = (∑ d ∈ A.val.val.erase c, (d.support.card - 2)) +
      (c.support.card - 2) :=
  (sum_erase_add _ (fun d : Perm V ↦ d.support.card - 2) hc).symm

lemma shorter_if_another (A : Core G) {c d : Perm V}
    (hc : c ∈ A.val.val) (hd : d ∈ A.val.val) (hn : d ≠ c) :
    c.support.card < excess G A + 2 :=
  have h := Finset.single_le_sum (f := fun u : Perm V ↦ u.support.card - 2)
    (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨hn,hd⟩)
  have hl := long_len G A hd
  have he := excess_at G A hc
  by omega

/-- At the leading length there can be no second long cycle. -/
theorem leading_singleton (A : Core G) {c : Perm V} (hc : c ∈ A.val.val)
    (hm : c.support.card = excess G A + 2) : A.val.val = {c} :=
  Finset.ext fun _ ↦
    ⟨fun hd ↦ mem_singleton.mpr (Classical.byContradiction fun hne ↦
      (shorter_if_another G A hc hd hne).ne hm),
     fun hd ↦ (mem_singleton.mp hd).symm ▸ hc⟩


/-- Extract the layer from the two recorded exponents without any choice of ordering. -/
def rowExcess (n : ℕ) (b : Degree) : ℕ := n - b.2.1 - 2 * (b.1 - b.2.1)

theorem excess_of_row (D : Orient G) (A : Core G) {j : ℕ}
    (hj : matchingCount G A j ≠ 0) :
    rowExcess (Fintype.card V) (groupedDegree G D A j) = excess G A :=
  have hex := Finset.card_pos.mp (Nat.pos_of_ne_zero hj)
  hex.elim fun T ht ↦
    have hn := moved_le G (combine G A T)
    have hm := combine_moved G A T
    have hsize := (Finset.mem_filter.mp ht).2
    have hx := moved_excess G A
    by simp only [rowExcess, groupedDegree]; omega

theorem original_expansion (o : LinearOrder V) :
    original G o = matchedTable G (induce G o) :=
  (table_eq G o).trans (packing_expansion G (induce G o))

end P18
