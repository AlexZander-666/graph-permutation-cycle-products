import P18.Demand

/-!
# Incidence rows from local choices along directed cycle families
No full edge orientation occurs in the construction of the rows.
-/

noncomputable section
open Finset Equiv Equiv.Perm
open scoped Classical

namespace P18

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def arcs (c : Perm V) : Demand V := c.support.image fun x ↦ (x,c x)

def requests (P : Pack G) : Demand V := P.val.biUnion arcs

lemma mem_arcs {c : Perm V} {e : V × V} :
    e ∈ arcs c ↔ e.1 ∈ c.support ∧ c e.1 = e.2 :=
  ⟨fun h ↦ (mem_image.mp h).elim fun _ hp ↦ hp.2 ▸ ⟨hp.1, rfl⟩,
   fun h ↦ mem_image.mpr ⟨e.1,h.1, Prod.ext rfl h.2⟩⟩

lemma requests_edges (P : Pack G) {e : V × V} (he : e ∈ requests G P) :
    G.Adj e.1 e.2 :=
  (mem_biUnion.mp he).elim fun c h ↦
    have ha := mem_arcs.mp h.2
    ha.2 ▸ (allowed_iff G c).mp (P.property.1 c h.1).2 e.1 ha.1

lemma arcs_disjoint (P : Pack G) :
    (P.val : Set (Perm V)).PairwiseDisjoint arcs :=
  fun _ hi _ hj hne ↦ Finset.disjoint_left.mpr fun _ he he' ↦
    Finset.disjoint_left.mp (P.property.2 hi hj hne).disjoint_support
      (mem_arcs.mp he).1 (mem_arcs.mp he').1

def positive (D : Orient G) (S : Demand V) := S.filter fun e ↦ D.val e.1 e.2

lemma arcs_rise (D : Orient G) (c : Perm V) :
    (positive G D (arcs c)).card = rises D.val c :=
  by simp only [positive, arcs, filter_image, card_image_of_injective _
    (show Function.Injective (fun x ↦ (x,c x)) from fun _ _ h ↦ congrArg Prod.fst h),
    card_filter, rises]

lemma requests_rise (D : Orient G) (P : Pack G) :
    (positive G D (requests G P)).card = packRises G D P :=
  let p := fun e : V × V ↦ D.val e.1 e.2
  have hd : (P.val : Set (Perm V)).PairwiseDisjoint (fun c ↦ (arcs c).filter p) :=
    fun _ hi _ hj h ↦ (arcs_disjoint G P hi hj h).mono (filter_subset _ _) (filter_subset _ _)
  (congrArg Finset.card (filter_biUnion P.val arcs p)).trans <|
    (card_biUnion hd).trans <| Finset.sum_congr rfl fun c _ ↦ arcs_rise G D c


def demandFor (S F : Demand V) : Demand V := F ∪ (S \ F).image Prod.swap

omit [Fintype V] in
lemma demanded_exactly (D : Orient G) (S F : Demand V) (hf : F ⊆ S)
    (ha : ∀ e ∈ S, G.Adj e.1 e.2) :
    respects G (demandFor S F) D ↔ F = positive G D S :=
  ⟨fun h ↦ Finset.ext fun e ↦
      ⟨fun he ↦ mem_filter.mpr ⟨hf he, h e (mem_union_left _ he)⟩,
       fun he ↦
         have hp := mem_filter.mp he
         Classical.byContradiction fun hn ↦ D.property.1.asymmetric e.1 e.2 hp.2
           (h e.swap (mem_union_right _ (mem_image.mpr ⟨e,mem_sdiff.mpr ⟨hp.1,hn⟩,rfl⟩)))⟩,
   fun h e he ↦ (mem_union.mp he).elim
      (fun hp ↦ (mem_filter.mp (show e ∈ positive G D S from h ▸ hp)).2)
      fun hn ↦ (mem_image.mp hn).elim fun d hd ↦
        have hs := mem_sdiff.mp hd.1
        have hr : D.val d.2 d.1 := ((D.property.2 _ _).mp (ha d hs.1)).resolve_left
          fun hpos ↦ hs.2 (h.symm ▸ (show d ∈ positive G D S from mem_filter.mpr ⟨hs.1,hpos⟩))
        hd.2 ▸ hr⟩

def mask (S : Demand V) (a : ℕ) : Raw V :=
  ∑ F ∈ powersetCard a S, mono (demandFor S F)

omit [Fintype V] in
lemma mask_value (D : Orient G) (S : Demand V) (a : ℕ)
    (ha : ∀ e ∈ S, G.Adj e.1 e.2) :
    evaluate G (mask S a) D = if (positive G D S).card = a then 1 else 0 :=
  have hsum : (∑ F ∈ powersetCard a S, test G (demandFor S F) D) =
      ∑ F ∈ powersetCard a S, if F = positive G D S then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun F hF ↦
      ite_congr (propext (demanded_exactly G D S F (mem_powersetCard.mp hF).1 ha))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hp : positive G D S ⊆ S := filter_subset _ _
  by simpa [mask, map_sum, sum_apply, evaluate_mono, mem_powersetCard, hp] using hsum


def oneRow (b : Degree) (P : Pack G) : Raw V :=
  let f := Fintype.card V - moved G P
  if f + P.val.card = b.1 ∧ f = b.2.1 then mask (requests G P) b.2.2 else 0

lemma oneRow_value (D : Orient G) (b : Degree) (P : Pack G) :
    evaluate G (oneRow G b P) D = if packDegree G D P = b then 1 else 0 :=
  have h := mask_value G D (requests G P) b.2.2 fun _ ↦ requests_edges G P
  by simp [oneRow, packDegree, apply_ite (evaluate G), h, requests_rise,
    Prod.ext_iff, ite_apply, ite_and]

/-- Symbolic packing row. Its coefficients are formed solely from local requests. -/
def incidenceRow (b : Degree) : Raw V := ∑ P : Pack G, oneRow G b P

theorem row_value (b : Degree) :
    evaluate G (incidenceRow G b) = (fun D ↦ packTable G D b) :=
  funext fun D ↦ by simp only [incidenceRow, map_sum, sum_apply, oneRow_value, packTable]

end P18

