import P18.Blocks
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear elimination on partial directions
The raw vector space and the relations will use just sets of ordered pairs.
The orientation domain enters their correctness proof, not the rank test.
-/

noncomputable section
open Finset
open scoped Classical

namespace P18

abbrev Demand (V : Type*) := Finset (V × V)
abbrev Raw (V : Type*) := Demand V →₀ ℚ

variable {V : Type*} (G : SimpleGraph V)

def respects (S : Demand V) (D : Orient G) : Prop := ∀ e ∈ S, D.val e.1 e.2

def admissible (S : Demand V) : Prop :=
  WellFounded (fun u v ↦ (u,v) ∈ S) ∧ ∀ e ∈ S, G.Adj e.1 e.2

lemma admissible_of_respects {S : Demand V} {D : Orient G} (h : respects G S D) :
    admissible G S :=
  ⟨D.property.1.mono fun u v he ↦ h (u,v) he,
    fun e he ↦ (D.property.2 _ _).mpr (Or.inl (h e he))⟩

def mono (S : Demand V) : Raw V := Finsupp.single S 1

def test (S : Demand V) (D : Orient G) : ℚ := if respects G S D then 1 else 0

def evaluate : Raw V →ₗ[ℚ] (Orient G → ℚ) :=
  Finsupp.linearCombination ℚ (test G)

lemma evaluate_mono (S : Demand V) : evaluate G (mono S) = test G S :=
  (Finsupp.linearCombination_single ℚ (v := test G) 1 S).trans (one_smul _ _)

lemma test_invalid {S : Demand V} (h : ¬admissible G S) : test G S = 0 :=
  funext fun _ ↦ if_neg (fun hx ↦ h (admissible_of_respects G hx))

lemma test_empty : test G ∅ = 1 :=
  funext fun _ ↦ if_pos fun e h ↦ absurd h (Finset.notMem_empty e)

variable [DecidableEq V]

omit [DecidableEq V] in
lemma respects_iff {S : Demand V} (D : Orient G) :
    respects G S D ↔ ∀ u v, (u,v) ∈ S → D.val u v :=
  ⟨fun h u v ↦ h (u,v), fun h e ↦ h e.1 e.2⟩

lemma test_mul (S T : Demand V) : test G (S ∪ T) = test G S * test G T :=
  funext fun D ↦
    have h : respects G (S ∪ T) D ↔ respects G S D ∧ respects G T D :=
      ⟨fun h ↦ ⟨fun e he ↦ h e (mem_union_left _ he),
        fun e he ↦ h e (mem_union_right _ he)⟩,
       fun h e he ↦ (mem_union.mp he).elim (h.1 e) (h.2 e)⟩
    by by_cases hs : respects G S D <;> simp [test, h, hs]

lemma respects_insert (S : Demand V) (D : Orient G) (e : V × V) :
    respects G (insert e S) D ↔ D.val e.1 e.2 ∧ respects G S D :=
  ⟨fun h ↦ ⟨h e (mem_insert_self e S), fun a ha ↦ h a (mem_insert_of_mem ha)⟩,
    fun h a ha ↦ (mem_insert.mp ha).elim (fun he ↦ he.symm ▸ h.1) (h.2 a)⟩

lemma test_split (S : Demand V) {u v : V} (h : G.Adj u v) :
    test G S = test G (insert (u,v) S) + test G (insert (v,u) S) :=
  funext fun D ↦
    ((D.property.2 u v).mp h).elim
      (fun huv ↦ by simp [test, respects_insert, huv, D.property.1.asymmetric u v huv])
      (fun hvu ↦ by simp [test, respects_insert, hvu, D.property.1.asymmetric v u hvu])


/-- The first kind of row is forbidden. The second chooses the direction of an edge. -/
inductive LocalRow : Raw V → Prop
  | forbidden (S : Demand V) (h : ¬admissible G S) : LocalRow (mono S)
  | split (S : Demand V) (u v : V) (h : G.Adj u v) :
      LocalRow (mono S - (mono (insert (u,v) S) + mono (insert (v,u) S)))

def relations : Submodule ℚ (Raw V) := Submodule.span ℚ {w | LocalRow G w}

lemma local_vanishes {w : Raw V} (h : LocalRow G w) : evaluate G w = 0 :=
  match h with
  | .forbidden _ he => (evaluate_mono G _).trans (test_invalid G he)
  | .split S _ _ he => by simp only [map_sub, map_add, evaluate_mono, ← test_split G S he,
      sub_self]

lemma relations_le : relations G ≤ LinearMap.ker (evaluate G) :=
  Submodule.span_le.mpr fun _ hw ↦ LinearMap.mem_ker.mpr (local_vanishes G hw)

abbrev Board := Raw V ⧸ relations G

def slot (S : Demand V) : Board G := (relations G).mkQ (mono S)

lemma slot_zero {S : Demand V} (hs : ¬admissible G S) : slot G S = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.mpr
    (Submodule.subset_span (show LocalRow G (mono S) from .forbidden S hs))

lemma slot_split (S : Demand V) {u v : V} (h : G.Adj u v) :
    slot G S = slot G (insert (u,v) S) + slot G (insert (v,u) S) :=
  have he : (relations G).mkQ (mono S) =
      (relations G).mkQ (mono (insert (u,v) S) + mono (insert (v,u) S)) :=
    (Submodule.Quotient.eq _).mpr (Submodule.subset_span
      (show LocalRow G _ from LocalRow.split S u v h))
  he.trans (map_add _ _ _)


variable [Fintype V]

def full (D : Orient G) : Demand V := univ.filter fun e ↦ D.val e.1 e.2

omit [DecidableEq V] in
lemma mem_full {e : V × V} {D : Orient G} : e ∈ full G D ↔ D.val e.1 e.2 :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [DecidableEq V] in
lemma respects_full (D E : Orient G) : respects G (full G D) E ↔ D = E :=
  ⟨fun h ↦ Subtype.ext <| funext fun u ↦ funext fun v ↦ propext <|
    have imp : ∀ a b, D.val a b → E.val a b :=
      fun a b hab ↦ h (a,b) ((mem_full G).mpr hab)
    ⟨imp u v, fun he ↦ ((D.property.2 u v).mp
      ((E.property.2 u v).mpr (Or.inl he))).resolve_right
      (fun hv ↦ E.property.1.asymmetric u v he (imp v u hv))⟩,
    fun h _ he ↦ h ▸ (mem_full G).mp he⟩

omit [DecidableEq V] in
lemma completion {S : Demand V} (hs : admissible G S)
    (hc : ¬∃ u v, G.Adj u v ∧ (u,v) ∉ S ∧ (v,u) ∉ S) : ∃ D, S = full G D :=
  let D : Orient G := ⟨fun u v ↦ (u,v) ∈ S, hs.1, fun u v ↦
    ⟨fun h ↦ or_iff_not_imp_left.mpr fun h₁ ↦
        Classical.byContradiction fun h₂ ↦ hc ⟨u,v,h,h₁,h₂⟩,
      fun h ↦ h.elim (hs.2 (u,v)) fun hk ↦ (hs.2 (v,u) hk).symm⟩⟩
  ⟨D, Finset.ext fun e ↦ (mem_full G (e := e) (D := D)).symm⟩

def interpret : Board G →ₗ[ℚ] (Orient G → ℚ) :=
  (relations G).liftQ (evaluate G) (relations_le G)

omit [Fintype V] in
lemma interpret_slot (S : Demand V) : interpret G (slot G S) = test G S :=
  evaluate_mono G S


/-- Reassemble a function on the allowed complete directions. -/
def recompose : (Orient G → ℚ) →ₗ[ℚ] Board G :=
  letI : Fintype (Orient G) := Fintype.ofFinite _
  ∑ D : Orient G, (LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) D).smulRight (slot G (full G D))

lemma recompose_full (D : Orient G) :
    recompose G (test G (full G D)) = slot G (full G D) :=
  by simp [recompose, LinearMap.sum_apply, test, respects_full]

lemma recompose_test (S : Demand V) : recompose G (test G S) = slot G S :=
  Finset.strongDownwardInductionOn
    (p := fun T ↦ recompose G (test G T) = slot G T)
    S (fun T ih _ ↦
      if h : admissible G T then
        if hm : ∃ u v, G.Adj u v ∧ (u,v) ∉ T ∧ (v,u) ∉ T then
          hm.elim fun _ hu ↦ hu.elim fun _ hv ↦
            (congrArg (recompose G) (test_split G T hv.1)).trans <|
            (map_add _ _ _).trans <|
            (congrArg₂ (· + ·)
              (ih (card_le_univ _) (ssubset_insert hv.2.1))
              (ih (card_le_univ _) (ssubset_insert hv.2.2))).trans
                (slot_split G T hv.1).symm
        else (completion G h hm).elim fun D hd ↦ hd.symm ▸ recompose_full G D
      else (congrArg (recompose G) (test_invalid G h)).trans <|
        (map_zero _).trans (slot_zero G h).symm)
    (card_le_univ _)


omit [Fintype V] [DecidableEq V] in
lemma raw_ext {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {f g : Raw V →ₗ[ℚ] M} (h : ∀ S, f (mono S) = g (mono S)) : f = g :=
  Finsupp.lhom_ext fun S r ↦
    have hs : r • mono S = Finsupp.single S r := by simp [mono]
    calc
      f (Finsupp.single S r) = f (r • mono S) := congrArg f hs.symm
      _ = g (r • mono S) := by simp only [map_smul, h]
      _ = g (Finsupp.single S r) := congrArg g hs

/-- No further linear identities are needed beyond the local relation rows. -/
theorem interpret_injective : Function.Injective (interpret G) :=
  have heq : (recompose G).comp (evaluate G) = (relations G).mkQ :=
    raw_ext fun S ↦ (congrArg (recompose G) (evaluate_mono G S)).trans (recompose_test G S)
  have left : Function.LeftInverse (recompose G) (interpret G) :=
    fun x ↦ Submodule.Quotient.induction_on _ x fun y ↦ LinearMap.congr_fun heq y
  left.injective

theorem ker_evaluate : LinearMap.ker (evaluate G) = relations G :=
  le_antisymm (fun x hx ↦
    have he : interpret G ((relations G).mkQ x) = 0 := LinearMap.mem_ker.mp hx
    (Submodule.Quotient.mk_eq_zero _).mp
      (interpret_injective G (he.trans (map_zero _).symm))) (relations_le G)

end P18

