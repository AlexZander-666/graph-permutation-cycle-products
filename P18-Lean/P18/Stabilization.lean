import P18.Disconnected
import P18.Matchings

/-! # Termination without precomputing any Tutte value -/

noncomputable section
open Equiv Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma words_mono {k l : ℕ} (h : k ≤ l) : words G k ≤ words G l :=
  Submodule.map_mono (raw_mono G h)

lemma words_le (k : ℕ) : words G k ≤ visible G :=
  fun _ hz ↦ by
    have hi := Submodule.mem_map_of_mem (f := interpret G) hz
    rw [value_image] at hi
    have ht := value_le G k hi
    rw [← image_visible] at ht
    obtain ⟨x,hx,h⟩ := Submodule.mem_map.mp ht
    exact interpret_injective G h ▸ hx

/-- Starting at span of 1, stop as soon as adjoining one more factor no longer
increases the span. This criterion is stated on the local graph quotient. -/
def stable (k : ℕ) := words G k = words G (k+1)

lemma stable_by_bound : stable G (N G - 1) :=
  have he : words G (N G - 1) = visible G := by rw [← bound_eq_N,words_full]
  le_antisymm (words_mono G (Nat.le_succ _)) ((words_le G _).trans he.ge)

lemma stable_value {k : ℕ} (h : stable G k) : values G k = values G (k+1) :=
  (value_image G k).symm.trans <|
    (congrArg (Submodule.map (interpret G)) h).trans (value_image G (k+1))

lemma stable_word {k : ℕ} (h : stable G k) (l : List Degree)
    (hl : ∀ b ∈ l, b ∈ box (Fintype.card V)) :
    evaluate G (wordRow G l) ∈ values G k :=
  by
    induction l with
    | nil => rw [wordRow,evaluate_mono,test_empty]; exact value_one G k
    | cons b l ih =>
      have hp := ih (fun _ hm ↦ hl _ (List.mem_cons_of_mem b hm))
      have hb := hl b List.mem_cons_self
      rw [wordRow,eval_joinRow,matched_eval,stable_value G h]
      exact value_step G hb hp

theorem stable_full {k : ℕ} (h : stable G k) : words G k = visible G :=
  by
    apply Submodule.map_injective_of_injective (interpret_injective G)
    rw [value_image,image_visible]
    refine le_antisymm (value_le G _) ?_
    rw [← value_full]
    exact Submodule.map_le_iff_le_comap.mpr <| Submodule.span_le.mpr fun _ hx ↦
      hx.elim fun l hl ↦ Submodule.mem_comap.mpr (hl.2.2 ▸ stable_word G h l hl.2.1)

theorem stable_count {k : ℕ} (h : stable G k) :
    (Set.range (polyNat G)).ncard = Module.finrank ℚ (words G k) :=
  by rw [stable_full G h,natural_count]; exact eulerian_rank G

/-- A test with no Tutte number, polynomial, or order enumeration in its input. -/
def recoverAt (k : ℕ) : Prop :=
  ∀ B : Block G, ∀ c d : Perm V, genuine G B c → genuine G B d →
    (relations G).mkQ (productRow B c d) ∈ words G k

theorem test_when_stable {k : ℕ} (h : stable G k) :
    (Set.range (polyNat G)).ncard = N G ↔ recoverAt G k :=
  by
    rw [question84_natural,recoverAt,stable_full G h,stable_full G (stable_by_bound G)]

/-- Positive certificates are valid before stabilization as well. -/
theorem early_recovery {k : ℕ} (h : recoverAt G k) :
    (Set.range (polyNat G)).ncard = N G :=
  (question84_natural G).mpr fun B c d hc hd ↦
    (stable_full G (stable_by_bound G)).symm ▸ words_le G k (h B c d hc hd)

end P18
