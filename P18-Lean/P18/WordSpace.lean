import P18.MatchedRows

/-! # Products of a bounded number of graph rows -/

noncomputable section
open Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def wordRow : List Degree → Raw V
  | [] => mono ∅
  | b :: l => joinRow (matchedRow G b) (wordRow l)

def rawWords (k : ℕ) : Submodule ℚ (Raw V) :=
  Submodule.span ℚ {r | ∃ l : List Degree,
    l.length ≤ k ∧ (∀ b ∈ l, b ∈ box (Fintype.card V)) ∧ wordRow G l = r}

/-- Finite graph invariant. The words are over a box of (n+1)^3 letters. -/
def words (k : ℕ) : Submodule ℚ (Board G) := (rawWords G k).map (relations G).mkQ

def values (k : ℕ) : Submodule ℚ (Orient G → ℚ) := (rawWords G k).map (evaluate G)

lemma raw_mono {k l : ℕ} (h : k ≤ l) : rawWords G k ≤ rawWords G l :=
  Submodule.span_mono fun _ hm ↦ hm.elim fun w hw ↦
    ⟨w,hw.1.trans h,hw.2⟩

lemma values_mono {k l : ℕ} (h : k ≤ l) : values G k ≤ values G l :=
  Submodule.map_mono (raw_mono G h)

lemma value_one (k : ℕ) : (1 : Orient G → ℚ) ∈ values G k :=
  Submodule.mem_map.mpr ⟨mono ∅,Submodule.subset_span
    ⟨[],Nat.zero_le _,fun _ h ↦ (List.not_mem_nil h).elim,rfl⟩,
      (evaluate_mono G ∅).trans (test_empty G)⟩

lemma raw_step {k : ℕ} {b : Degree} (hb : b ∈ box (Fintype.card V)) :
    rawWords G k ≤ (rawWords G (k+1)).comap (joinRow (matchedRow G b)) :=
  Submodule.span_le.mpr fun _ hm ↦ hm.elim fun w hw ↦
    Submodule.mem_comap.mpr <| Submodule.subset_span
      ⟨b :: w,Nat.succ_le_succ hw.1,
        fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h.symm ▸ hb) (hw.2.1 a),
        congrArg (joinRow (matchedRow G b)) hw.2.2⟩

lemma value_step {k : ℕ} {b : Degree} (hb : b ∈ box (Fintype.card V))
    {f : Orient G → ℚ} (hf : f ∈ values G k) :
    f * (fun D ↦ packTable G D b) ∈ values G (k+1) :=
  (Submodule.mem_map.mp hf).elim fun x hx ↦
    Submodule.mem_map.mpr ⟨joinRow (matchedRow G b) x,
      Submodule.mem_comap.mp ((raw_step G hb) hx.1),
      (eval_joinRow G _ _).trans (congrArg₂ (· * ·) hx.2 (matched_eval G b))⟩

lemma value_affine {k : ℕ} {b : Degree} (hb : b ∈ box (Fintype.card V))
    {f : Orient G → ℚ} (hf : f ∈ values G k) (r s : ℚ) :
    (fun D ↦ s * (f D * packTable G D b - r * f D)) ∈ values G (k+1) :=
  (values G _).smul_mem s ((values G _).sub_mem (value_step G hb hf)
    ((values G _).smul_mem r ((values_mono G (Nat.le_succ _)) hf)))

lemma value_image (k : ℕ) : (words G k).map (interpret G) = values G k :=
  Submodule.ext fun _ ↦
    ⟨fun hz ↦ (Submodule.mem_map.mp hz).elim fun _ hy ↦
      (Submodule.mem_map.mp hy.1).elim fun x hx ↦
        Submodule.mem_map.mpr ⟨x,hx.1,(congrArg (interpret G) hx.2).trans hy.2⟩,
     fun hz ↦ (Submodule.mem_map.mp hz).elim fun x hx ↦
        Submodule.mem_map.mpr ⟨(relations G).mkQ x,Submodule.mem_map.mpr ⟨x,hx.1,rfl⟩,hx.2⟩⟩

lemma word_generated (l : List Degree) :
    evaluate G (wordRow G l) ∈ generated (packTable G) :=
  by
    induction l with
    | nil => rw [wordRow,evaluate_mono,test_empty]; exact (generated _).one_mem
    | cons b l ih =>
      rw [wordRow,eval_joinRow,matched_eval]
      exact (generated _).mul_mem ih (coord_mem _ b)

lemma value_le (k : ℕ) : values G k ≤ (generated (packTable G)).toSubmodule :=
  Submodule.map_le_iff_le_comap.mpr <| Submodule.span_le.mpr fun _ hr ↦
    hr.elim fun l hl ↦ Submodule.mem_comap.mpr (hl.2.2 ▸ word_generated G l)

end P18
