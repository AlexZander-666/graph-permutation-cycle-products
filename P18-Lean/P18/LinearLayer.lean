import P18.Correction

/-! # Leading matching columns and the exact residual equation -/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def lead (D : Orient G) (b : Degree) : ℚ :=
  ∑ A : Core G, if A.val.val.card = 1 then
    (∑ j ∈ range (Fintype.card V + 1), contribution D A j b) else 0

lemma table_split (D : Orient G) (b : Degree) :
    packTable G D b = lead D b + correction D b :=
  by
    rw [packing_expansion,lead,correction,← Finset.sum_add_distrib]
    exact sum_congr rfl fun A _ ↦ by split <;> simp only [contribution,zero_add,add_zero]

/-- The original exponents for m + 2j moved points, 1 + j nontrivial cycles,
and j + a excedances. -/
def cell (n m j a : ℕ) : Degree :=
  let f := n - (m + 2*j)
  (f + (1+j),f,j+a)

lemma cell_layer {n m j a : ℕ} (hm : 3 ≤ m) (hn : m + 2*j ≤ n) :
    rowExcess n (cell n m j a) + 2 = m :=
  by simp only [rowExcess,cell]; omega

lemma match_fits (A : Core G) {i : ℕ} (h : matchingCount G A i ≠ 0) :
    moved G A.val + 2*i ≤ Fintype.card V :=
  (card_pos.mp (Nat.pos_of_ne_zero h)).elim fun T ht ↦
    have hn := moved_le G (combine G A T)
    have hm := combine_moved G A T
    have hs := (mem_filter.mp ht).2
    by omega

lemma cell_single (D : Orient G) (A : Core G) (hs : A.val.val.card = 1)
    {m i j a : ℕ} (hn : m + 2*j ≤ Fintype.card V) (hi : matchingCount G A i ≠ 0) :
    groupedDegree G D A i = cell (Fintype.card V) m j a ↔
      i = j ∧ moved G A.val = m ∧ packRises G D A.val = a :=
  have h := match_fits A hi
  by simp only [groupedDegree,cell,Prod.ext_iff]; omega

def oneColumn (D : Orient G) (A : Core G) (m j a : ℕ) : ℚ :=
  if moved G A.val = m ∧ packRises G D A.val = a then (matchingCount G A j : ℚ) else 0

lemma sum_column (D : Orient G) (A : Core G) (hs : A.val.val.card = 1)
    {m j a : ℕ} (hn : m + 2*j ≤ Fintype.card V) :
    (∑ i ∈ range (Fintype.card V + 1), contribution D A i (cell (Fintype.card V) m j a))
       = oneColumn D A m j a :=
  by
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · by_cases h : matchingCount G A j = 0
      · simp [contribution,oneColumn,h]
      · simp only [contribution,cell_single D A hs hn h, true_and,oneColumn,mul_ite,mul_one,mul_zero]
    · intro i _ hij
      by_cases h : matchingCount G A i = 0
      · simp [contribution,h]
      · simp [contribution,cell_single D A hs hn h,hij]

/-- Directed columns: both opposite cycles are retained, even if their exponents coincide. -/
def linearPart (D : Orient G) (m j a : ℕ) : ℚ :=
  ∑ A : Core G, if A.val.val.card = 1 then oneColumn D A m j a else 0

lemma lead_linear (D : Orient G) {m j a : ℕ} (hn : m + 2*j ≤ Fintype.card V) :
    lead D (cell (Fintype.card V) m j a) = linearPart D m j a :=
  sum_congr rfl fun A _ ↦ by
    by_cases h : A.val.val.card = 1
    · rw [if_pos h,if_pos h]; exact sum_column D A h hn
    · rw [if_neg h,if_neg h]

theorem row_balance (D E : Orient G) (b : Degree) :
    packTable G D b = packTable G E b ↔
      lead D b - lead E b = correction E b - correction D b :=
  by rw [table_split,table_split,sub_eq_sub_iff_add_eq_add,add_comm (correction E b)]

theorem cell_balance (D E : Orient G) {m j a : ℕ} (hn : m + 2*j ≤ Fintype.card V) :
    let b := cell (Fintype.card V) m j a
    packTable G D b = packTable G E b ↔
      linearPart D m j a - linearPart E m j a = correction E b - correction D b :=
  by dsimp only; rw [row_balance,lead_linear D hn,lead_linear E hn]

theorem first_balance (D E : Orient G) {m j a : ℕ} (hm : 3 ≤ m)
    (hn : m + 2*j ≤ Fintype.card V) (h : earlierAgree D E m) :
    let b := cell (Fintype.card V) m j a
    packTable G D b = packTable G E b ↔ linearPart D m j a = linearPart E m j a :=
  by
    dsimp only
    have e := cell_balance D E (a := a) hn
    dsimp only at e
    rw [e,correction_agree D E _ (by rw [cell_layer hm hn]; exact h),
      sub_self,sub_eq_zero]

/-- All rows, with no presumption that the last nonzero layer is itself a cycle length. -/
theorem full_balance_iff (G : SimpleGraph V) :
    (Set.range (eulerian G)).ncard = bound G ↔
      ∀ D E : Orient G, (∀ b ∈ box (Fintype.card V),
        lead D b - lead E b = correction E b - correction D b) → similar D E :=
  by
    rw [polynomial_count]
    exact (attains_iff_separates G).trans
      ⟨fun h D E k ↦ h D E <| funext fun b ↦
        if hb : b ∈ box (Fintype.card V) then (row_balance D E b).mpr (k b hb)
        else (table_outside G D hb).trans (table_outside G E hb).symm,
       fun h D E k ↦ h D E fun b _ ↦ (row_balance D E b).mp (congrFun k b)⟩

end P18
