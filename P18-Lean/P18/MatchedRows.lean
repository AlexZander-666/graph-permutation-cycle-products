import P18.Products

/-!
# The actual rows used by finite elimination
Only the long directed cycles require edge requests. Each weight is the number
of matchings on the complement of their joint support, including the empty matching.
-/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def box (n : ℕ) : Finset Degree := range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)

lemma rises_le (D : V → V → Prop) (c : Perm V) : rises D c ≤ c.support.card :=
  (Finset.sum_le_sum (f := fun v ↦ if D v (c v) then 1 else 0)
    (g := fun _ ↦ (1 : ℕ)) (s := c.support) fun _ _ ↦ by split <;> omega).trans
    (Finset.card_eq_sum_ones _).symm.le

lemma pack_degree_box (D : Orient G) (P : Pack G) :
    packDegree G D P ∈ box (Fintype.card V) :=
  have hm := moved_le G P
  have hc : P.val.card ≤ moved G P :=
    (Finset.card_eq_sum_ones _).le.trans <| Finset.sum_le_sum fun c h ↦
      Nat.le_trans (by decide : 1 ≤ 2) (P.property.1 c h).1.two_le_card_support
  have hr : packRises G D P ≤ moved G P :=
    Finset.sum_le_sum fun _ _ ↦ rises_le _ _
  by simp only [box,mem_product,mem_range,packDegree]; omega

lemma table_outside (D : Orient G) {b : Degree} (h : b ∉ box (Fintype.card V)) :
    packTable G D b = 0 :=
  Finset.sum_eq_zero fun P _ ↦ if_neg (fun e : packDegree G D P = b ↦ h (e ▸ pack_degree_box G D P))

def longRow (A : Core G) (j : ℕ) (b : Degree) : Raw V :=
  let f := Fintype.card V - (moved G A.val + 2*j)
  if f + (A.val.val.card + j) = b.1 ∧ f = b.2.1 ∧ j ≤ b.2.2 then
    mask (requests G A.val) (b.2.2-j)
  else 0

lemma long_eval (D : Orient G) (A : Core G) (j : ℕ) (b : Degree) :
    evaluate G (longRow G A j b) D =
      if groupedDegree G D A j = b then (1 : ℚ) else 0 :=
  by
    have hm := mask_value G D (requests G A.val) (b.2.2-j) fun _ ↦ requests_edges G A.val
    rw [requests_rise] at hm
    simp only [longRow,groupedDegree,Prod.ext_iff]
    split
    · rw [hm]
      split <;> split <;> first | rfl | omega
    · rw [map_zero, Pi.zero_apply]
      split <;> first | rfl | omega

def weightRow (A : Core G) (j : ℕ) (b : Degree) : Raw V :=
  (matchingCount G A j : ℚ) • longRow G A j b

def matchedRow (b : Degree) : Raw V :=
  ∑ A : Core G, ∑ j ∈ range (Fintype.card V + 1), weightRow G A j b

lemma matched_eval (b : Degree) :
    evaluate G (matchedRow G b) = fun D ↦ packTable G D b :=
  funext fun D ↦ by
    rw [packing_expansion]
    simp only [matchedRow, weightRow,map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, long_eval, matchedTable]

theorem matched_equals_incidence (b : Degree) :
    (relations G).mkQ (matchedRow G b) = (relations G).mkQ (incidenceRow G b) :=
  interpret_injective G ((matched_eval G b).trans (row_value G b).symm)

lemma weight_layer (A : Core G) (j : ℕ) (b : Degree)
    (h : weightRow G A j b ≠ 0) :
    rowExcess (Fintype.card V) b = excess G A ∧ b.1 - b.2.1 = A.val.val.card + j :=
  by
    have hj : matchingCount G A j ≠ 0 := fun e ↦ h (by simp [weightRow,e])
    obtain ⟨T,ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hj)
    have hn := moved_le G (combine G A T)
    have hm := combine_moved G A T
    have hsize := (Finset.mem_filter.mp ht).2
    have hx := moved_excess G A
    simp only [weightRow,longRow] at h
    split at h
    · simp only [rowExcess]; omega
    · exact (h (smul_zero _)).elim

theorem split_length (A : Core G) (j : ℕ) (b : Degree) (h : weightRow G A j b ≠ 0)
    {c : Perm V} (hc : c ∈ A.val.val) :
    (c.support.card = rowExcess (Fintype.card V) b + 2 ∧ A.val.val = {c} ∧
      j + 1 = b.1 - b.2.1) ∨ c.support.card < rowExcess (Fintype.card V) b + 2 :=
  by
    obtain ⟨he,hb⟩ := weight_layer G A j b h
    have ha := excess_at G A hc
    have hl := long_len G A hc
    rw [he]
    by_cases hm : c.support.card = excess G A + 2
    · have k := leading_singleton G A hc hm
      rw [k,card_singleton] at hb
      exact Or.inl ⟨hm,k,by omega⟩
    · exact Or.inr (by omega)

end P18
