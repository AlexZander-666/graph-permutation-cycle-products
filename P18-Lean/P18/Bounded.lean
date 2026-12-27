import P18.WordSpace

/-!
# A finite length bound and two equivalent structural tests
The length is at most N(G) - 1, even if repeated lengths are present in many blocks.
No construction of the test uses vertex orders, realized classes or edge weights.
-/

noncomputable section
open Equiv Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma box_separator (a b : Set.range (packTable G)) (h : b ≠ a) :
    ∃ i ∈ box (Fintype.card V), a.val i ≠ b.val i :=
  (Function.ne_iff.mp (show a.val ≠ b.val from fun e ↦ h (Subtype.ext e.symm))).elim
    fun i hi ↦ ⟨i,Classical.byContradiction (fun hn ↦ hi <|
      (congrFun a.property.choose_spec i).symm.trans <| (table_outside G _ hn).trans <|
      (table_outside G _ hn).symm.trans (congrFun b.property.choose_spec i)),hi⟩

lemma partial_peak (a : Set.range (packTable G)) (T : Finset (Set.range (packTable G)))
    (hn : a ∉ T) :
    ∃ f ∈ values G T.card, (∀ D, packTable G D = a.val → f D = 1) ∧
      ∀ b ∈ T, ∀ D, packTable G D = b.val → f D = 0 :=
  by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,value_one G _,fun _ _ ↦ rfl,fun b hb ↦ (notMem_empty b hb).elim⟩
    | @insert b T hb ih =>
      obtain ⟨f,hf,h1,h0⟩ := ih (fun k ↦ hn (mem_insert_of_mem k))
      have hne : b ≠ a := fun e ↦ hn (e ▸ mem_insert_self b T)
      obtain ⟨i,hi,he⟩ := box_separator G a b hne
      rw [card_insert_of_notMem hb]
      refine ⟨_,value_affine G hi hf (b.val i) (a.val i - b.val i)⁻¹, ?_, ?_⟩
      · intro D hd
        simp only [h1 D hd,hd,one_mul,mul_one,inv_mul_cancel₀ (sub_ne_zero.mpr he)]
      · intro c hc D hd
        rcases mem_insert.mp hc with rfl|hc
        · simp [hd,mul_comm]
        · simp [h0 _ hc D hd]

lemma peak_bounded (a : Set.range (packTable G)) :
    (fun D ↦ if Set.rangeFactorization (packTable G) D = a then (1 : ℚ) else 0) ∈
      values G (bound G - 1) :=
  by
    let _ := Fintype.ofFinite (Set.range (packTable G))
    let T := univ.erase a
    obtain ⟨f,hf,h1,h0⟩ := partial_peak G a T (notMem_erase _ _)
    have hsize : T.card ≤ bound G - 1 := by
      have h := upper_bound G
      rw [polynomial_count,← table_card,Nat.card_eq_fintype_card] at h
      rw [show T = univ.erase a from rfl,card_erase_of_mem (mem_univ _),card_univ]
      exact Nat.sub_le_sub_right h 1
    have he : f = fun D ↦ if Set.rangeFactorization (packTable G) D = a then (1 : ℚ) else 0 :=
      funext fun D ↦ by
        split
        · next h => exact h1 D (congrArg Subtype.val h)
        · next h => exact h0 _ (mem_erase.mpr ⟨h,mem_univ _⟩) D rfl
    exact he ▸ values_mono G hsize hf

lemma value_full :
    values G (bound G - 1) = (generated (packTable G)).toSubmodule :=
  by
    refine le_antisymm (value_le G _) ?_
    intro f hf
    let _ := Fintype.ofFinite (Set.range (packTable G))
    let z := fun a : Set.range (packTable G) ↦ f a.property.choose
    let piece := fun a : Set.range (packTable G) ↦ z a •
      (fun D ↦ if Set.rangeFactorization (packTable G) D = a then (1 : ℚ) else 0)
    have hp : (∑ a, piece a) ∈ values G (bound G - 1) :=
      (values G _).sum_mem fun a _ ↦ (values G _).smul_mem _ (peak_bounded G a)
    have he : (∑ a, piece a) = f :=
      funext fun D ↦ by
        rw [Finset.sum_apply]
        simp only [piece,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
          mem_univ, if_true]
        exact eval_eq (packTable G) (Set.rangeFactorization (packTable G) D).property.choose_spec hf
    exact he ▸ hp

theorem words_full : words G (bound G - 1) = visible G :=
  Submodule.map_injective_of_injective (interpret_injective G) <|
    (value_image G _).trans ((value_full G).trans (image_visible G).symm)

/-- The test is a finite set of linear membership queries, including c = d. -/
def fullRecovery : Prop :=
  ∀ B : Block G, ∀ c d : Perm V,
    (relations G).mkQ (productRow B c d) ∈ words G (bound G - 1)

/-- Main theorem in the literal polynomial formulation. -/
theorem full_recovery_iff :
    (Set.range (eulerian G)).ncard = bound G ↔ fullRecovery G :=
  by rw [fullRecovery,words_full]; exact question84_products G

/-- The same finite calculation gives the exact count, whether or not it is maximal. -/
theorem bounded_count :
    (Set.range (eulerian G)).ncard = Module.finrank ℚ (words G (bound G - 1)) :=
  by rw [words_full]; exact eulerian_rank G

end P18
