import P18.Separation

/-! # A local test without either an order count or a Tutte count

Within one block it is enough to recover all products of *two* signed coordinates.
Testing squares alone would require an additional rigidity argument. Pair products
select a single sign even when arbitrarily many coordinates vanish.
-/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18

lemma pairwise_sign {α : Type*} (p q : α → ℤ) :
    (∀ a b, p a * p b = q a * q b) ↔ (p = q ∨ p = -q) :=
  by
    constructor
    · intro h
      by_cases he : ∃ a, p a ≠ 0
      · obtain ⟨a,ha⟩ := he
        rcases mul_self_eq_mul_self_iff.mp (h a a) with hp|hp
        · left
          exact funext fun b ↦ mul_left_cancel₀ ha
            ((h a b).trans (congrArg (· * q b) hp.symm))
        · right
          exact funext fun b ↦ mul_left_cancel₀ ha
            ((h a b).trans (by simp only [Pi.neg_apply,hp,neg_mul,mul_neg,neg_neg]))
      · left
        exact funext fun a ↦ by
          have e := mul_self_eq_mul_self_iff.mp (h a a)
          have k : p a = 0 := Classical.byContradiction fun hn ↦ he ⟨a,hn⟩
          omega
    · rintro (h|h) a b
      · rw [h]
      · simp [h]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The signed sum of the local edge requests along a cycle, as a raw vector. -/
def signedRow (c : Perm V) : Raw V :=
  (2 : ℚ) • (∑ v ∈ c.support, mono {(v,c v)}) - (c.support.card : ℚ) • mono ∅

def blockRow (B : Block G) (c : Perm V) : Raw V :=
  if c.IsCycle ∧ allowed (graphB B) c then signedRow c else 0

def productRow (B : Block G) (c d : Perm V) : Raw V :=
  joinRow (blockRow B d) (blockRow B c)

omit [Fintype V] [DecidableEq V] in
lemma test_arc (D : Orient G) (u v : V) :
    test G {(u,v)} D = if D.val u v then 1 else 0 :=
  by simp [test,respects]

lemma signed_eval (D : Orient G) (c : Perm V) :
    evaluate G (signedRow c) D = (circulation D.val c : ℚ) :=
  by
    simp only [signedRow,map_sub,map_smul,map_sum,Pi.sub_apply,Pi.smul_apply,
      Finset.sum_apply,evaluate_mono,test_arc,test_empty,Pi.one_apply,smul_eq_mul,mul_one]
    simp [circulation,rises]

lemma block_eval (D : Orient G) (B : Block G) (c : Perm V) :
    evaluate G (blockRow B c) D = (profile (restriction D B) c : ℚ) :=
  by
    by_cases h : c.IsCycle ∧ allowed (graphB B) c
    · rw [blockRow,if_pos h, signed_eval, restrict_profile D B h.1 h.2]
    · simp [blockRow,h,profile]

lemma product_eval (D : Orient G) (B : Block G) (c d : Perm V) :
    evaluate G (productRow B c d) D =
      ((profile (restriction D B) c * profile (restriction D B) d : ℤ) : ℚ) :=
  by rw [productRow,eval_joinRow,Pi.mul_apply,block_eval,block_eval,Int.cast_mul]

lemma similar_iff_products (D E : Orient G) :
    similar D E ↔ ∀ B : Block G, ∀ c d : Perm V,
      evaluate G (productRow B c d) D = evaluate G (productRow B c d) E :=
  by
    simp only [product_eval,Int.cast_inj]
    exact ⟨fun h B ↦ (pairwise_sign _ _).mpr (h B),fun h B ↦ (pairwise_sign _ _).mp (h B)⟩

variable (G)

lemma visible_iff (r : Raw V) :
    (relations G).mkQ r ∈ visible G ↔
      ∀ D E : Orient G, packTable G D = packTable G E → evaluate G r D = evaluate G r E :=
  by
    constructor
    · intro h D E he
      have k := Submodule.mem_map_of_mem (f := interpret G) h
      rw [image_visible] at k
      exact eval_eq (packTable G) he (g := evaluate G r) k
    · intro h
      let f := packTable G
      let z := fun a : Set.range f ↦ evaluate G r a.property.choose
      have e : (fun D ↦ z (Set.rangeFactorization f D)) = evaluate G r :=
        funext fun D ↦ h _ _ (Set.rangeFactorization f D).property.choose_spec
      have k : interpret G ((relations G).mkQ r) ∈ (visible G).map (interpret G) := by
        rw [image_visible]
        exact (show evaluate G r ∈ generated f from e ▸ pull_mem f z)
      obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp k
      exact interpret_injective G he ▸ hx

/-- The local structural test uses only edge requests, cycles, products, and linear span. -/
def recoversProducts : Prop :=
  ∀ B : Block G, ∀ c d : Perm V, (relations G).mkQ (productRow B c d) ∈ visible G

/-- A second structural characterization, independent of an input value for the bound. -/
theorem attains_iff_products : attains G ↔ recoversProducts G :=
  (attains_iff_separates G).trans <|
    ⟨fun h B c d ↦ (visible_iff G _).mpr fun D E k ↦
      (similar_iff_products D E).mp (h D E k) B c d,
     fun h D E k ↦ (similar_iff_products D E).mpr fun B c d ↦
      (visible_iff G _).mp (h B c d) D E k⟩

theorem question84_products :
    (Set.range (eulerian G)).ncard = bound G ↔ recoversProducts G :=
  by rw [polynomial_count]; exact attains_iff_products G

end P18
