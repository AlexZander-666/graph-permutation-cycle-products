import P18.Literal

/-! # Boundary conventions and the reduction to long cycles only -/

noncomputable section
open Equiv Equiv.Perm Finset MvPolynomial
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma edgeless_polynomial (h : ∀ u v, ¬G.Adj u v) (o : LinearOrder V) :
    eulerian G o = monomial (exponents (Fintype.card V,Fintype.card V,0)) 1 :=
  by
    let s : Supported G := ⟨1,fun _ ↦ Or.inl rfl⟩
    have he : ∀ p : Supported G, p = s := fun p ↦
      Subtype.ext (Equiv.ext fun v ↦ (p.property v).resolve_right (h v _))
    have hu : (univ : Finset (Supported G)) = {s} :=
      eq_singleton_iff_unique_mem.mpr ⟨mem_univ _,fun p _ ↦ he p⟩
    have hf : fixed s.val = Fintype.card V := by
      rw [fixed_eq G s,moved_eq]
      simp [s]
    have hx : exc o s.val = 0 := by
      let _ : LinearOrder V := o
      simp [exc,s]
    have hd : originalDegree G o s = (Fintype.card V,Fintype.card V,0) :=
      by rw [originalDegree,hf,hx]; simp [s]
    rw [eulerian,hu,sum_singleton,hd]

theorem empty_polynomial [IsEmpty V] (o : LinearOrder V) : eulerian G o = 1 :=
  by
    have hz : exponents (0,0,0) = 0 := by
      apply Finsupp.ext
      intro v
      cases v <;> rfl
    rw [edgeless_polynomial G (fun x ↦ isEmptyElim x), Fintype.card_eq_zero,hz]
    simp [MvPolynomial.monomial_zero']

lemma edgeless_bound (h : ∀ u v, ¬G.Adj u v) : N G = 1 :=
  by
    have he : edgesOf G = ∅ := eq_empty_iff_forall_notMem.mpr fun e ↦
      Sym2.inductionOn e fun u v k ↦ h u v ((edge_mem G).mp k)
    rw [← bound_eq_N,bound,blocks,he]
    simp

def genuine (B : Block G) (c : Perm V) : Prop :=
  c.IsCycle ∧ allowed (graphB B) c ∧ 3 ≤ c.support.card

lemma profile_zero (B : Block G) (D : Orient G) (c : Perm V) (hn : ¬genuine G B c) :
    profile (restriction D B) c = 0 :=
  by
    by_cases h : c.IsCycle ∧ allowed (graphB B) c
    · have hl := h.1.two_le_card_support
      have hu : ¬3 ≤ c.support.card := fun k ↦ hn ⟨h.1,h.2,k⟩
      have he : c.support.card = 2 := by omega
      have hs := short_rise _ (restriction D B) h.2 (fun k ↦ k he)
      simp only [profile,if_pos h,circulation,hs,he]
      decide
    · simp [profile,h]

theorem long_products :
    (Set.range (eulerian G)).ncard = N G ↔
      ∀ B : Block G, ∀ c d : Perm V, genuine G B c → genuine G B d →
        (relations G).mkQ (productRow B c d) ∈ words G (N G - 1) :=
  (question_8_4 G).trans <| by
    constructor
    · exact fun h B c d _ _ ↦ h B c d
    · intro h B c d
      by_cases he : genuine G B c ∧ genuine G B d
      · exact h B c d he.1 he.2
      · have hz : (relations G).mkQ (productRow B c d) = 0 := by
          apply interpret_injective G
          rw [map_zero]
          change evaluate G (productRow B c d) = 0
          funext D
          rw [product_eval]
          rcases not_and_or.mp he with hc|hd
          · simp [profile_zero G B D c hc]
          · simp [profile_zero G B D d hd]
        rw [hz]
        exact (words G _).zero_mem

end P18
