import P18.SplitGraph

/-! # Component products and isolated vertices. The number of values is not multiplied. -/

noncomputable section
open Equiv Equiv.Perm Finset MvPolynomial
open scoped Classical

namespace P18
variable {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
  (G : SimpleGraph V) (H : SimpleGraph U)

lemma exponents_sum (o : LinearOrder (V ⊕ U)) (s : Supported G × Supported H) :
    exponents (originalDegree (G ⊕g H) o (supportedEquiv G H s)) =
      exponents (originalDegree G (leftOrder o) s.1) +
      exponents (originalDegree H (rightOrder o) s.2) :=
  by
    have h : (supportedEquiv G H s).val = s.1.val.sumCongr s.2.val := rfl
    simp only [originalDegree,h,add_fixed,add_factors,add_exc]
    apply Finsupp.ext
    intro i
    cases i with
    | x =>
      change fixed s.1.val + fixed s.2.val +
          (s.1.val.cycleFactorsFinset.card + s.2.val.cycleFactorsFinset.card) =
        fixed s.1.val + s.1.val.cycleFactorsFinset.card +
          (fixed s.2.val + s.2.val.cycleFactorsFinset.card)
      omega
    | y => rfl
    | t => rfl

theorem disconnected_product (o : LinearOrder (V ⊕ U)) :
    polyNat (G ⊕g H) o = polyNat G (leftOrder o) * polyNat H (rightOrder o) :=
  by
    let f := fun s : Supported G ↦
      monomial (exponents (originalDegree G (leftOrder o) s)) (1 : ℕ)
    let g := fun s : Supported H ↦
      monomial (exponents (originalDegree H (rightOrder o) s)) (1 : ℕ)
    let h := fun s : Supported (G ⊕g H) ↦
      monomial (exponents (originalDegree (G ⊕g H) o s)) (1 : ℕ)
    have he : ∀ s, f s.1 * g s.2 = h (supportedEquiv G H s) :=
      fun s ↦ by simp only [f,g,h,monomial_mul,one_mul,exponents_sum]
    exact (Fintype.sum_equiv (supportedEquiv G H) (fun s ↦ f s.1 * g s.2) h he).symm.trans <|
      (Fintype.sum_prod_type _).trans (Finset.sum_mul_sum univ univ f g).symm

theorem isolated_vertices (o : LinearOrder (V ⊕ U)) (hu : ∀ u v, ¬H.Adj u v) :
    polyNat (G ⊕g H) o = polyNat G (leftOrder o) *
      monomial (exponents (Fintype.card U,Fintype.card U,0)) 1 :=
  by
    rw [disconnected_product]
    refine congrArg (polyNat G (leftOrder o) * ·) ?_
    apply MvPolynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective
    rw [map_poly,edgeless_polynomial H hu,map_monomial,map_one (Nat.castRingHom ℚ)]

end P18
