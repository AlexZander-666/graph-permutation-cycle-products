import P18.Boundary

/-! # Coefficients over ℕ, with the exact exponent convention of the problem -/

noncomputable section
open Equiv Equiv.Perm Finset MvPolynomial
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def polyNat (o : LinearOrder V) : MvPolynomial Var ℕ :=
  ∑ s : Supported G, monomial (exponents (originalDegree G o s)) (1 : ℕ)

lemma map_poly (o : LinearOrder V) :
    MvPolynomial.map (Nat.castRingHom ℚ) (polyNat G o) = eulerian G o :=
  by simp only [polyNat,map_sum,map_monomial,map_one,eulerian]

lemma natural_count :
    (Set.range (polyNat G)).ncard = (Set.range (eulerian G)).ncard :=
  let f := MvPolynomial.map (σ := Var) (Nat.castRingHom ℚ)
  have hf : Function.Injective f := MvPolynomial.map_injective _ Nat.cast_injective
  have he : eulerian G = f ∘ polyNat G := (funext (map_poly G)).symm
  by rw [he,Set.range_comp,hf.injOn.ncard_image]

theorem question84_natural :
    (Set.range (polyNat G)).ncard = N G ↔
      ∀ B : Block G, ∀ c d : Perm V, genuine G B c → genuine G B d →
        (relations G).mkQ (productRow B c d) ∈ words G (N G - 1) :=
  by rw [natural_count]; exact long_products G

theorem count_natural :
    (Set.range (polyNat G)).ncard = Module.finrank ℚ (words G (N G - 1)) :=
  (natural_count G).trans (exact_count G)

theorem empty_natural [IsEmpty V] (o : LinearOrder V) : polyNat G o = 1 :=
  MvPolynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective
    ((map_poly G o).trans ((empty_polynomial G o).trans (map_one _).symm))

theorem independent_test :
    (Set.range (polyNat G)).ncard = N G ↔ recoversProducts G :=
  by rw [natural_count,← bound_eq_N]; exact question84_products G

end P18
