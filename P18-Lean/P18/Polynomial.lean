import P18.Closure
import Mathlib.Algebra.MvPolynomial.Basic

/-! # The unweighted polynomial with its original three variables -/

noncomputable section
open Equiv Equiv.Perm Finset MvPolynomial
open scoped Classical

namespace P18

inductive Var | x | y | t
  deriving DecidableEq

instance : Fintype Var :=
  ⟨{.x, .y, .t}, fun v ↦ by cases v <;> simp⟩

/-- An exponent vector lists, in order, all cycles, fixed points, and excedances. -/
def exponents : Degree ≃ (Var →₀ ℕ) :=
  Equiv.trans
    (show Degree ≃ (Var → ℕ) from
      { toFun := fun b ↦ fun | .x => b.1 | .y => b.2.1 | .t => b.2.2
        invFun := fun f ↦ (f .x, f .y, f .t)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ funext fun | .x | .y | .t => rfl })
    Finsupp.equivFunOnFinite.symm

def readCoeffs (p : MvPolynomial Var ℚ) (b : Degree) : ℚ := coeff (exponents b) p

lemma readCoeffs_injective : Function.Injective readCoeffs :=
  fun p q h ↦ MvPolynomial.ext p q fun m ↦
    (exponents.surjective m).elim fun b hb ↦ hb ▸ congrFun h b

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Every admissible permutation has weight one. -/
def eulerian (o : LinearOrder V) : MvPolynomial Var ℚ :=
  ∑ s : Supported G, monomial (exponents (originalDegree G o s)) (1 : ℚ)

lemma eulerian_coeff (o : LinearOrder V) :
    readCoeffs (eulerian G o) = original G o :=
  funext fun b ↦ (coeff_sum _ _ _).trans <| Finset.sum_congr rfl fun s _ ↦
    (coeff_monomial _ _ _).trans (by simp)

lemma polynomial_count :
    (Set.range (eulerian G)).ncard = (Set.range (original G)).ncard :=
  (readCoeffs_injective.injOn (s := Set.range (eulerian G))).ncard_image.symm.trans
    ((congrArg Set.ncard (Set.range_comp readCoeffs (eulerian G)).symm).trans
      (congrArg (fun f ↦ (Set.range f).ncard) (funext (eulerian_coeff G))))

theorem eulerian_rank : (Set.range (eulerian G)).ncard = localRank G :=
  (polynomial_count G).trans (count_local G)

theorem question84 :
    (Set.range (eulerian G)).ncard = bound G ↔ localRank G = bound G :=
  (congrArg (· = bound G) (eulerian_rank G)).to_iff

end P18
