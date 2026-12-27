import P18.Incidence

/-!
# The order-free rank criterion
The input to localRank consists only of the graph. Its definitions use disjoint
cycle incidence, union of demands, and a quotient by local linear relations.
-/

noncomputable section
open Finset
open scoped Classical

namespace P18

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def joinAt (S : Demand V) : Raw V →ₗ[ℚ] Raw V :=
  Finsupp.linearCombination ℚ (fun T ↦ mono (S ∪ T))

def joinRow (y : Raw V) : Raw V →ₗ[ℚ] Raw V :=
  Finsupp.linearCombination ℚ (fun S ↦ joinAt S y)

lemma joinAt_mono (S T : Demand V) : joinAt S (mono T) = mono (S ∪ T) :=
  (Finsupp.linearCombination_single ℚ (v := fun U ↦ mono (S ∪ U)) 1 T).trans (one_smul _ _)

lemma joinRow_mono (S : Demand V) (y : Raw V) : joinRow y (mono S) = joinAt S y :=
  (Finsupp.linearCombination_single ℚ (v := fun T ↦ joinAt T y) 1 S).trans (one_smul _ _)

lemma eval_joinAt (S : Demand V) (y : Raw V) :
    evaluate G (joinAt S y) = test G S * evaluate G y :=
  have h : (evaluate G).comp (joinAt S) = (LinearMap.mulLeft ℚ (test G S)).comp (evaluate G) :=
    raw_ext fun T ↦ by simp only [LinearMap.comp_apply, joinAt_mono, evaluate_mono,
      test_mul, LinearMap.mulLeft_apply]
  LinearMap.congr_fun h y

lemma eval_joinRow (x y : Raw V) :
    evaluate G (joinRow y x) = evaluate G x * evaluate G y :=
  have h : (evaluate G).comp (joinRow y) =
      (LinearMap.mulRight ℚ (evaluate G y)).comp (evaluate G) :=
    raw_ext fun S ↦ by simp only [LinearMap.comp_apply, joinRow_mono, evaluate_mono,
      eval_joinAt, LinearMap.mulRight_apply]
  LinearMap.congr_fun h x

variable [Fintype V]

/-- Close the incidence rows and the constant under sums, scaling and union products. -/
inductive Build : Raw V → Prop
  | unit : Build (mono ∅)
  | row (b : Degree) : Build (incidenceRow G b)
  | add {x y} : Build x → Build y → Build (x + y)
  | scale (r : ℚ) {x} : Build x → Build (r • x)
  | mul {x y} : Build x → Build y → Build (joinRow y x)

def built : Submodule ℚ (Raw V) where
  carrier := {x | Build G x}
  add_mem' := fun hx hy ↦ Build.add hx hy
  smul_mem' := fun r {_} hx ↦ Build.scale r hx
  zero_mem' := zero_smul ℚ (mono (∅ : Demand V)) ▸ Build.scale 0 (Build.unit (G := G))

def visible : Submodule ℚ (Board G) := (built G).map (relations G).mkQ

/-- A purely incidence-linear graph invariant. -/
def localRank : ℕ := Module.finrank ℚ (visible G)


lemma eval_mem_generated {x : Raw V} (hx : Build G x) :
    evaluate G x ∈ generated (packTable G) :=
  let A := generated (packTable G)
  Build.rec (motive := fun x _ ↦ evaluate G x ∈ A)
    (((evaluate_mono G ∅).trans (test_empty G)).symm ▸ A.one_mem)
    (fun b ↦ (row_value G b).symm ▸ coord_mem (packTable G) b)
    (fun _ _ hi hj ↦ (map_add (evaluate G) _ _).symm ▸ A.add_mem hi hj)
    (fun r {_} _ hi ↦ (map_smul (evaluate G) r _).symm ▸ A.smul_mem hi r)
    (fun _ _ hi hj ↦ (eval_joinRow G _ _).symm ▸ A.mul_mem hi hj) hx

lemma generated_has_preimage {z : Orient G → ℚ} (hz : z ∈ generated (packTable G)) :
    ∃ x, Build G x ∧ evaluate G x = z :=
  Algebra.adjoin_induction (p := fun f _ ↦ ∃ x, Build G x ∧ evaluate G x = f)
    (fun _ h ↦ h.elim fun b hb ↦ ⟨_, Build.row b, (row_value G b).trans hb⟩)
    (fun r ↦ ⟨_, Build.scale r Build.unit,
      (map_smul (evaluate G) r _).trans <|
        (congrArg (r • ·) ((evaluate_mono G ∅).trans (test_empty G))).trans (by
          simp [Algebra.algebraMap_eq_smul_one])⟩)
    (fun _ _ _ _ hx hy ↦ hx.elim fun x ex ↦ hy.elim fun y ey ↦
      ⟨_, Build.add ex.1 ey.1, (map_add (evaluate G) x y).trans (congrArg₂ (· + ·) ex.2 ey.2)⟩)
    (fun _ _ _ _ hx hy ↦ hx.elim fun x ex ↦ hy.elim fun y ey ↦
      ⟨_, Build.mul ex.1 ey.1, (eval_joinRow G x y).trans (congrArg₂ (· * ·) ex.2 ey.2)⟩)
    hz


lemma image_visible :
    (visible G).map (interpret G) = (generated (packTable G)).toSubmodule :=
  Submodule.ext fun _ ↦
    ⟨fun hz ↦ (Submodule.mem_map.mp hz).elim fun _ hy ↦
      (Submodule.mem_map.mp hy.1).elim fun _ hx ↦
        have he := (congrArg (interpret G) hx.2).trans hy.2
        he ▸ (show interpret G ((relations G).mkQ _) ∈ generated (packTable G)
          from eval_mem_generated G hx.1),
     fun hz ↦ (generated_has_preimage G hz).elim fun x hx ↦
       Submodule.mem_map.mpr ⟨(relations G).mkQ x,
         Submodule.mem_map.mpr ⟨x,hx.1,rfl⟩, hx.2⟩⟩

lemma local_rank_correct : localRank G = packingRank G :=
  (Submodule.equivMapOfInjective (interpret G) (interpret_injective G)
    (visible G)).finrank_eq.trans
      (congrArg (fun U : Submodule ℚ (Orient G → ℚ) ↦ Module.finrank ℚ U) (image_visible G))

/-- The number of unweighted polynomials equals a dimension formed without vertex orders. -/
theorem count_local :
    (Set.range (original G)).ncard = localRank G :=
  (count_by_rank G).trans (local_rank_correct G).symm

/-- A structural necessary and sufficient condition for Question 8.4. -/
theorem characterization : attains G ↔ localRank G = bound G :=
  (congrArg (· = bound G) (count_local G)).to_iff

end P18

