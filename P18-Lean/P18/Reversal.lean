import P18.BlockGraph

/-! # Counting orbits of the common reversal of all coordinates on a block -/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18

section OrbitCount
variable {α : Type*} [DecidableEq (α → ℤ)]

def unsigned (z : α → ℤ) : Finset (α → ℤ) := {z,-z}

lemma unsigned_neg (z : α → ℤ) : unsigned (-z) = unsigned z :=
  by rw [unsigned,unsigned,neg_neg,Finset.pair_comm]

lemma unsigned_fiber (S : Finset (α → ℤ)) (hs : ∀ z ∈ S, -z ∈ S)
    {a : Finset (α → ℤ)} (ha : a ∈ S.image unsigned) :
    S.filter (fun z ↦ unsigned z = a) = a :=
  (mem_image.mp ha).elim fun z hz ↦
    Finset.ext fun w ↦ mem_filter.trans <|
      ⟨fun h ↦ h.2 ▸ (show w ∈ unsigned w from mem_insert_self _ _),
       fun h ↦
         have k : w ∈ unsigned z := hz.2.symm ▸ h
         (mem_insert.mp k).elim
           (fun e ↦ e.symm ▸ And.intro hz.1 hz.2)
           fun e ↦ (mem_singleton.mp e).symm ▸ And.intro (hs z hz.1)
             ((unsigned_neg z).trans hz.2)⟩

lemma unsigned_card (z : α → ℤ) :
    (unsigned z).card + (if unsigned z = {0} then 1 else 0) = 2 :=
  by
    by_cases h : z = 0
    · simp [unsigned,h]
    · have hn : z ≠ -z := fun k ↦ h (funext fun i ↦ by
        have hh : z i = -z i := congrFun k i
        change z i = 0
        omega)
      have e : unsigned z ≠ {0} :=
        fun h' ↦ h (mem_singleton.mp (h' ▸ (show z ∈ unsigned z from mem_insert_self _ _)))
      rw [if_neg e,unsigned,card_pair hn]

lemma image_unsigned_card (S : Finset (α → ℤ)) (hs : ∀ z ∈ S, -z ∈ S) :
    (S.image unsigned).card = (S.card + 1) / 2 :=
  by
    let T := S.image unsigned
    have h : S.card = ∑ a ∈ T, a.card :=
      (card_eq_sum_card_fiberwise (f := unsigned) (t := T) (s := S)
        (fun _ hm ↦ mem_image_of_mem unsigned hm)).trans <|
          sum_congr rfl fun _ ha ↦ congrArg Finset.card (unsigned_fiber S hs ha)
    have k : S.card + (if ({0} : Finset (α → ℤ)) ∈ T then 1 else 0) = T.card * 2 :=
      by
        rw [h,← sum_ite_eq' T {0} (fun _ ↦ (1 : ℕ)),← sum_add_distrib]
        exact (sum_congr rfl (g := fun _ ↦ (2 : ℕ)) fun a ha ↦
          (mem_image.mp ha).elim fun z hz ↦ hz.2 ▸ unsigned_card z).trans
          (by simp [T])
    change T.card = _
    split at k <;> omega

end OrbitCount

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def backwards (D : Orient G) : Orient G :=
  ⟨fun u v ↦ D.val v u,
    wf_of_no_cycle (fun u h ↦ (edge_of_orient D h).ne rfl)
      (fun c hc h ↦ no_cycle_of_wf D.property.1 hc.inv fun v hv ↦
        have k : c⁻¹ v ∈ c.support := apply_mem_support.mp (by simpa using hv)
        by simpa using (show D.val (c (c⁻¹ v)) (c⁻¹ v) from h _ k)),
    fun u v ↦ (D.property.2 u v).trans or_comm⟩

lemma backwards_profile (D : Orient G) : profile (backwards D) = -profile D :=
  funext fun c ↦ by
    by_cases hc : c.IsCycle ∧ allowed G c
    · have h : rises D.val c + rises (backwards D).val c = c.support.card :=
        by
          unfold rises
          rw [← sum_add_distrib, Finset.card_eq_sum_ones c.support]
          exact sum_congr rfl fun v hv ↦
            ((D.property.2 v (c v)).mp ((allowed_iff _ _).mp hc.2 v hv)).elim
              (fun k ↦ by simp [backwards,k,reverse_absent D k])
              (fun k ↦ by simp [backwards,k,reverse_absent D k])
      simp only [Pi.neg_apply,profile,if_pos hc,circulation]
      omega
    · simp [profile,hc]

theorem orbit_count (G : SimpleGraph V) :
    (Set.range (orbit (G := G))).ncard = ((Set.range (profile (G := G))).ncard + 1) / 2 :=
  by
    let f := profile (G := G)
    let S := (Set.finite_range f).toFinset
    have he : (S : Set (Perm V → ℤ)) = Set.range f := Set.Finite.coe_toFinset _
    have hs : ∀ z ∈ S, -z ∈ S :=
      fun z hz ↦
        have k : z ∈ Set.range f := he ▸ (show z ∈ (S : Set (Perm V → ℤ)) from hz)
        (Set.Finite.mem_toFinset (Set.finite_range f)).mpr <|
          k.elim fun D h ↦ ⟨backwards D,(backwards_profile D).trans (congrArg Neg.neg h)⟩
    have h1 : Set.range (orbit (G := G)) = ↑(S.image unsigned) :=
      (Set.range_comp unsigned f).trans (by rw [coe_image,he])
    rw [h1,Set.ncard_coe_finset,image_unsigned_card S hs,← Set.ncard_coe_finset,he]

theorem block_orbit_count (B : Block G) :
    (Set.range (orbit (G := graphB B))).ncard = (tutte10 B.val + 1) / 2 :=
  by rw [orbit_count,block_profile_count]

end P18
