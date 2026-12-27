import P18.Blocks

/-!
# Signed circulations and reversal of a cycle packing
If the signs agree up to reversing a whole block, a single involution of packings
preserves all three statistics. The proof even permits termwise sign choices.
-/

noncomputable section
open Equiv Equiv.Perm Finset
open scoped Classical

namespace P18
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
lemma allowed_inverse {c : Perm V} (h : allowed G c) : allowed G c⁻¹ :=
  fun v ↦ (h (c⁻¹ v)).elim
    (fun k ↦ Or.inl (k.symm.trans (c.apply_symm_apply v)))
    (fun k ↦ Or.inr (by simpa using k.symm))

lemma rises_complement (D : Orient G) {c : Perm V} (ha : allowed G c) :
    rises D.val c + rises D.val c⁻¹ = c.support.card :=
  have hi : rises D.val c⁻¹ =
      ∑ v ∈ c.support, if D.val (c v) v then 1 else 0 :=
    (Finset.sum_equiv c (s := c.support) (t := c⁻¹.support)
      (f := fun v ↦ if D.val (c v) v then 1 else 0)
      (g := fun v ↦ if D.val v (c⁻¹ v) then 1 else 0)
      (fun _ ↦ by rw [support_inv, apply_mem_support])
      (fun v _ ↦ by simp)).symm
  (congrArg (rises D.val c + ·) hi).trans <|
    (Finset.sum_add_distrib (s := c.support) (f := fun v ↦ if D.val v (c v) then 1 else 0)
      (g := fun v ↦ if D.val (c v) v then 1 else 0)).symm.trans <|
      (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℕ)) fun v hv ↦
        ((D.property.2 v (c v)).mp ((allowed_iff G _).mp ha v hv)).elim
          (fun hd ↦ by simp only [if_pos hd, if_neg (D.property.1.asymmetric _ _ hd), Nat.add_zero])
          (fun hd ↦ by simp only [if_pos hd, if_neg (D.property.1.asymmetric _ _ hd), Nat.zero_add])).trans
        (Finset.card_eq_sum_ones _).symm

def circulation (D : V → V → Prop) (c : Perm V) : ℤ :=
  2 * (rises D c : ℤ) - c.support.card

/-- Noncycles and unsupported cycles have coordinate zero. -/
def profile (D : Orient G) (c : Perm V) : ℤ :=
  if c.IsCycle ∧ allowed G c then circulation D.val c else 0

/-- One *common* sign for the entire graph on which this function is called. -/
def orbit (D : Orient G) : Finset (Perm V → ℤ) := {profile D, -profile D}

lemma orbit_eq (D E : Orient G) :
    orbit D = orbit E ↔ profile D = profile E ∨ profile D = -profile E :=
  ⟨fun h ↦
    have hm : profile D ∈ orbit E := h ▸ (show profile D ∈ orbit D from mem_insert_self _ _)
    (mem_insert.mp hm).imp_right mem_singleton.mp,
   fun h ↦ h.elim (fun k ↦ by rw [orbit, orbit, k])
    (fun k ↦ by rw [orbit, orbit, k, neg_neg, Finset.pair_comm])⟩

def turn (D E : V → V → Prop) (c : Perm V) : Perm V :=
  if rises D c = rises E c ∧ rises D c⁻¹ = rises E c⁻¹ then c else c⁻¹

lemma turn_inv (D E : V → V → Prop) : Function.Involutive (turn D E) :=
  fun c ↦ by
    by_cases h : rises D c = rises E c ∧ rises D c⁻¹ = rises E c⁻¹
    · simp only [turn, if_pos h]
    · have hn : ¬(rises D c⁻¹ = rises E c⁻¹ ∧ rises D c = rises E c) :=
        fun k ↦ h k.symm
      simp only [turn, if_neg h, inv_inv, if_neg hn]

def turnEquiv (D E : V → V → Prop) := (turn_inv D E).toPerm (turn D E)

lemma turn_cases (D E : V → V → Prop) (c : Perm V) :
    turnEquiv D E c = c ∨ turnEquiv D E c = c⁻¹ :=
  by change turn D E c = c ∨ turn D E c = c⁻¹; unfold turn; split <;> simp

lemma support_turn (D E : V → V → Prop) (c : Perm V) :
    (turnEquiv D E c).support = c.support :=
  (turn_cases D E c).elim (fun h ↦ congrArg Perm.support h)
    fun h ↦ (congrArg Perm.support h).trans (support_inv c)

lemma rise_turn (D E : Orient G) {c : Perm V} (ha : allowed G c)
    (h : circulation D.val c = circulation E.val c ∨
         circulation D.val c = -circulation E.val c) :
    rises E.val (turnEquiv D.val E.val c) = rises D.val c :=
  have hd := rises_complement D ha
  have he := rises_complement E ha
  by
    change rises E.val (turn D.val E.val c) = _
    unfold turn
    unfold circulation at h
    split <;> omega

def turnPack (D E : V → V → Prop) (P : Pack G) : Pack G :=
  ⟨P.val.map (turnEquiv D E).toEmbedding,
   fun _ hx ↦ (mem_map.mp hx).elim fun c hc ↦
     have h := P.property.1 c hc.1
     hc.2 ▸ (show (turnEquiv D E c).IsCycle ∧ allowed G (turnEquiv D E c) from
       (turn_cases D E c).elim (fun k ↦ k.symm ▸ h)
         (fun k ↦ k.symm ▸ And.intro h.1.inv (allowed_inverse h.2))),
   fun _ ha _ hb hn ↦ (mem_map.mp ha).elim fun a h ↦ (mem_map.mp hb).elim fun b k ↦
     have hab : a ≠ b := fun he ↦ hn (h.2.symm.trans
       ((congrArg (turnEquiv D E).toEmbedding he).trans k.2))
     have dis := (P.property.2 h.1 k.1 hab).disjoint_support
     have dy : Perm.Disjoint (turnEquiv D E a) (turnEquiv D E b) :=
       disjoint_iff_disjoint_support.mpr (by rw [support_turn, support_turn]; exact dis)
     h.2 ▸ k.2 ▸ dy⟩

lemma pack_inv (D E : V → V → Prop) : Function.Involutive (turnPack (G := G) D E) :=
  fun P ↦ Subtype.ext <| (map_map _ _ P.val).trans <|
    (congrArg (fun f : Perm V ↪ Perm V ↦ P.val.map f)
      (Function.Embedding.ext (fun c ↦ turn_inv D E c) :
        (turnEquiv D E).toEmbedding.trans (turnEquiv D E).toEmbedding =
          Function.Embedding.refl (Perm V))).trans map_refl

def sameAbs (D E : Orient G) : Prop :=
  ∀ c : Perm V, c.IsCycle → allowed G c →
    circulation D.val c = circulation E.val c ∨ circulation D.val c = -circulation E.val c

lemma turn_degree (D E : Orient G) (h : sameAbs D E) (P : Pack G) :
    packDegree G E (turnPack D.val E.val P) = packDegree G D P :=
  have m : moved G (turnPack D.val E.val P) = moved G P :=
    (sum_map _ _ _).trans (sum_congr rfl fun c _ ↦ congrArg Finset.card (support_turn _ _ c))
  have a : packRises G E (turnPack D.val E.val P) = packRises G D P :=
    (sum_map _ _ _).trans (sum_congr rfl fun c hc ↦
      have k := P.property.1 c hc
      rise_turn D E k.2 (h c k.1 k.2))
  have z : (turnPack D.val E.val P).val.card = P.val.card := card_map _
  by simp only [packDegree, m, a, z]

theorem table_of_abs (D E : Orient G) (h : sameAbs D E) :
    packTable G D = packTable G E :=
  funext fun b ↦
    Fintype.sum_equiv ((pack_inv D.val E.val).toPerm (turnPack (G := G) D.val E.val))
      (fun P ↦ if packDegree G D P = b then (1 : ℚ) else 0)
      (fun P ↦ if packDegree G E P = b then (1 : ℚ) else 0)
      fun P ↦ congrArg (fun t ↦ if t = b then (1 : ℚ) else 0) (turn_degree D E h P).symm

end P18
