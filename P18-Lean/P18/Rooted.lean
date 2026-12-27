import P18.Paths

/-!
# A unique rooted representative for each vector of signed circulations
Root uniqueness uses an explicit directed return path through any disputed edge.
Existence uses cut reversal, preserving all signed circulations simultaneously.
-/

noncomputable section
open Equiv Equiv.Perm Finset Relation
open scoped Classical

namespace P18
variable {V : Type*} {G : SimpleGraph V}

def inside (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → u ∈ W ∧ v ∈ W

def connectedOn (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ S : Finset V, S ⊆ W → S.Nonempty → S ≠ W → ∃ u ∈ S, ∃ v ∈ W, v ∉ S ∧ G.Adj u v

def rooted (W : Finset V) (x : V) (D : Orient G) : Prop :=
  ∀ v ∈ W, ReflTransGen D.val x v

lemma edge_of_orient (D : Orient G) {u v : V} (h : D.val u v) : G.Adj u v :=
  (D.property.2 u v).mpr (Or.inl h)

lemma reverse_absent (D : Orient G) {u v : V} (h : D.val u v) : ¬D.val v u :=
  D.property.1.asymmetric u v h

lemma path_reverse {R S : V → V → Prop} {u v : V}
    (f : ∀ ⦃a b⦄, R a b → S b a) (h : ReflTransGen R u v) : ReflTransGen S v u :=
  ReflTransGen.mono (r := Function.swap R) (p := S) (fun _ _ k ↦ f k) _ _
    (ReflTransGen.swap (r := R) _ _ h)

variable [Fintype V] [DecidableEq V] {W : Finset V} {x : V}

lemma closed_cycle {c : Perm V} (hc : c.IsCycle) (p : V → Prop)
    (step : ∀ v ∈ c.support, p v → p (c v)) {u v : V}
    (hu : u ∈ c.support) (hv : v ∈ c.support) (h : p u) : p v :=
  have hj : ∀ k : ℕ, p ((c^k) u) := fun k ↦ by
    induction k with
    | zero => exact show p ((c^0) u) by simpa using h
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact step _ (pow_apply_mem_support.mpr hu) ih
  ((hc.sameCycle (mem_support.mp hu) (mem_support.mp hv)).exists_nat_pow_eq).elim
    fun i hi ↦ hi ▸ hj i

lemma rooted_subset (hi : inside G W) (D E : Orient G) (hd : rooted W x D)
    (he : rooted W x E) (hp : profile D = profile E) :
    ∀ ⦃u v⦄, D.val u v → E.val u v :=
  fun {u v} h ↦ by
    by_contra hn
    let R := fun a b ↦ D.val a b ∨ E.val b a
    have ha := edge_of_orient D h
    have p1 : ReflTransGen R v x :=
      path_reverse (fun _ _ h' ↦ Or.inr h') (he v (hi ha).2)
    have p2 : ReflTransGen R x u :=
      ReflTransGen.mono (r := D.val) (p := R) (fun _ _ k ↦ Or.inl k) _ _ (hd u (hi ha).1)
    obtain ⟨c,hc,k,hk⟩ := cycle_through ha.ne (show R u v from Or.inl h) (p1.trans p2)
    have hca : allowed G c := (allowed_iff G c).mpr fun w hw ↦
      (hk w hw).elim (edge_of_orient D) fun e ↦ (edge_of_orient E e).symm
    have hlt : rises E.val c < rises D.val c :=
      Finset.sum_lt_sum (fun i hm ↦ (hk i hm).elim
        (fun a ↦ by rw [if_pos a]; split <;> omega)
        (fun b ↦ by rw [if_neg (reverse_absent E b)]; exact Nat.zero_le _))
        ⟨u, mem_support.mpr (k ▸ ha.ne.symm), by simp [k,h,hn]⟩
    have heq := congrFun hp c
    simp only [profile, if_pos (And.intro hc hca), circulation] at heq
    omega

theorem rooted_unique (hi : inside G W) (D E : Orient G) (hd : rooted W x D)
    (he : rooted W x E) (hp : profile D = profile E) : D = E :=
  Subtype.ext <| funext fun _ ↦ funext fun _ ↦ propext <|
    ⟨fun k ↦ rooted_subset hi D E hd he hp k, fun k ↦ rooted_subset hi E D he hd hp.symm k⟩

def cutRel (D : Orient G) (S : Finset V) (u v : V) : Prop :=
  if u ∈ S ↔ v ∈ S then D.val u v else u ∈ S ∧ G.Adj u v

omit [Fintype V] in
lemma cut_direction (D : Orient G) (S : Finset V) (u v : V) :
    G.Adj u v ↔ cutRel D S u v ∨ cutRel D S v u :=
  by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp [cutRel, hu, hv, D.property.2, or_comm]

lemma cut_wf (D : Orient G) (S : Finset V) : WellFounded (cutRel D S) :=
  wf_of_no_cycle
    (fun u h ↦ ((cut_direction D S u u).mpr (Or.inl h)).ne rfl)
    fun c hc ha ↦
      have hs : ∀ v ∈ c.support, v ∉ S → c v ∉ S :=
        fun v hv hn hi ↦ by simpa [cutRel,hn,hi] using ha v hv
      no_cycle_of_wf D.property.1 hc fun v hv ↦
        have h : v ∈ S ↔ c v ∈ S :=
          not_iff_not.mp ⟨hs v hv,closed_cycle hc (· ∉ S) hs (apply_mem_support.mpr hv) hv⟩
        (if_pos h : cutRel D S v (c v) = _).mp (ha v hv)

def pushCut (D : Orient G) (S : Finset V) : Orient G :=
  ⟨cutRel D S, cut_wf D S, cut_direction D S⟩

omit [Fintype V] in
lemma cut_potential (D : Orient G) (S : Finset V)
    (hs : ∀ ⦃a b⦄, a ∈ S → D.val a b → b ∈ S)
    {u v : V} (h : G.Adj u v) :
    (if cutRel D S u v then 1 else 0 : ℕ) + (if v ∈ S then 1 else 0) =
      (if D.val u v then 1 else 0) + (if u ∈ S then 1 else 0) :=
  by
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · simp [cutRel,hu,hv]
      · have hn : ¬D.val u v := fun d ↦ hv (hs hu d)
        simp [cutRel,hu,hv,h,hn]
    · by_cases hv : v ∈ S
      · have hd := ((D.property.2 u v).mp h).resolve_right (fun d ↦ hu (hs hv d))
        simp [cutRel,hu,hv,hd]
      · simp [cutRel,hu,hv]

lemma cut_profile (D : Orient G) (S : Finset V)
    (hs : ∀ ⦃a b⦄, a ∈ S → D.val a b → b ∈ S) :
    profile (pushCut D S) = profile D :=
  funext fun c ↦ by
    by_cases hc : c.IsCycle ∧ allowed G c
    · let f := fun u ↦ if u ∈ S then (1 : ℕ) else 0
      have e : (∑ u ∈ c.support, f (c u)) = ∑ u ∈ c.support, f u :=
        sum_equiv c (fun _ ↦ apply_mem_support.symm) fun _ _ ↦ rfl
      have he : rises (pushCut D S).val c + (∑ u ∈ c.support, f (c u)) =
          rises D.val c + (∑ u ∈ c.support, f u) := by
        unfold rises
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact sum_congr rfl fun v hv ↦ cut_potential D S hs ((allowed_iff G c).mp hc.2 v hv)
      rw [e] at he
      simp only [profile, if_pos hc, circulation, Nat.add_right_cancel he]
    · simp only [profile, if_neg hc]

def seen (D : Orient G) (x : V) : Finset V :=
  univ.filter (ReflTransGen D.val x)

omit [DecidableEq V] in
lemma mem_seen (D : Orient G) {v : V} : v ∈ seen D x ↔ ReflTransGen D.val x v :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [DecidableEq V] in
lemma seen_closed (D : Orient G) {u v : V} (hu : u ∈ seen D x) (h : D.val u v) :
    v ∈ seen D x :=
  (mem_seen D).mpr ((mem_seen D).mp hu |>.tail h)

omit [DecidableEq V] in
lemma seen_inside (hi : inside G W) (hx : x ∈ W) (D : Orient G) : seen D x ⊆ W :=
  fun v hv ↦ by
    cases (mem_seen D).mp hv with
    | refl => exact hx
    | tail _ h => exact (hi (edge_of_orient D h)).2

lemma seen_subset (D : Orient G) (x : V) :
    seen D x ⊆ seen (pushCut D (seen D x)) x :=
  fun v hv ↦ (mem_seen _).mpr (by
    have h := (mem_seen D).mp hv
    clear hv
    induction h with
    | refl => exact .refl
    | @tail a b h h' ih =>
      have hu := (mem_seen D).mpr h
      have hv := seen_closed D hu h'
      exact ih.tail (show cutRel D (seen D x) a b from by simp [cutRel,hu,hv,h']))

/-- Maximize the number of reached vertices. A nontrivial cut would strictly improve it. -/
theorem rooted_exists (hi : inside G W) (hc : connectedOn G W) (hx : x ∈ W)
    (D : Orient G) : ∃ E : Orient G, rooted W x E ∧ profile E = profile D :=
  by
    let _ := Fintype.ofFinite (Orient G)
    let T := univ.filter fun E : Orient G ↦ profile E = profile D
    have hm : D ∈ T := mem_filter.mpr ⟨mem_univ _,rfl⟩
    obtain ⟨E,hE,hmax⟩ := exists_max_image T (fun E ↦ (seen E x).card) ⟨D,hm⟩
    have hp := (mem_filter.mp hE).2
    refine ⟨E,?_,hp⟩
    have heq : seen E x = W := by
      by_contra hn
      obtain ⟨u,hu,v,_,hv,h⟩ := hc _ (seen_inside hi hx E)
        ⟨x,(mem_seen E).mpr .refl⟩ hn
      let F := pushCut E (seen E x)
      have hf : F ∈ T := mem_filter.mpr
        ⟨mem_univ _, (cut_profile E _ (fun _ _ a b ↦ seen_closed E a b)).trans hp⟩
      have eq := eq_of_subset_of_card_le (seen_subset E x) (hmax F hf)
      have hxv : v ∈ seen F x := seen_closed F (seen_subset E x hu)
        (show cutRel E (seen E x) u v from by simp [cutRel,hu,hv,h])
      exact hv (eq.symm ▸ hxv)
    exact fun v hv ↦ (mem_seen E).mp (heq.symm ▸ hv)

abbrev RootOr (G : SimpleGraph V) (W : Finset V) (x : V) :=
  {D : Orient G // rooted W x D}

def rootEquiv (hi : inside G W) (hc : connectedOn G W) (hx : x ∈ W) :
    RootOr G W x ≃ Set.range (profile (G := G)) :=
  Equiv.ofBijective (fun D ↦ ⟨profile D.val,D.val,rfl⟩)
    ⟨fun D E h ↦ Subtype.ext (rooted_unique hi D.val E.val D.property E.property
        (congrArg Subtype.val h)),
     fun z ↦ z.property.elim fun D h ↦ (rooted_exists hi hc hx D).elim fun E k ↦
       ⟨⟨E,k.1⟩,Subtype.ext (k.2.trans h)⟩⟩

end P18
