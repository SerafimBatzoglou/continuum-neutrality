import Moore.Master

/-!
# Successor quotient

A stage is viewed in a world interpreting the preceding prefix. A node is
available exactly when its single bare trace is already covered by a member
of the prefix filter. We use directedness, the truth lemma for finite
checks, and meeting specified ground dense sets. We prove the description
of the quotient, lifting of compatibility and density of the projected
ground product families.
-/

namespace Moore.Iteration
open Moore.Traces Moore.Traces.Frame Set

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
variable (F : Language A L W B) {i : O} {w : W}

structure Slice (A : Type u) (L : Type v) where
  nodes : Set (Set A)
  entry : Entry A L

def last (i : O) (q : Plan A L) : Slice A L :=
  ⟨F.nodes q.gens (Order.succ i),q.data (Order.succ i)⟩

def Covers (i : O) (p : Plan A L) (x : Set A) : Prop :=
  ∀ k ≤ i, F.active x k → F.proj x k ∈ F.nodes p.gens k

def Member (i : O) (w : W) (p : Plan A L) : Prop :=
  Good F i p ∧ F.admits (Order.succ i) w p

def Available (i : O) (w : W) (x : Set A) : Prop :=
  Legal F (Order.succ i) ⟨Order.succ i,x⟩ ∧ ∃ p, Member F i w p ∧ Covers F i p x

structure Local (i : O) (w : W) (s : Slice A L) : Prop where
  finite : s.nodes.Finite
  seen : ∀ x ∈ s.nodes, Available F i w x
  typed : Typed F (Order.succ i) s.entry
  checks : Checks F (Order.succ i) s.nodes s.entry w

def Ext (i : O) (w : W) (r s : Slice A L) : Prop :=
  s.nodes ⊆ r.nodes ∧ Enlarges r.entry s.entry ∧
    Moves F (Order.succ i) r.entry s.entry w

def InQuotient (i : O) (w : W) (q : Plan A L) : Prop :=
  Good F (Order.succ i) q ∧ F.admits (Order.succ i) w q

def Decided (i : O) (w : W) (P : W → Prop) : Prop :=
  P w → ∃ p, Member F i w p ∧ ∀ v, F.admits (Order.succ i) v p → P v

/-- Filter and truth lemma assumptions. All parameters to `checks` and
`moves` are finite sets of ground data. -/
structure PrefixFilter (i : O) (w : W) : Prop where
  nonempty : ∃ p, Member F i w p
  directed : ∀ p q, Member F i w p → Member F i w q →
    ∃ r, Member F i w r ∧ Through F i r p ∧ Through F i r q
  checks : ∀ s, Local F i w s → Decided F i w
    (fun v => Checks F (Order.succ i) s.nodes s.entry v)
  moves : ∀ d e : Entry A L, Decided F i w (Moves F (Order.succ i) d e)

theorem in_prefix (hF : Persistent F) {q : Plan A L} (hq : InQuotient F i w q) :
    ∃ p, Member F i w p ∧ Through F i p q ∧ Through F i q p := by
  obtain ⟨p,hp,hpq,hqp⟩ := restrict F hF (Order.lt_succ i).le hq.1
  exact ⟨p,⟨hp,admits_succ F hF hqp hq.2⟩,hpq,hqp⟩

theorem local_last (hF : Persistent F) {q : Plan A L} (hq : InQuotient F i w q) :
    Local F i w (last F i q) := by
  let j := Order.succ i
  refine ⟨?_,?_,hq.1.typed j,hq.1.valid j le_rfl _ hq.2⟩
  · apply (q.gens.finite_toSet.image (fun g => F.proj g.body j)).subset
    rintro x ⟨g,hg,_,he⟩
    exact ⟨g,hg,he⟩
  · rintro x ⟨g,hg,ha,rfl⟩
    obtain ⟨cnt,_,_,_,shape⟩ := hq.1.gen g hg
    obtain ⟨p,hp,hpq,_⟩ := in_prefix F hF hq
    refine ⟨legal_trim F cnt shape le_rfl ha,p,hp,?_⟩
    intro k hk hx
    have hkj := hk.trans (Order.lt_succ i).le
    exact (hpq _ hk).1 ⟨g,hg,⟨hkj.trans ha.1,(F.proj_active_iff _ hkj).mp hx⟩,
        (F.proj_proj _ hkj).symm⟩

theorem ext_last {p q : Plan A L} (hp : InQuotient F i w p)
    (h : Through F (Order.succ i) p q) : Ext F i w (last F i p) (last F i q) :=
  ⟨(h _ le_rfl).1,(h _ le_rfl).2.1,(h _ le_rfl).2.2 w hp.2⟩

theorem cover_all (G : PrefixFilter F i w)
    {s : Set (Set A)} (fin : s.Finite) (seen : ∀ x ∈ s, Available F i w x) :
    ∃ p, Member F i w p ∧ ∀ x ∈ s, Covers F i p x := by
  classical
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := G.nonempty
    exact ⟨p,hp,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨p,hp,hps⟩ := ih (fun _ h => seen _ (mem_insert_of_mem _ h))
    obtain ⟨q,hq,hqx⟩ := (seen x (mem_insert _ _)).2
    obtain ⟨r,hr,hrp,hrq⟩ := G.directed p q hp hq
    refine ⟨r,hr,?_⟩
    rintro y (rfl|hy) k hk ha
    · exact (hrq _ hk).1 (hqx _ hk ha)
    · exact (hrp _ hk).1 (hps _ hy _ hk ha)


/-- A local condition lifts over any chosen member of the prefix
filter. The top entry of the result is exactly the given ground data. -/
theorem realize (hF : Persistent F) (G : PrefixFilter F i w) {s : Slice A L}
    (hs : Local F i w s) {p : Plan A L} (hp : Member F i w p) :
    ∃ q, InQuotient F i w q ∧ Through F i q p ∧ last F i q = s := by
  classical
  obtain ⟨b,hb,hbx⟩ := cover_all F G hs.finite hs.seen
  obtain ⟨c,hc,hc'⟩ := G.checks s hs hs.checks
  obtain ⟨u,hu,hup,hub⟩ := G.directed p b hp hb
  obtain ⟨r,hr,hru,hrc⟩ := G.directed u c hu hc
  have hrb := through_trans F hF hru hub
  let j := Order.succ i
  let e := hs.finite.toFinset.image (fun x => (⟨j,x⟩ : Gen A))
  have emem : ∀ g ∈ e, ∃ x ∈ s.nodes, g = (⟨j,x⟩ : Gen A) := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨x,hs.finite.mem_toFinset.mp hx,rfl⟩
  let q : Plan A L := ⟨r.gens ∪ e,fun k => if k = j then s.entry else r.data k⟩
  have eq (k) (hk : k ≤ i) :
      F.nodes q.gens k = F.nodes r.gens k ∧ q.data k = r.data k := by
    refine ⟨?_,ite_eq_right (hk.trans_lt (Order.lt_succ i)).ne⟩
    unfold q
    rw [F.nodes_union]
    apply union_eq_self_of_subset_right
    rintro _ ⟨g,hg,ha,rfl⟩
    obtain ⟨x,hx,rfl⟩ := emem g hg
    exact (hrb k hk).1 (hbx x hx k hk ha.2)
  have qr := through_eq F eq
  have rq : Through F i r q := through_eq F (fun k hk => ⟨(eq k hk).1.symm,(eq k hk).2.symm⟩)
  have top : F.nodes q.gens j = s.nodes := by
    unfold q
    rw [F.nodes_union,(above_empty F hr.1 (Order.lt_succ i)).1,empty_union]
    ext x
    constructor
    · rintro ⟨g,hg,_,rfl⟩
      obtain ⟨x,hx,rfl⟩ := emem g hg
      have sub : x ⊆ F.H j := (hs.seen x hx).1.2.2.2.1
      change F.proj x j ∈ s.nodes
      rwa [Frame.proj,inter_eq_self_of_subset_left sub]
    · intro hx
      have hx' := (hs.seen x hx).1
      exact ⟨⟨j,x⟩,Finset.mem_image.mpr ⟨x,hs.finite.mem_toFinset.mpr hx,rfl⟩,
        hx'.2.2.1,inter_eq_self_of_subset_left hx'.2.2.2.1⟩
  have td : q.data j = s.entry := ite_eq_left rfl
  refine ⟨q,⟨⟨?_,?_,?_,?_,?_⟩,admits_succ F hF rq hr.2⟩,
    through_trans F hF qr (through_trans F hF hru hup),?_⟩
  · intro g hg
    rcases Finset.mem_union.mp hg with hg|hg
    · exact (include_prefix F (Order.lt_succ i).le hr.1).gen _ hg
    obtain ⟨x,hx,rfl⟩ := emem _ hg
    exact (hs.seen _ hx).1
  · obtain ⟨d,hd,off⟩ := hr.1.data
    refine ⟨insert j d,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|h
      · exact ⟨le_rfl,i,rfl⟩
      · exact ⟨(hd k h).1.trans (Order.lt_succ i).le,(hd k h).2⟩
    · intro k hk
      simp only [Finset.mem_insert,not_or] at hk
      exact (ite_eq_right hk.1).trans (off k hk.2)
  · intro k hk
    rcases hk.eq_or_lt with h|h
    · subst k
      rw [top]
      exact hs.checks.2.chain
    have hi := Order.lt_succ_iff.mp h
    rw [(eq _ hi).1]
    exact hr.1.chain k hi
  · intro k
    by_cases h : k = j
    · rw [h,td]; exact hs.typed
    · simpa [q,h] using hr.1.typed k
  · intro k hk v hv
    rcases hk.eq_or_lt with h|h
    · subst k
      rw [top,td]
      exact hc' v (admits_succ F hF (through_trans F hF qr hrc) hv)
    have hi := Order.lt_succ_iff.mp h
    rw [(eq _ hi).1,(eq _ hi).2]
    exact hr.1.valid _ hi v (persist F hF qr hi hv)
  · change Slice.mk (F.nodes q.gens j) (q.data j) = s
    rw [top,td]

/-- Strengthen the prefix enough that a fixed local extension will
lift to a full extension, retaining the earlier traces and block order. -/
theorem ensure_ext (hF : Persistent F) (G : PrefixFilter F i w) {s : Slice A L}
    {q : Plan A L} (hq : InQuotient F i w q) (he : Ext F i w s (last F i q)) :
    ∃ p, Member F i w p ∧ ∀ r, Through F i r p → last F i r = s →
      Through F (Order.succ i) r q := by
  obtain ⟨b,hb,hbq,_⟩ := in_prefix F hF hq
  obtain ⟨c,hc,hc'⟩ := G.moves _ _ he.2.2
  obtain ⟨p,hp,hpb,hpc⟩ := G.directed b c hb hc
  refine ⟨p,hp,?_⟩
  intro r hrp hr k hk
  rcases hk.eq_or_lt with h|h
  · subst k
    subst s
    exact ⟨he.1,he.2.1,fun v hv => hc' v (admits_succ F hF (through_trans F hF hrp hpc) hv)⟩
  exact through_trans F hF hrp (through_trans F hF hpb hbq) k (Order.lt_succ_iff.mp h)

/-- Compatibility in the product over the prefix lifts to compatibility
of the full ground representatives in the quotient. -/
theorem lift_compat (hF : Persistent F) (G : PrefixFilter F i w) {s : Slice A L}
    {q r : Plan A L} (hq : InQuotient F i w q) (hr : InQuotient F i w r)
    (hs : Local F i w s) (hq' : Ext F i w s (last F i q)) (hr' : Ext F i w s (last F i r)) :
    ∃ p, InQuotient F i w p ∧ Through F (Order.succ i) p q ∧ Through F (Order.succ i) p r := by
  obtain ⟨b,hb,hbq⟩ := ensure_ext F hF G hq hq'
  obtain ⟨c,hc,hcr⟩ := ensure_ext F hF G hr hr'
  obtain ⟨u,hu,hub,huc⟩ := G.directed b c hb hc
  obtain ⟨p,hp,hpu,eq⟩ := realize F hF G hs hu
  exact ⟨p,hp,hbq p (through_trans F hF hpu hub) eq,hcr p (through_trans F hF hpu huc) eq⟩


def Below (i : O) (D : DenseFamily A L U) (q : Plan A L) (s : U) :
    Set (Plan A L) :=
  {p | ¬ Compatible F i p q ∨ ∃ r t, Good F (Order.succ i) r ∧
    Through F (Order.succ i) r q ∧ t ≤ s ∧ D r t ∧ Through F i p r}

def DenseOne (i : O) (E : Set (Plan A L)) : Prop :=
  ∀ p, Good F i p → ∃ r, Good F i r ∧ Through F i r p ∧ r ∈ E

/-- Genericity restricted to specified ground sets. No requirement
to meet arbitrary new dense sets occurs here. -/
def Meets (i : O) (w : W) (ground : Set (Set (Plan A L))) : Prop :=
  ∀ E ∈ ground, DenseOne F i E → ∃ p, Member F i w p ∧ p ∈ E

def GroundBelow (i : O) (ground : Set (Set (Plan A L))) (D : DenseFamily A L U) : Prop :=
  ∀ q, Good F (Order.succ i) q → ∀ s, Below F i D q s ∈ ground

theorem below_dense (hF : Persistent F) {D : DenseFamily A L U}
    (hd : Dense F (Order.succ i) D) {q : Plan A L}
    (hq : Good F (Order.succ i) q) (s : U) : DenseOne F i (Below F i D q s) := by
  intro p hp
  by_cases h : Compatible F i p q
  · obtain ⟨v,hv,hvp,hvq⟩ := h
    obtain ⟨z,hz,hzq,hzv⟩ := reduction F hF (Order.lt_succ i).le hq hv hvq
    obtain ⟨r,t,hr,hrz,ht,dr⟩ := hd _ hz s
    obtain ⟨u,hu,hur,_⟩ := restrict F hF (Order.lt_succ i).le hr
    have huz := through_trans F hF hur (through_shrink F (Order.lt_succ i).le hrz)
    exact ⟨u,hu,through_trans F hF huz (through_trans F hF hzv hvp),
      Or.inr ⟨r,t,hr,through_trans F hF hrz hzq,ht,dr,hur⟩⟩
  exact ⟨p,hp,through_self F _ _,Or.inl h⟩

/-- Density in the quotient, with a ground representative from D. -/
theorem quotient_dense (hF : Persistent F) (G : PrefixFilter F i w)
    {ground : Set (Set (Plan A L))} (gen : Meets F i w ground)
    {D : DenseFamily A L U} (definable : GroundBelow F i ground D)
    (hd : Dense F (Order.succ i) D) {x : Slice A L} (hx : Local F i w x) (s : U) :
    ∃ r t, InQuotient F i w r ∧ Ext F i w (last F i r) x ∧ t ≤ s ∧ D r t := by
  obtain ⟨b,hb⟩ := G.nonempty
  obtain ⟨q,hq,_,rfl⟩ := realize F hF G hx hb
  obtain ⟨p,hp,h⟩ := gen _ (definable q hq.1 s) (below_dense F hF hd hq.1 s)
  obtain ⟨c,hc,hcq,_⟩ := in_prefix F hF hq
  obtain ⟨u,hu,hup,huc⟩ := G.directed p c hp hc
  have comp : Compatible F i p q := ⟨u,hu.1,hup,through_trans F hF huc hcq⟩
  obtain ⟨r,t,hr,hrq,ht,dr,hpr⟩ := Or.resolve_left h (fun bad => bad comp)
  have rq : InQuotient F i w r := ⟨hr,admits_succ F hF hpr hp.2⟩
  exact ⟨r,t,rq,ext_last F rq hrq,ht,dr⟩

end Moore.Iteration
