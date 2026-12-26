import Moore.PhiSchedule

/-!
# Boolean names for wide trees, lists and their residual trees

A node carries its height in the first coordinate. Domains and the
non-strict tree order are regular Boolean values. A path is described by
positive decisions dense at every height below its starting condition.
A list entry can be empty; any positive decision for it must start a path.
-/

namespace Moore.PhiTree

open Moore.Branches Moore.FS Moore.Fiber
open Set Cardinal
open Continuum (Value CCC)

abbrev Node := Level × Level
abbrev Label := Node × ℕ
abbrev Field := Node ⊕ Node × Node
abbrev Input (P : Type) [Preorder P] := Field → Value P
abbrev Decision (P : Type) := P → Node → Prop
abbrev Listing (P : Type) := Level → Decision P

theorem nodes_small : #Node ≤ ℵ₁ :=
  Continuum.Iteration.ListName.prod aleph0_lt_aleph_one.le level_card.le level_card.le

theorem labels_small : #Label ≤ ℵ₁ :=
  Continuum.Iteration.ListName.prod aleph0_lt_aleph_one.le nodes_small
    (mk_nat.le.trans aleph0_lt_aleph_one.le)

theorem fields_small : #Field ≤ ℵ₁ := by
  rw [mk_sum,lift_id,lift_id]
  have h := aleph0_lt_aleph_one.{0}.le
  exact (add_le_add nodes_small (Continuum.Iteration.ListName.prod h nodes_small
    nodes_small)).trans_eq (add_eq_self h)

variable {P : Type} [Preorder P] {T : Input P} {L : Listing P}

def Live (T : Input P) (p : P) (x : Node) := (T (.inl x)).atCond p
def Rel (T : Input P) (p : P) (x y : Node) := (T (.inr (x,y))).atCond p

theorem Live.down {p q : P} {x : Node} (h : Live T p x) (l : q ≤ p) : Live T q x :=
  (T _).down l h

theorem Rel.down {p q : P} {x y : Node} (h : Rel T p x y) (l : q ≤ p) : Rel T q x y :=
  (T _).down l h

structure TreeLaw (T : Input P) : Prop where
  refl : ∀ {p x}, Live T p x → Rel T p x x
  dom : ∀ {p x y}, Rel T p x y → Live T p x ∧ Live T p y
  mono : ∀ {p x y}, Rel T p x y → x.1 ≤ y.1
  trans : ∀ {p x y z}, Rel T p x y → Rel T p y z → Rel T p x z
  unique : ∀ {p x y z}, Rel T p x z → Rel T p y z → x.1 = y.1 → x = y
  pred : ∀ {p x}, Live T p x → ∀ i ≤ x.1, ∃ q ≤ p, ∃ y, y.1 = i ∧ Rel T q y x

theorem TreeLaw.compare (h : TreeLaw T) {p : P} {x y z : Node}
    (u : Rel T p x z) (v : Rel T p y z) (le : x.1 ≤ y.1) : Rel T p x y := by
  apply (T (.inr (x,y))).regular
  intro q l
  obtain ⟨r,hr,w,he,hw⟩ := h.pred ((h.dom v).1.down l) _ le
  have eq := h.unique (h.trans hw (v.down (hr.trans l))) (u.down (hr.trans l)) he
  subst w
  exact ⟨r,hr,hw⟩

structure Path (T : Input P) (b : P) (D : Decision P) : Prop where
  down : ∀ {p q x}, p ≤ b → q ≤ p → D p x → D q x
  dense : ∀ p ≤ b, ∀ i, ∃ q ≤ p, ∃ x : Node, x.1 = i ∧ D q x
  live : ∀ {p x}, p ≤ b → D p x → Live T p x
  chain : ∀ {p x y}, p ≤ b → D p x → D p y → x.1 ≤ y.1 → Rel T p x y

theorem Path.unique {b : P} {D : Decision P} (d : Path T b D) (h : TreeLaw T)
    {p : P} {x y : Node} (l : p ≤ b) (u : D p x) (v : D p y) (e : x.1 = y.1) : x = y :=
  h.unique (d.chain l u v e.le) (h.refl (d.live l v)) e

/-- A list of partial paths which exhausts all branch names locally. -/
structure Complete (T : Input P) (L : Listing P) : Prop where
  entry : ∀ i p x, L i p x → Path T p (L i)
  cover : ∀ b D, Path T b D → ∃ p ≤ b, ∃ i, ∀ q ≤ p, ∀ x, D q x → L i q x

def Survives (T : Input P) (L : Listing P) (p : P) (x : Node) :=
  Live T p x ∧ ∀ i < x.1, ∀ q ≤ p, ¬ L i q x

theorem Survives.down {p q : P} {x : Node} (h : Survives T L p x) (l : q ≤ p) :
    Survives T L q x :=
  ⟨h.1.down l,fun i hi r hr => h.2 i hi r (hr.trans l)⟩

/-- Countable ordinals provide the local numbering of predecessors. -/
noncomputable def residual (h : TreeLaw T) (L : Listing P) : NamedTree P Node :=
  let code (i : Level) := (Set.countable_iff_exists_injOn.mp (segment_countable i)).choose
  { active := Survives T L
    below := Rel T
    active_down := fun l u => u.down l
    below_down := fun l u => u.down l
    linear := by
      intro p x y z u v
      exact ⟨p,le_rfl,(le_total x.1 y.1).imp (h.compare u v) (h.compare v u)⟩
    number := fun p x z n => Rel T p x z ∧ code z.1 x.1 = n
    decide := fun u => ⟨_,le_rfl,_,u,rfl⟩
    unique := by
      rintro p q x y z n ⟨u,hx⟩ ⟨v,hy⟩ ⟨r,a,b⟩
      have inj : InjOn (code z.1) (Iic z.1) :=
        (Set.countable_iff_exists_injOn.mp (segment_countable z.1)).choose_spec
      exact h.unique (u.down a) (v.down b) (inj (h.mono u) (h.mono v) (hx.trans hy.symm)) }

theorem Complete.residual_small (h : TreeLaw T) (list : Complete T L) (cc : CCC P) :
    (residual h L).SmallChains := by
  classical
  intro C chain
  let S := {x | ∃ p, C p x}
  by_contra hu
  have un : Uncountable S := subtype_uncountable hu
  choose p hp using fun x : S => x.property
  have active (q x) (m : C q x) : Survives T L q x := chain.1 q x m
  have lin (q x y) (a : C q x) (b : C q y) :
      ∃ r ≤ q, Rel T r x y ∨ Rel T r y x := by
    by_cases e : x = y
    · subst y
      exact ⟨q,le_rfl,Or.inl (h.refl (active q x a).1)⟩
    exact chain.2.2 q x y a b e
  have level (i : Level) : {x : S | x.val.1 = i}.Countable := by
    by_contra hn
    have := subtype_uncountable hn
    obtain ⟨x,y,ne,q,u,v⟩ := ccc_pair cc (fun x : {x : S | x.val.1 = i} => p x.val)
    have a := chain.2.1 _ q _ u (hp x)
    have b := chain.2.1 _ q _ v (hp y)
    obtain ⟨r,l,m⟩ := lin q _ _ a b
    apply ne
    apply Subtype.ext
    apply Subtype.ext
    have e : x.val.val.1 = y.val.val.1 := x.property.trans y.property.symm
    rcases m with m|m
    · exact h.unique m (h.refl ((active q _ b).1.down l)) e
    · exact h.unique (h.refl ((active q _ a).1.down l)) m e
  obtain ⟨b,hb⟩ := large_cone cc p
  have high (q : P) (l : q ≤ b) (i : Level) : ∃ r ≤ q, ∃ x : Node, i < x.1 ∧ C r x := by
    by_contra! no
    apply hb _ l
    apply ((segment_countable i).biUnion fun j _ => level j).mono
    rintro x ⟨r,u,v⟩
    have cx := chain.2.1 _ r _ v (hp x)
    exact mem_iUnion₂.mpr ⟨x.val.1,le_of_not_gt (fun hi => no r u _ hi cx),rfl⟩
  let D (q : P) (x : Node) := ∃ z, C q z ∧ Rel T q x z
  have path : Path T b D := by
    constructor
    · rintro q r x _ l ⟨z,m,hz⟩
      exact ⟨z,chain.2.1 q r z l m,hz.down l⟩
    · intro q l i
      obtain ⟨r,u,z,m,c⟩ := high q l i
      obtain ⟨s,v,x,ex,hx⟩ := h.pred (active _ _ c).1 i m.le
      exact ⟨s,v.trans u,x,ex,z,chain.2.1 _ _ _ v c,hx⟩
    · rintro q x _ ⟨z,_,hz⟩
      exact (h.dom hz).1
    · rintro q x y _ ⟨z,m,hz⟩ ⟨w,n,hw⟩ le
      apply (T (.inr (x,y))).regular
      intro r u
      obtain ⟨s,v,o⟩ := lin r _ _ (chain.2.1 _ _ _ u m) (chain.2.1 _ _ _ u n)
      refine ⟨s,v,?_⟩
      rcases o with o|o
      · exact h.compare (h.trans (hz.down (v.trans u)) o) (hw.down (v.trans u)) le
      · exact h.compare (hz.down (v.trans u)) (h.trans (hw.down (v.trans u)) o) le
  obtain ⟨q,l,i,listed⟩ := list.cover b D path
  obtain ⟨r,u,x,hi,m⟩ := high q l i
  have survive := active r x m
  exact survive.2 i hi r le_rfl (listed r u x ⟨x,m,h.refl survive.1⟩)

end Moore.PhiTree
