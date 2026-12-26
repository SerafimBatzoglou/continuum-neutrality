import Moore.BlockWorld

/-!
Both readouts from the same directed family in the successor quotient.
Only the prescribed families over the prefix world need to be met.
The point and test sets are dense below conditions containing their node.
-/
namespace Moore.Iteration
open Traces Set Ordinal Reading Successor
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {X Z J Y : Type} [PartialOrder X] [OrderBot X]
  [Preorder Y] {a b c : O} {hc : ω₁ < c} {K : Key}
  {F : Language A L W B} {i : O} {w : W} {P : Stage X Z J a b hc K}
  {G : Set (Plan A L)}

/-- Relative density inside the successor quotient. -/
def InCone (F : Language A L W B) (i : O) (w : W)
    (q : Plan A L) (E : Set (Plan A L)) :=
  ∀ r, InQuotient F i w r → Through F (Order.succ i) r q →
    ∃ t, InQuotient F i w t ∧ Through F (Order.succ i) t r ∧ t ∈ E

structure Visits (F : Language A L W B) (i : O) (w : W) (G : Set (Plan A L))
    (ground : Set (Set (Plan A L))) : Prop where
  live : G.Nonempty
  valid : ∀ q ∈ G, InQuotient F i w q
  link : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, Through F (Order.succ i) r p ∧ Through F (Order.succ i) r q
  hit : ∀ q ∈ G, ∀ E ∈ ground, InCone F i w q E → ∃ r ∈ G, r ∈ E

namespace View
variable (V : View F i w P Y) {ground : Set (Set (Plan A L))}

def steps (G : Set (Plan A L)) : Set (Stage.Step X Z J) :=
  {d | ∃ q ∈ G, ∃ y, Successor.Valid P.frame d ∧ V.code d y = last F i q}

def blocks (G : Set (Plan A L)) : Set Y :=
  {y | ∃ q ∈ G, ∃ d, Successor.Valid P.frame d ∧ V.code d y = last F i q}

def need (U : Stage.Step X Z J → Prop) : Set (Plan A L) :=
  {q | ∃ d y, Successor.Valid P.frame d ∧ V.code d y = last F i q ∧ U d}

def ask (E : Set Y) : Set (Plan A L) :=
  {q | ∃ d y, Successor.Valid P.frame d ∧ V.code d y = last F i q ∧ y ∈ E}

/-- An old list with extra inert tests can be used when lifting two
representatives simultaneously. -/
theorem decode_below {s : Slice A L} {d old a : Stage.Step X Z J} {y : Y}
    (hd : V.Decoded s d old) (ha : Successor.Valid P.frame a)
    (sub : ∀ x, a.tests x ⊆ old.tests x)
    (h : Ext F i w s (V.code a y)) : Successor.Ext d a := by
  constructor
  · intro x hx
    apply (hd.nodes x).mpr
    by_cases ne : x = ⊥
    · exact Or.inl ne
    exact Or.inr (h.1 ⟨x,hx,ne,rfl⟩)
  · exact fun x hx t m => (hd.dec _ _).mpr (h.2.1.1 ⟨x,hx,t,m,rfl⟩)
  · intro x hx t ht
    by_cases ne : x = ⊥
    · simp [ne,ha.noTest] at ht
    apply (hd.tests _ ne _).mpr
    by_cases lt : t.2 < P.ht x
    · exact Or.inl (h.2.1.2 ⟨x,hx,ne,t,ht,lt,rfl⟩)
    exact Or.inr ⟨sub x ht,lt⟩

theorem directed (hF : Persistent F) (h : Visits F i w G ground) :
    Filtered P.frame (V.steps G) ∧ DirectedOn (· ≥ ·) (V.blocks G) := by
  have joint {p q} (hp : p ∈ G) (hq : q ∈ G) {d e : Stage.Step X Z J} {y z}
      (hd : Successor.Valid P.frame d) (he : Successor.Valid P.frame e)
      (dp : V.code d y = last F i p) (eq : V.code e z = last F i q) :
      (∃ f ∈ V.steps G, Successor.Ext f d ∧ Successor.Ext f e) ∧
      (∃ x ∈ V.blocks G, x ≤ y ∧ x ≤ z) := by
    obtain ⟨r,hr,rp,rq⟩ := h.link p hp q hq
    have ar := h.valid _ hr
    have localR := local_last F hF ar
    have u := ext_last F ar rp
    have v := ext_last F ar rq
    rw [← dp] at u
    rw [← eq] at v
    let old : Stage.Step X Z J := ⟨∅,fun _ => ∅,fun x => d.tests x ∪ e.tests x⟩
    obtain ⟨f,df⟩ := V.decode localR old
    obtain ⟨x,hx⟩ := V.allBlocks _ localR.checks.1
    have hf := V.decoded_valid localR df
    have code := V.decoded_code localR df hx
    refine ⟨⟨f,⟨r,hr,x,hf,code⟩,V.decode_below df hd (fun _ => Finset.subset_union_left) u,
      V.decode_below df he (fun _ => Finset.subset_union_right) v⟩,
      ⟨x,⟨r,hr,f,hf,code⟩,?_,?_⟩⟩
    · rw [V.order,hx]
      exact u.2.2
    · rw [V.order,hx]
      exact v.2.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨_,_,_,hd,_⟩
    exact hd
  · rintro d ⟨_,hp,y,hd,dp⟩ e ⟨_,hq,z,he,eq⟩
    exact (joint hp hq hd he dp eq).1
  · rintro y ⟨_,hp,d,hd,dp⟩ z ⟨_,hq,e,he,eq⟩
    exact (joint hp hq hd he dp eq).2

theorem extend_code (hF : Persistent F) (pref : PrefixFilter F i w)
    {q : Plan A L} (hq : InQuotient F i w q)
    {d : Stage.Step X Z J} {y} (hd : Successor.Valid P.frame d)
    (ext : Ext F i w (V.code d y) (last F i q)) :
    ∃ r, InQuotient F i w r ∧ Through F (Order.succ i) r q ∧ V.code d y = last F i r := by
  obtain ⟨p,hp,all⟩ := ensure_ext F hF pref hq ext
  obtain ⟨r,hr,rp,eq⟩ := realize F hF pref (V.code_valid hd y) hp
  exact ⟨r,hr,all r rp eq,eq.symm⟩

theorem need_dense (hF : Persistent F) (pref : PrefixFilter F i w)
    {q : Plan A L} {d : Stage.Step X Z J} {y} (hd : Successor.Valid P.frame d)
    (eq : V.code d y = last F i q)
    {U : Stage.Step X Z J → Prop} (dense : P.Below d U) :
    InCone F i w q (V.need U) := by
  intro r hr rq
  have e := ext_last F hr rq
  rw [← eq] at e
  obtain ⟨a,x,ha,ad,_,ae⟩ := V.represents_ext (local_last F hF hr) e hd
  obtain ⟨b,hb,ba,h⟩ := dense a ha ad
  have below := V.code_ext ba (le_refl x)
  rw [ae] at below
  obtain ⟨t,ht,tr,eqt⟩ := V.extend_code hF pref hr hb below
  exact ⟨t,ht,tr,b,x,hb,eqt,h⟩

theorem ask_dense (hF : Persistent F) (pref : PrefixFilter F i w)
    {E : Set Y} (dense : ∀ y, ∃ x ≤ y, x ∈ E) (q : Plan A L) :
    InCone F i w q (V.ask E) := by
  intro r hr _
  obtain ⟨d,y,hd,eq⟩ := V.represents (local_last F hF hr)
  obtain ⟨x,xy,hx⟩ := dense y
  have below := V.code_ext (Successor.Ext.refl d) xy
  rw [eq] at below
  obtain ⟨t,ht,tr,eqt⟩ := V.extend_code hF pref hr hd below
  exact ⟨t,ht,tr,d,x,hd,eqt,hx⟩

/-- Coverage by elements of H at this stage. The ground-model density
proof is Iteration.cover_level. -/
def Covers (F : Language A L W B) (i : O) (G : Set (Plan A L)) : Prop :=
  ∀ x ∈ F.H (Order.succ i), ∃ q ∈ G, ∃ z ∈ (last F i q).nodes, x ∈ z

theorem stage_meets (hF : Persistent F) (pref : PrefixFilter F i w)
    (h : Visits F i w G ground) (cov : Covers F i G)
    (points : ∀ x z, V.need (P.requirePoint x z) ∈ ground)
    (tests : ∀ x j, V.need (P.requireTest x j) ∈ ground) :
    P.Meets (V.steps G) := by
  have hit {d : Stage.Step X Z J} (m : d ∈ V.steps G)
      {U : Stage.Step X Z J → Prop} (old : V.need U ∈ ground) (dense : P.Below d U) :
      ∃ r ∈ V.steps G, U r := by
    obtain ⟨q,hq,y,hd,eq⟩ := m
    obtain ⟨t,ht,r,z,hr,et,u⟩ := h.hit q hq _ old (V.need_dense hF pref hd eq dense)
    exact ⟨r,⟨t,ht,z,hr,et⟩,u⟩
  have filt := (V.directed hF h).1
  refine ⟨filt,?_,?_,?_⟩
  · intro z
    obtain ⟨q,hq,x,hx,m⟩ := cov _ (V.level (P.stamp z))
    obtain ⟨d,y,hd,e⟩ := V.represents (local_last F hF (h.valid _ hq))
    rw [← e] at hx
    obtain ⟨a,ha,ne,rfl⟩ := hx
    exact ⟨a,⟨ne,d,⟨q,hq,y,hd,e⟩,ha⟩,(P.proj a z).mpr ((V.contains _ _ ne).mp m)⟩
  · rintro x ⟨ne,d,m,hd⟩ z hz
    exact hit m (points x z) (P.point_dense d x hd ne z hz)
  · rintro x ⟨ne,d,m,hd⟩ j
    exact hit m (tests x j) (P.test_dense_below d x hd ne j)

open Mixed.Block
variable {T : Template} {Idx U : Type} {R : Mixed.Block.Plan T Idx}
  (Bv : View F i w P (Small R U))

/-- Pull back the actual finite labels, never arbitrary off-support
assignments in iteration conditions. -/
def fullBlock (G : Set (Plan A L)) : Set (Full R U) :=
  compress R ⁻¹' Bv.blocks G

theorem block_meets (hF : Persistent F) (pref : PrefixFilter F i w)
    (h : Visits F i w G ground) (root : Roots R)
    (normal : Mixed.Positive.Normal (pos R))
    (heights : ∀ k α, Bv.ask (high R k α) ∈ ground)
    (colors : ∀ k x, Bv.ask (painted R k x) ∈ ground) :
    Mixed.Block.Meets R (Bv.fullBlock G) := by
  have hit {E : Set (Small R U)} (old : Bv.ask E ∈ ground) (dense : DenseOpen E) :
      ∃ y ∈ Bv.blocks G, y ∈ E := by
    obtain ⟨p,hp⟩ := h.live
    obtain ⟨q,hq,d,y,hd,e,m⟩ := h.hit p hp _ old (Bv.ask_dense hF pref dense.1 p)
    exact ⟨y,⟨q,hq,d,hd,e⟩,m⟩
  constructor
  · intro p hp q hq
    obtain ⟨y,_,yp,yq⟩ := (Bv.directed hF h).2 _ hp _ hq
    exact (equiv_compat R root).mp ⟨y,yp,yq⟩
  · intro k α
    obtain ⟨_,m,p,hp,rfl⟩ := hit (heights k α) (high_dense R root normal k α)
    exact ⟨p,m,hp⟩
  · intro k x
    obtain ⟨_,m,p,hp,rfl⟩ := hit (colors k x) (painted_dense R root k x)
    exact ⟨p,m,hp⟩

/-- The two projections give the actual data of one final row. -/
def finish {addr : Address} (ha : ω₁ < addr.1.toOrd.val)
    (hb : addr.1.toOrd.val < addr.2.1.toOrd.val)
    (hc : addr.2.1.toOrd.val < addr.2.2.toOrd.val)
    {stage : Stage X Z J addr.1.toOrd.val addr.2.1.toOrd.val
      (ha.trans (hb.trans hc)) T.key}
    (V : View F i w stage (Small R U))
    (hF : Persistent F) (pref : PrefixFilter F i w) (h : Visits F i w G ground)
    (cov : Covers F i G) (root : Roots R) (normal : Mixed.Positive.Normal (pos R))
    (points : ∀ x z, V.need (stage.requirePoint x z) ∈ ground)
    (tests : ∀ x j, V.need (stage.requireTest x j) ∈ ground)
    (heights : ∀ k α, V.ask (high R k α) ∈ ground)
    (colors : ∀ k x, V.ask (painted R k x) ∈ ground) : Run.Row T Idx where
  addr := addr
  ha := ha
  hb := hb
  hc := hc
  X := X
  A := Z
  J := J
  stage := stage
  steps := V.steps G
  meet := V.stage_meets hF pref h cov points tests
  plan := R
  V := U
  block := V.fullBlock G
  selects := V.block_meets hF pref h root normal heights colors

end View

namespace Visits
variable {α : O} (U : Presentation F α) (g : Set (Cond _ U))

/-- All ground representatives of the initial segment of the final family. -/
def segment (i : O) : Set (Plan A L) :=
  {q | Good F (Order.succ i) q ∧ ∃ p ∈ g, Through F (Order.succ i) p.plan q}

theorem from_segment (hi : Order.succ i ≤ α) (live : g.Nonempty)
    (directed : DirectedOn (· ≥ ·) g)
    (active : ∀ p ∈ g, F.admits (Order.succ i) w p.plan)
    (ground : Set (Set (Plan A L)))
    (hit : ∀ q ∈ segment U g i, ∀ E ∈ ground, InCone F i w q E →
      ∃ r ∈ segment U g i, r ∈ E) :
    Visits F i w (segment U g i) ground := by
  refine ⟨?_,?_,?_,hit⟩
  · obtain ⟨p,hp⟩ := live
    obtain ⟨q,hq,_,pq⟩ := restrict F U.persistent hi p.good
    exact ⟨q,hq,p,hp,pq⟩
  · rintro q ⟨hq,p,hp,pq⟩
    exact ⟨hq,persist F U.persistent pq le_rfl (active _ hp)⟩
  · rintro q ⟨_,p,hp,pq⟩ r ⟨_,t,ht,tr⟩
    obtain ⟨u,hu,up,ut⟩ := directed p hp t ht
    obtain ⟨v,hv,vu,uv⟩ := restrict F U.persistent hi u.good
    have ext {p : Cond _ U} {q} (l : u ≤ p) (m : Through F (Order.succ i) p.plan q) :=
      through_trans F U.persistent vu
        (through_trans F U.persistent (through_shrink F hi l) m)
    exact ⟨v,⟨hv,u,hu,uv⟩,ext up pq,ext ut tr⟩

def contains (i : O) (x : A) : Set (Cond _ U) :=
  {p | ∃ z ∈ F.nodes p.plan.gens (Order.succ i), x ∈ z}

theorem covers (hi : Order.succ i ≤ α) (models : Rich F α)
    (hit : ∀ x ∈ F.H (Order.succ i), (∀ p, ∃ q ≤ p, q ∈ contains U i x) →
      ∃ p ∈ g, p ∈ contains U i x) : View.Covers F i (segment U g i) := by
  intro x hx
  obtain ⟨p,hp,z,hz,m⟩ := hit x hx (cover_level U models i hi hx)
  obtain ⟨q,hq,qp,pq⟩ := restrict F U.persistent hi p.good
  exact ⟨q,⟨hq,p,hp,pq⟩,z,(qp _ le_rfl).1 hz,m⟩

end Visits
end
end Moore.Iteration
