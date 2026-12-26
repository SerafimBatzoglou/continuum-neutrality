import Moore.BlockVisit

/-!
Interpretation of a fixed archive. The order, projections to raw plans,
and log of positive relations are supplied as data. In particular the
interpretation theorem does not reconstruct a language by choosing new
books in the final universe. The proof of level density is stored once.
-/
namespace Moore.Iteration
open Traces Set Ordinal
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {P S K : Type} [Preorder P] {T : Template} {α : O}

/-- Stage indices and raw records use a fixed ground vocabulary. No size
or regularity properties of the index types occur in the readout. -/
structure Archive (F : Language A L W B) (P S : Type) [Preorder P] where
  length : O
  level : S → O
  below : ∀ j, Order.succ (level j) ≤ length
  persistent : Persistent F
  record : P → Plan A L
  good : ∀ p, Good F length (record p)
  mono : ∀ p q, p ≤ q → Through F length (record p) (record q)
  dense : ∀ j x, x ∈ F.H (Order.succ (level j)) → ∀ p, ∃ q ≤ p,
    ∃ y ∈ F.nodes (record q).gens (Order.succ (level j)), x ∈ y

namespace Archive

/-- A ground construction only. This is the sole place where richness is used. -/
def store (U : Presentation F α) (models : Rich F α) (level : S → O)
    (below : ∀ j, Order.succ (level j) ≤ α) : Archive F (Cond _ U) S where
  length := α
  level := level
  below := below
  persistent := U.persistent
  record := Cond.plan
  good := Cond.good
  mono _ _ h := h
  dense j _ hx := cover_level U models _ (below j) hx

variable (R : Archive F P S) (G : Set P) (j : S)

def contains (x : A) : Set P :=
  {p | ∃ y ∈ F.nodes (R.record p).gens (Order.succ (R.level j)), x ∈ y}

def segment : Set (Plan A L) :=
  {q | Good F (Order.succ (R.level j)) q ∧
    ∃ p ∈ G, Through F (Order.succ (R.level j)) (R.record p) q}

structure Final : Prop where
  live : G.Nonempty
  link : DirectedOn (· ≥ ·) G
  hit : ∀ j x, x ∈ F.H (Order.succ (R.level j)) →
    (∀ p, ∃ q ≤ p, q ∈ R.contains j x) → ∃ q ∈ G, q ∈ R.contains j x

variable {R G}
theorem Final.covers (f : R.Final G) : View.Covers F (R.level j) (R.segment G j) := by
  intro x hx
  obtain ⟨p,hp,y,hy,m⟩ := f.hit j x hx (R.dense j x hx)
  obtain ⟨q,hq,qp,pq⟩ := restrict F R.persistent (R.below j) (R.good p)
  exact ⟨q,⟨hq,p,hp,pq⟩,y,(qp _ le_rfl).1 hy,m⟩

theorem Final.visits (f : R.Final G) {w : W}
    (active : ∀ p ∈ G, F.admits (Order.succ (R.level j)) w (R.record p))
    (ground : Set (Set (Plan A L)))
    (hit : ∀ q ∈ R.segment G j, ∀ E ∈ ground, InCone F (R.level j) w q E →
      ∃ r ∈ R.segment G j, r ∈ E) :
    Visits F (R.level j) w (R.segment G j) ground := by
  refine ⟨?_,?_,?_,hit⟩
  · obtain ⟨p,hp⟩ := f.live
    obtain ⟨q,hq,_,pq⟩ := restrict F R.persistent (R.below j) (R.good p)
    exact ⟨q,hq,p,hp,pq⟩
  · rintro q ⟨hq,p,hp,pq⟩
    exact ⟨hq,persist F R.persistent pq le_rfl (active _ hp)⟩
  · rintro q ⟨_,p,hp,pq⟩ r ⟨_,t,ht,tr⟩
    obtain ⟨u,hu,up,ut⟩ := f.link p hp t ht
    obtain ⟨v,hv,vu,uv⟩ := restrict F R.persistent (R.below j) (R.good u)
    have ext {p : P} {q} (l : u ≤ p) (m : Through F (Order.succ (R.level j)) (R.record p) q) :=
      through_trans F R.persistent vu
        (through_trans F R.persistent (through_shrink F (R.below j) (R.mono _ _ l)) m)
    exact ⟨v,⟨hv,u,hu,uv⟩,ext up pq,ext ut tr⟩

/-- Interpretations in a prefix world. Only the names used in the log
are compared with the chosen words and ladder tables. -/
structure Row (R : Archive F P S) (D : Log P S K) (G : Set P) (T : Template) (j : S) where
  world : W
  filter : PrefixFilter F (R.level j) world
  active : ∀ p ∈ G, F.admits (Order.succ (R.level j)) world (R.record p)
  addr : Address
  ha : ω₁ < addr.1.toOrd.val
  hb : addr.1.toOrd.val < addr.2.1.toOrd.val
  hc : addr.2.1.toOrd.val < addr.2.2.toOrd.val
  X : Type
  Z : Type
  (J : Type)
  [porder : PartialOrder X]
  [bot : OrderBot X]
  stage : Successor.Stage X Z J addr.1.toOrd.val addr.2.1.toOrd.val (ha.trans (hb.trans hc)) T.key
  plan : Mixed.Block.Plan T K
  V : Type
  view : View F (R.level j) world stage (Mixed.Block.Small plan V)
  roots : Mixed.Block.Roots plan
  normal : Mixed.Positive.Normal (Mixed.Block.pos plan)
  words : ∀ k, Log.WordMatches G (plan.schedule k) (D.real j k)
  ladders : ∀ l, D.live j l → ∃ x : J, Log.TableMatches G (stage.label x) (D.entry j l)

variable {j} {D : Log P S K}

namespace Row
variable (Y : R.Row D G T j)
local instance : PartialOrder Y.X := Y.porder
local instance : OrderBot Y.X := Y.bot

/-- Meeting precisely the specified prefix-world families in the
successor quotient. Each density proof is supplied by BlockVisit. -/
structure Generic where
  ground : Set (Set (Plan A L))
  points : ∀ x z, Y.view.need (Y.stage.requirePoint x z) ∈ ground
  tests : ∀ x l, Y.view.need (Y.stage.requireTest x l) ∈ ground
  heights : ∀ k δ, Y.view.ask (Mixed.Block.high Y.plan k δ) ∈ ground
  colors : ∀ k x, Y.view.ask (Mixed.Block.painted Y.plan k x) ∈ ground
  hit : ∀ q ∈ R.segment G j, ∀ E ∈ ground, InCone F (R.level j) Y.world q E →
    ∃ r ∈ R.segment G j, r ∈ E

def finish (f : R.Final G) (gen : Y.Generic) : Run.Row T K :=
  View.finish (addr := Y.addr) Y.ha Y.hb Y.hc Y.view R.persistent Y.filter
    (f.visits j Y.active gen.ground gen.hit) (f.covers j)
    Y.roots Y.normal gen.points gen.tests gen.heights gen.colors

end Row

/-- This final-universe implication does not use any ground cardinal
arithmetic or an enumeration of all possible names. -/
theorem literal (f : R.Final G) (rows : ∀ j, R.Row D G T j)
    (gen : ∀ j, (rows j).Generic) (coverage : D.Coverage G) :
    Syntax.Holds Syntax.psi :=
  D.literal G coverage (fun j => (rows j).finish f (gen j))
    ⟨fun j => (rows j).words,fun j => (rows j).ladders⟩

end Archive
end
end Moore.Iteration
