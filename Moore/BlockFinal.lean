import Moore.Recipe
import Moore.BlockArchive

/-!
Conditional interface check for the recursively chosen catalogues. A single family
of final conditions determines all the prefix worlds, scheduled words,
and quotient families. The arithmetic and catalogue surjections are ground-only inputs.
For the actual outer-model implication, use Archive.literal.
-/
namespace Moore.Coding.Data.Bounds.PlanData
open Iteration Traces Ordinal Set Cardinal
open Continuum (Index)
open scoped Classical
noncomputable section

universe u
variable {θ τ : Cardinal.{0}} {A : Type u} {T : Template} {M : Data A T θ τ}
  {U : Presentation M.order θ.ord} (z : PlanData M U)
  (G : Set (Cond _ U)) (j : Index θ)

def prefixSet := (z.project j).map.proj '' G
abbrev world := imageOf M.base (z.earlier j) (z.prefixSet G j)
def words (k : Index τ) (n : ℕ) : Bool :=
  decide (∃ p ∈ z.prefixSet G j, ((z.book j).book k n).atCond p)

abbrev plan := M.table.row (Order.succ j.toOrd.val) (z.words G j)

def BitSet (k : Index τ) (n : ℕ) : Set (Cond _ U) :=
  {p | let x := (z.book j).book k n
       let q := (z.project j).map.proj p
       x.atCond q ∨ x.no.atCond q}

theorem bit_dense (k : Index τ) (n : ℕ) (p : Cond _ U) :
    ∃ q ≤ p, q ∈ z.BitSet j k n := by
  let π := (z.project j).map
  let x := (z.book j).book k n
  obtain ⟨q,hq,d⟩ := x.casesAt (π.proj p)
  obtain ⟨r,hr,rq⟩ := π.lift p q hq
  exact ⟨r,hr,d.imp (x.down rq) (x.no.down rq)⟩

theorem prefix_matches (k : Index τ) :
    Log.WordMatches (z.prefixSet G j) (z.words G j k) (decisions ((z.book j).book k)) :=
  fun _ => decide_eq_true_iff

theorem final_matches (h : M.Bounds) (k : Index τ) :
    Log.WordMatches G (z.words G j k) ((z.log h).real j k) := by
  intro n
  rw [z.prefix_matches G j k n]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,d⟩
    exact ⟨p,hp,d⟩
  · rintro ⟨p,hp,d⟩
    exact ⟨_,mem_image_of_mem _ hp,d⟩

theorem active (p : Cond _ U) (hp : p ∈ G) :
    M.order.admits (Order.succ j.toOrd.val) (z.world G j) p.plan :=
  ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hp),
    (M.base.through M.record _ _ _).mp ((z.project j).down p)⟩

/-- The two kinds of requests made directly of the final family. -/
structure Final : Prop where
  live : G.Nonempty
  link : DirectedOn (· ≥ ·) G
  bit : ∀ j k n, (∀ p, ∃ q ≤ p, q ∈ z.BitSet j k n) → ∃ p ∈ G, p ∈ z.BitSet j k n
  cover : ∀ (j : Index θ) x, x ∈ M.order.H (Order.succ j.toOrd.val) →
    (∀ p, ∃ q ≤ p, q ∈ Visits.contains U j.toOrd.val x) →
      ∃ p ∈ G, p ∈ Visits.contains U j.toOrd.val x

variable {z G j}
namespace Final
variable (f : z.Final G) (j : Index θ)

include f in
theorem link_prefix : DirectedOn (· ≥ ·) (z.prefixSet G j) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  obtain ⟨r,hr,rp,rq⟩ := f.link _ hp _ hq
  exact ⟨_,mem_image_of_mem _ hr,(z.project j).map.mono rp,(z.project j).map.mono rq⟩

include f in
theorem directed : M.base.Directed M.record j.toOrd.val (z.world G j) :=
  directed_image M.base (z.earlier j) (f.live.image _) (f.link_prefix j)

include f in
theorem agrees : M.table.Agrees M.base (Order.succ j.toOrd.val)
    (fun q : Cond _ (z.earlier j) => q.plan) (z.book j) (z.world G j) (z.words G j) := by
  apply M.table.decisions M.base M.record (z.book j) (f.link_prefix j) _ (z.prefix_matches G j)
  intro k n
  obtain ⟨p,hp,m⟩ := f.bit j k n (z.bit_dense j k n)
  exact ⟨_,mem_image_of_mem _ hp,m⟩

end Final

/-- Geometry of the prefix stage and evaluation of the ladder labels.
The ground labels themselves are those on the designated side of the sum. -/
structure LocalData (z : PlanData M U) (G : Set (Cond _ U)) (j : Index θ) where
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
  site : M.table.Site M.base M.record j.toOrd.val (z.world G j) stage
  reads : ∀ x l, site.label x = .inl l → Log.TableMatches (z.prefixSet G j)
    (stage.label x) (decisions ((z.book j).catalog l))
  root : Mixed.Block.Roots (z.plan G j)
  normal : Mixed.Positive.Normal (Mixed.Block.pos (z.plan G j))

namespace LocalData
variable (R : z.LocalData G j) (f : z.Final G)
local instance : PartialOrder R.X := R.porder
local instance : OrderBot R.X := R.bot

def view (f : z.Final G) :
    View M.order j.toOrd.val (z.world G j) R.stage (Mixed.Block.Small (z.plan G j) (Bits τ)) :=
  M.table.view M.base M.record (toPlan := fun q : Cond _ (z.earlier j) => q.plan)
    (b := z.book j) (fun _ _ => rfl) (congrArg Signals.accepts (z.eq j))
    (f.directed j) (f.agrees j) R.site

theorem matching (h : M.Bounds) (l : Index τ) (live : (z.log h).live j l) :
    ∃ x : R.J, Log.TableMatches G (R.stage.label x) ((z.log h).entry j l) := by
  have named : (M.record (Order.succ j.toOrd.val)).named (.inl l) := by
    rw [z.eq j]
    exact live
  obtain ⟨x,hx⟩ := R.site.allLabels _ named
  refine ⟨x,?_⟩
  intro δ lim n ξ
  rw [R.reads x l hx δ lim n ξ]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,d⟩
    exact ⟨p,hp,d⟩
  · rintro ⟨p,hp,d⟩
    exact ⟨_,mem_image_of_mem _ hp,d⟩

/-- Only local cones pertaining to these four families of requests
are used. The world and the quotient are projections of the very same G. -/
structure Generic (R : z.LocalData G j) (f : z.Final G) where
  ground : Set (Set (Iteration.Plan A (Labels τ)))
  points : ∀ x y, (R.view f).need (R.stage.requirePoint x y) ∈ ground
  tests : ∀ x l, (R.view f).need (R.stage.requireTest x l) ∈ ground
  heights : ∀ u α, (R.view f).ask (Mixed.Block.high (z.plan G j) u α) ∈ ground
  colors : ∀ u x, (R.view f).ask (Mixed.Block.painted (z.plan G j) u x) ∈ ground
  hit : ∀ q ∈ Visits.segment U G j.toOrd.val, ∀ E ∈ ground,
    InCone M.order j.toOrd.val (z.world G j) q E →
      ∃ r ∈ Visits.segment U G j.toOrd.val, r ∈ E

def row (models : Rich M.order θ.ord) (gen : R.Generic f) : Run.Row T (Index τ) :=
  View.finish (addr := R.addr) R.ha R.hb R.hc (R.view f) M.persistent
    (M.base.filter M.record (f.directed j))
    (Visits.from_segment U G (Order.succ_le_of_lt j.toOrd.property)
      f.live f.link (z.active G j) gen.ground gen.hit)
    (Visits.covers U G (Order.succ_le_of_lt j.toOrd.property) models (f.cover j))
    R.root R.normal gen.points gen.tests gen.heights gen.colors

end LocalData

/-- Ground storage. This packages the two pieces used by Archive.literal.
The proof of level density and the log of positive relations are saved
before interpreting a final family. -/
def store (z : PlanData M U) (h : M.Bounds) (models : Rich M.order θ.ord) :
    Archive M.order (Cond _ U) (Index θ) × Log (Cond _ U) (Index θ) (Index τ) :=
  ⟨Archive.store U models (fun j => j.toOrd.val)
    (fun j => Order.succ_le_of_lt j.toOrd.property),z.log h⟩

def LocalData.archiveRow (Y : z.LocalData G j) (h : M.Bounds)
    (models : Rich M.order θ.ord) (f : z.Final G) :
    (z.store h models).1.Row (z.store h models).2 G T j where
  world := z.world G j
  filter := M.base.filter M.record (f.directed j)
  active := z.active G j
  addr := Y.addr
  ha := Y.ha
  hb := Y.hb
  hc := Y.hc
  X := Y.X
  Z := Y.Z
  J := Y.J
  porder := Y.porder
  bot := Y.bot
  stage := Y.stage
  plan := z.plan G j
  V := Bits τ
  view := Y.view f
  roots := Y.root
  normal := Y.normal
  words := z.final_matches G j h
  ladders := Y.matching h

/-- A conditional consistency check of the interfaces in one universe.
This is not an assertion that all the premises hold in the extension.
The separate interpretation theorem is Iteration.Archive.literal. -/
theorem literal (h : M.Bounds) (models : Rich M.order θ.ord)
    (f : z.Final G) (data : ∀ j : Index θ, z.LocalData G j)
    (gen : ∀ j, (data j).Generic f) (coverage : (z.log h).Coverage G) :
    Syntax.Holds Syntax.psi := by
  have saved : (z.store h models).1.Final G := ⟨f.live,f.link,f.cover⟩
  exact Archive.literal saved (fun j => (data j).archiveRow h models f)
    (fun j => ⟨(gen j).ground,(gen j).points,(gen j).tests,
      (gen j).heights,(gen j).colors,(gen j).hit⟩) coverage

end
end Moore.Coding.Data.Bounds.PlanData
