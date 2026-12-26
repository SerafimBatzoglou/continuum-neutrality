import Moore.Readout
import Moore.Second
import Moore.Block

/-!
Final interpretation. The finite chain order is used only for the
specific requests below. Higher cuts need not still be regular when
the resulting filtration and its values are interpreted.
-/
namespace Moore
noncomputable section
open Ordinal Set Reading Successor

namespace Successor.Stage

variable {X A J : Type} [PartialOrder X] [OrderBot X]
variable {a b c : Ordinal.{0}} {hc : ω₁ < c} {K : Key}
variable (P : Stage X A J a b hc K) {G : Set (Step X A J)}

def requirePoint (x : X) (v : c.ToType) (q : Step X A J) : Prop :=
  ∃ p ∈ q.nodes, p < x ∧ P.stamp v ∈ q.dec p

def requireTest (x : X) (j : J) (q : Step X A J) : Prop :=
  x ∈ q.nodes ∧ ∃ t < P.ht x, (j,t) ∈ q.tests x

def Below (q : Step X A J) (U : Step X A J → Prop) : Prop :=
  ∀ r, Valid P.frame r → Ext r q → ∃ s, Valid P.frame s ∧ Ext s r ∧ U s

theorem point_dense (q : Step X A J) (x : X) (hx : x ∈ q.nodes) (h : x ≠ ⊥)
    (v : c.ToType) (hv : v ∈ P.node x) : P.Below q (P.requirePoint x v) :=
  fun _ hr ext => decoration_dense hr (ext.nodes hx) h ((P.proj x v).mp hv)

theorem test_dense_below (q : Step X A J) (x : X) (hx : x ∈ q.nodes)
    (h : x ≠ ⊥) (j : J) : P.Below q (P.requireTest x j) := by
  intro r hr ext
  obtain ⟨s,hs,e,u⟩ := P.request_test hr (ext.nodes hx) h j
  exact ⟨s,hs,e,e.nodes (ext.nodes hx),u⟩

/-- The cover requirements come from the trace through a model
containing a prescribed ground object. -/
theorem meets_of_ground (filt : Filtered P.frame G)
    (cover : ∀ z, ∃ q ∈ G, ∃ x ∈ q.nodes, x ≠ ⊥ ∧ z ∈ P.node x)
    (ground : Set (Step X A J → Prop))
    (points : ∀ x v, P.requirePoint x v ∈ ground)
    (tests : ∀ x j, P.requireTest x j ∈ ground)
    (generic : ∀ q ∈ G, ∀ U ∈ ground, P.Below q U → ∃ r ∈ G, U r) : P.Meets G := by
  refine ⟨filt,?_,?_,?_⟩
  · intro z
    obtain ⟨q,hq,x,hx,ne,hz⟩ := cover z
    exact ⟨x,⟨ne,q,hq,hx⟩,hz⟩
  · rintro x ⟨ne,q,hq,hx⟩ z hz
    exact generic q hq _ (points x z) (P.point_dense q x hx ne z hz)
  · rintro x ⟨ne,q,hq,hx⟩ j
    exact generic q hq _ (tests x j) (P.test_dense_below q x hx ne j)

end Successor.Stage

namespace Run
open Mixed

/-- Each row in the final universe contains the finite-chain generic
and the mixed block generic from the very same stage. -/
structure Row (T : Template) (K : Type) where
  addr : Address
  ha : ω₁ < addr.1.toOrd.val
  hb : addr.1.toOrd.val < addr.2.1.toOrd.val
  hc : addr.2.1.toOrd.val < addr.2.2.toOrd.val
  X : Type
  A : Type
  J : Type
  [order : PartialOrder X]
  [bottom : OrderBot X]
  stage : Stage X A J addr.1.toOrd.val addr.2.1.toOrd.val (ha.trans (hb.trans hc)) T.key
  steps : Set (Stage.Step X A J)
  meet : stage.Meets steps
  plan : Mixed.Block.Plan T K
  V : Type
  block : Set (Mixed.Block.Conditions plan Unit V)
  selects : Mixed.Block.Meets plan block

namespace Row
variable {T : Template} {K : Type} (R : Row T K)

local instance : PartialOrder R.X := R.order
local instance : OrderBot R.X := R.bottom

theorem seen (j : R.J) {C : LadderTable} (same : SameLadders (R.stage.label j) C) :
    Seen T C := by
  exact ⟨R.addr,R.ha,R.hb,R.hc,_,R.X,R.A,R.J,R.order,R.bottom,R.stage,R.steps,R.meet,j,same⟩

theorem writes (k : K) : Block T (R.plan.schedule k) :=
  Mixed.Block.generic R.plan R.selects k

end Row
end Run
end
end Moore
