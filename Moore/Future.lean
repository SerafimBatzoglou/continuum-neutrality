import Moore.BlockSignals
import Mathlib.Data.Fintype.Sum

/-!
A finite product on unused tagged paths. A tag records the stage, slot,
bit number and side. A product at a cut can be used as the auxiliary
factor at every strictly earlier successor. The new factors are all on
one active list and the old factors are on later lists.
-/
namespace Moore.Mixed.Block
open Set Cardinal Ordinal Branches Traces
open Continuum (CCC Index)
noncomputable section

variable {T : Template} {Idx S V D : Type} {θ τ : Cardinal.{0}}

/-- The input is a family of actual designated branches of the template
with given orders on their two sides. -/
structure Designated (T : Template) (D : Type) where
  path : D ↪ Branch T.tree
  trees : ∀ a n d, T.AlongTree (path a) n d
  roots : ∀ a n d, Nonempty ↥(T.along (path a) n d)
  normal : ∀ a n d x α, ∃ y, (trees a n d).tree.rel x y ∧ α ≤ (trees a n d).tree.ht y
  split : ∀ a n d, Split (trees a n d).tree
  joint : ∀ (J : Type) [Finite J] (f : J → D × ℕ × Bool), Function.Injective f →
    CCC ((j : J) → Node (trees (f j).1 (f j).2.1 (f j).2.2).tree)

/-- Any finite list of distinct ground coordinates. Including the empty
list permits a common proof for the case without auxiliary trees. -/
abbrev Side (S Idx : Type) := S × (Idx × ℕ) × Bool

structure Bundle (S Idx : Type) where
  (slots : Type)
  [fin : Finite slots]
  key : slots ↪ Side S Idx

attribute [instance] Bundle.fin

namespace Bundle
variable (U : Bundle S Idx)

def Unused (time : S → O) (α : O) : Prop := ∀ j, α ≤ time (U.key j).1

theorem earlier {time : S → O} {α i : O} (h : U.Unused time α) (l : i ≤ α) :
    U.Unused time i := fun j => l.trans (h j)

def empty : Bundle S Idx := ⟨Empty,⟨Empty.elim,fun x => Empty.elim x⟩⟩

theorem empty_unused (time : S → O) (α : O) :
    (empty : Bundle S Idx).Unused time α := fun j => Empty.elim j

end Bundle

namespace Table
variable (C : Table T Idx S)

abbrev factor (k : Side S Idx) := Node (C.sides k.1 k.2.1.1 k.2.1.2 k.2.2).tree
abbrev product (U : Bundle S Idx) := (j : U.slots) → C.factor (U.key j)

/-- The single hypothesis at cut α is the ccc of all finite products
from the unused lists. -/
def Independent (time : S → O) (α : O) : Prop :=
  ∀ U : Bundle S Idx, U.Unused time α → CCC (C.product U)

/-- The stage and type assumptions are ground properties of the table. -/
structure Assignments (time : S → O) (length : O) : Prop where
  active : ∀ i < length, time (C.stage (Order.succ i)) = i
  distinct : Function.Injective (fun x : S × Idx => C.paths x.1 x.2)
  roots : ∀ t k n d, Nonempty ↥(T.along (C.paths t k) n d)
  normal : ∀ t k n d x α, ∃ y, (C.sides t k n d).tree.rel x y ∧
    α ≤ (C.sides t k n d).tree.ht y
  split : ∀ t k n d, Split (C.sides t k n d).tree

/-- In the ground universe all sides, including the first list, are unused. -/
structure Scheduled (time : S → O) (length : O) : Prop extends C.Assignments time length where
  initial : C.Independent time 0

variable {C} {time : S → O} {length i : O}

theorem Assignments.row_roots (h : C.Assignments time length) (k : O) (words : Idx → Word) :
    Roots (C.row k words) :=
  fun _ => h.roots _ _ _ _

theorem Assignments.row_normal (h : C.Assignments time length) (k : O) (words : Idx → Word) :
    Positive.Normal (pos (C.row k words)) :=
  fun _ _ _ => h.normal _ _ _ _ _ _

theorem Assignments.row_split (h : C.Assignments time length) (k : O) (words : Idx → Word) :
    ∀ u, Split (neg (C.row k words) u) :=
  fun _ => h.split _ _ _ _

theorem Independent.products (h : C.Independent time i)
    (active : time (C.stage (Order.succ i)) = i)
    (U : Bundle S Idx) (late : U.Unused time (Order.succ i)) (words : Idx → Word) :
    Products (C.row (Order.succ i) words) (C.product U) := by
  intro J inst u b inj
  let t := C.stage (Order.succ i)
  let current (j : J) : Side S Idx := (t,u j,b j)
  have off (x : U.slots) (y : J) : U.key x ≠ current y := by
    intro e
    have a : time (U.key x).1 = i := (congrArg (fun a => time a.1) e).trans active
    exact (Order.lt_succ i).not_ge ((late x).trans_eq a)
  let names : (U.slots ⊕ J) → Side S Idx := Sum.elim U.key current
  have distinct : Function.Injective names := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (U.key.injective e)
    · exact (off x y e).elim
    · exact (off y x e.symm).elim
    · exact congrArg Sum.inr (inj (congrArg Prod.snd e))
  let _ := Fintype.ofFinite U.slots
  let _ := Fintype.ofFinite J
  let Z : Bundle S Idx := ⟨U.slots ⊕ J,⟨names,distinct⟩⟩
  have live : Z.Unused time i := by
    change ∀ x : U.slots ⊕ J, i ≤ time (names x).1
    rintro (x|x)
    · exact (Order.le_succ _).trans (late x)
    · exact active.ge
  apply FS.ccc_of_pair
  intro I inst' f
  let g (a : I) : C.product Z
    | Sum.inl x => (f a).1 x
    | Sum.inr x => (f a).2 x
  obtain ⟨a,c,ne,r,ra,rc⟩ := Fiber.ccc_pair (h Z live) g
  exact ⟨a,c,ne,(fun x => r (Sum.inl x),fun x => r (Sum.inr x)),
    ⟨fun x => ra (Sum.inl x),fun x => ra (Sum.inr x)⟩,
    ⟨fun x => rc (Sum.inl x),fun x => rc (Sum.inr x)⟩⟩

theorem Independent.mixed_ccc (h : C.Independent time i)
    (scheduled : C.Assignments time length) (hi : i < length)
    (U : Bundle S Idx) (late : U.Unused time (Order.succ i)) (words : Idx → Word) :
    CCC (Small (C.row (Order.succ i) words) V × C.product U) :=
  finite_ccc _ (scheduled.row_roots _ _) (scheduled.row_split _ _)
    (h.products (scheduled.active i hi) U late words)

theorem Independent.unit_ccc (h : C.Independent time i)
    (scheduled : C.Assignments time length) (hi : i < length) (words : Idx → Word) :
    CCC (Small (C.row (Order.succ i) words) V × Unit) := by
  apply FS.ccc_of_pair
  intro I inst f
  let e : C.product Bundle.empty := fun j => Empty.elim j
  have cc := h.mixed_ccc (V := V) scheduled hi Bundle.empty (Bundle.empty_unused _ _) words
  obtain ⟨a,c,ne,r,ra,rc⟩ := Fiber.ccc_pair cc (fun j => ((f j).1,e))
  exact ⟨a,c,ne,(r.1,()),⟨ra.1,le_rfl⟩,⟨rc.1,le_rfl⟩⟩

end Table

namespace Designated
variable (H : Designated T D)

def table (atLevel : O → S) (slot : S × Idx ↪ D) : Table T Idx S where
  stage := atLevel
  paths t k := H.path (slot (t,k))
  sides t k := H.trees (slot (t,k))

theorem scheduled (atLevel : O → S) (slot : S × Idx ↪ D) (time : S → O)
    (length : O) (active : ∀ i < length, time (atLevel (Order.succ i)) = i) :
    (H.table atLevel slot).Scheduled time length := by
  refine ⟨⟨active,H.path.injective.comp slot.injective,
    fun t k => H.roots (slot (t,k)),fun t k => H.normal (slot (t,k)),
    fun t k => H.split (slot (t,k))⟩,?_⟩
  intro U _
  let e (x : Side S Idx) : D × ℕ × Bool := (slot (x.1,x.2.1.1),x.2.1.2,x.2.2)
  apply H.joint U.slots (e ∘ U.key)
  have inj : Function.Injective e := by
    rintro ⟨t,⟨k,n⟩,b⟩ ⟨u,⟨l,m⟩,d⟩ eq
    obtain ⟨p,q,r⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (slot.injective p)
    exact Prod.ext rfl (Prod.ext (Prod.ext rfl q) r)
  exact inj.comp U.key.injective

theorem allocate (positive : 0 < θ.ord) (inf : ℵ₀ ≤ τ) (le : θ ≤ τ) (many : τ ≤ #D) :
    ∃ C : Table T (Index τ) (Index θ),
      C.Scheduled (fun j => j.toOrd.val) θ.ord ∧
      ∀ j k, ∃ d, C.paths j k = H.path d := by
  have size := Continuum.Iteration.ListName.prod inf ((mk_ord_toType θ).le.trans le)
    (mk_ord_toType τ).le
  obtain ⟨slot⟩ : Nonempty (Index θ × Index τ ↪ D) := (le_def _ _).mp (size.trans many)
  let f (k : O) : Index θ :=
    if h : Ordinal.pred k < θ.ord then ToType.mk ⟨Ordinal.pred k,h⟩ else ToType.mk ⟨0,positive⟩
  refine ⟨H.table f slot,H.scheduled f slot _ _ ?_,fun j k => ⟨slot (j,k),rfl⟩⟩
  intro i hi
  simp [f,ToType.toOrd,hi]

end Designated
end
end Moore.Mixed.Block
