import Moore.BlockSmall
import Moore.StageBridge
import Moore.IterationContinuum

/-!
The block component of the iteration language. One finite alphabet and
one bounded partial order are shared by all stages. At a fixed stage the
order is independent of the prefix world. The only varying part of the
block validity test is a finite set of bits of the scheduled words.
-/
namespace Moore.Mixed.Block
open Branches Cardinal Set Traces
open Continuum (Cohen Index)
open scoped Classical
noncomputable section
universe u w

variable {T : Template} {Idx V S J : Type} {A : Type u} {W : Type w}
  {τ : Cardinal.{0}}

/-- A ground list of paths and orders. A single index may also be used
as a default for irrelevant ordinals beyond the length of the iteration. -/
structure Table (T : Template) (Idx S : Type) where
  stage : O → S
  paths : S → Idx → Branch T.tree
  sides : ∀ s i n d, T.AlongTree (paths s i) n d

namespace Table
variable (C : Table T Idx S)

def eval (x : S × Raw Idx V) := value (C.paths x.1) x.2

/-- Only values of raw labels are used, even for inadmissible labels.
Thus no powerset bound on the ambient value type is required. -/
abbrev OrderSpace (V : Type) := ↥(range (C.eval (V := V)))

instance : OrderTop (C.OrderSpace V) where
  top := ⟨⊤,⟨C.stage 0,blank⟩,blank_value _⟩
  le_top _ := show _ ≤ (⊤ : Values Idx V) from le_top

def interpret (k : O) (r : Raw Idx V) : C.OrderSpace V :=
  ⟨value (C.paths (C.stage k)) r,(C.stage k,r),rfl⟩

theorem interpret_blank (k : O) : C.interpret k (blank : Raw Idx V) = ⊤ :=
  Subtype.ext (blank_value _)

theorem space_size (inf : ℵ₁ ≤ τ) (stages : #S ≤ τ) (cards : #Idx ≤ τ)
    (bits : #V ≤ τ) : #(C.OrderSpace V) ≤ τ :=
  mk_range_le.trans (Continuum.Iteration.ListName.prod
    (aleph0_lt_aleph_one.le.trans inf) stages (raw_size inf cards bits))

end Table

def pack (r : Raw Idx V) : Option (Alphabet J Idx V) :=
  if r = blank then none else some (.inr r)

def unpack : Option (Alphabet J Idx V) → Raw Idx V
  | some (.inr r) => r
  | _ => blank

@[simp] theorem unpack_pack (r : Raw Idx V) :
    unpack (pack r : Option (Alphabet J Idx V)) = r := by
  by_cases h : r = blank <;> simp [pack,unpack,h]

def Allowed (D : Plan T Idx) (d : Option (Alphabet J Idx V)) :=
  pack (unpack d) = d ∧ Valid D (unpack d)

theorem allowed_empty (D : Plan T Idx) : Allowed D (none : Option (Alphabet J Idx V)) :=
  ⟨ite_eq_left rfl,valid_blank D⟩

theorem allowed_pack (D : Plan T Idx) (r : Raw Idx V) :
    Allowed D (pack r : Option (Alphabet J Idx V)) ↔ Valid D r := by
  simp [Allowed]

structure Program (T : Template) (Idx S J V : Type) (A : Type u) (W : Type w) where
  table : Table T Idx S
  words : O → W → Idx → Word
  frame : Traces.Frame A
  shape : O → Set A → Prop
  admits : O → W → Iteration.Plan A (Alphabet J Idx V) → Prop
  named : O → J → Prop
  read : O → W → J → Set A → Set A → Prop

namespace Program
variable (F : Program T Idx S J V A W)

def plan (k : O) (w : W) : Plan T Idx where
  schedule := F.words k w
  path := F.table.paths (F.table.stage k)
  sides := F.table.sides (F.table.stage k)

def language : Iteration.Language A (Alphabet J Idx V) W (F.table.OrderSpace V) where
  toFrame := F.frame
  shape := F.shape
  admits := F.admits
  named k d := Sum.elim (F.named k) (fun _ => False) d
  read k w d := Sum.elim (F.read k w) (fun _ _ _ => False) d
  allowed k w := Allowed (F.plan k w)
  block k _ d := F.table.interpret k (unpack d)
  blankOk k w := allowed_empty (F.plan k w)
  blankTop k _ := F.table.interpret_blank k

theorem absolute (k : O) (w w' : W) (d : Option (Alphabet J Idx V)) :
    F.language.block k w d = F.language.block k w' d := rfl

theorem local_bits (k : O) (w w' : W) (d : Option (Alphabet J Idx V))
    (same : ∀ u ∈ sites (unpack d), F.words k w u.1 u.2 = F.words k w' u.1 u.2) :
    F.language.allowed k w d ↔ F.language.allowed k w' d :=
  and_congr_right' (valid_local (F.plan k w) (unpack d) (F.words k w') same)

theorem alphabet_lists (inf : ℵ₁ ≤ τ) (ladders : #J ≤ τ) (cards : #Idx ≤ τ)
    (bits : #V ≤ τ) :
    Iteration.Lists τ (univ : Set (Alphabet J Idx V)) :=
  ⟨_,alphabet_size inf ladders cards bits,id,fun x _ => ⟨x,rfl⟩⟩

def label {k : O} {w : W} (y : Small (F.plan k w) V) : Option (Alphabet J Idx V) :=
  pack y.raw

theorem allowed {k : O} {w : W} (y : Small (F.plan k w) V) :
    F.language.allowed k w (F.label y) :=
  (allowed_pack _ _).mpr y.ok

theorem allBlocks {k : O} {w : W} (d : Option (Alphabet J Idx V))
    (hd : F.language.allowed k w d) : ∃ y : Small (F.plan k w) V, F.label y = d :=
  ⟨⟨unpack d,hd.2⟩,hd.1⟩

theorem label_order {k : O} {w : W} (y z : Small (F.plan k w) V) :
    y ≤ z ↔ F.language.block k w (F.label y) ≤ F.language.block k w (F.label z) := by
  change y ≤ z ↔ F.table.interpret k (unpack (pack y.raw : Option (Alphabet J Idx V))) ≤
    F.table.interpret k (unpack (pack z.raw : Option (Alphabet J Idx V)))
  rw [unpack_pack,unpack_pack]
  rfl

theorem label_inj {k : O} {w : W} :
    Function.Injective (F.label (k := k) (w := w)) := by
  intro y z h
  have eq := congrArg unpack h
  exact Small.ext (by simpa only [label,unpack_pack] using eq)

/-- The refinement is uniform in the prefix world. It also works for
the empty label and if removing the Cohen component leaves an empty name. -/
theorem refine (k : O) (d : Option (Alphabet J Idx V)) (r : Cohen V Bool)
    (hr : r ≤ (unpack d).bits) :
    ∃ e : Option (Alphabet J Idx V), (unpack e).bits = r ∧
      ∀ w, F.language.allowed k w d → F.language.allowed k w e ∧
        F.language.block k w e ≤ F.language.block k w d := by
  let a := {(unpack d) with bits := r}
  refine ⟨pack a,by rw [unpack_pack],?_⟩
  intro w hw
  refine ⟨(allowed_pack _ _).mpr ?_,?_⟩
  · exact ⟨hw.2.branch,hw.2.unique,hw.2.color,hw.2.safe⟩
  · change F.table.interpret k (unpack (pack a : Option (Alphabet J Idx V))) ≤
      F.table.interpret k (unpack d)
    rw [unpack_pack]
    exact ⟨le_rfl,le_rfl,hr⟩

def firstCohen (G : Program T Idx S J (Index τ × ℕ) A W)
    :
    Iteration.FirstCohen G.language τ where
  bits d := (unpack d).bits
  mono _ _ _ _ _ h := h.2.2
  refine := G.refine (Order.succ 0)

section Bridge
open Ordinal Reading
variable {X Z H : Type} [PartialOrder X] [OrderBot X]
  {a b c i : O} {hc : ω₁ < c} {K : Key} {w : W}
  {P : Successor.Stage X Z H a b hc K}

/-- The remaining inputs to a full quotient view. They exactly describe
the node, element, and ladder sorts. No block fields are required. -/
structure Site (i : O) (w : W) (P : Successor.Stage X Z H a b hc K) where
  node : X → Set A
  injective : ∀ x y, x ≠ ⊥ → y ≠ ⊥ → node x = node y → x = y
  available : ∀ x, x ≠ ⊥ → Iteration.Available F.language i w (node x)
  allNodes : ∀ z, Iteration.Available F.language i w z → ∃ x, x ≠ ⊥ ∧ node x = z
  below : ∀ x y, x ≠ ⊥ → y ≠ ⊥ → (x < y ↔ F.frame.Below (Order.succ i) (node x) (node y))
  height : ∀ x, x ≠ ⊥ → F.frame.height (node x) = (P.ht x).toOrd.val
  item : Z ↪ A
  level : ∀ d, item d ∈ F.frame.H (Order.succ i)
  allItems : ∀ d ∈ F.frame.H (Order.succ i), ∃ t, item t = d
  contains : ∀ d x, x ≠ ⊥ → (item d ∈ node x ↔ d ∈ P.body x)
  names : H ↪ J
  named : ∀ t, F.named (Order.succ i) (names t)
  allNames : ∀ l, F.named (Order.succ i) l → ∃ t, names t = l
  reads : ∀ t x y, x ≠ ⊥ → x < y →
    (F.read (Order.succ i) w (names t) (node y) (node x) ↔
      Pass (P.label t) a b hc (P.node x) (P.node y) (P.target y))

def view (s : F.Site i w P) :
    Iteration.View F.language i w P (Small (F.plan (Order.succ i) w) V) where
  node := s.node
  injective := s.injective
  available := s.available
  allNodes := s.allNodes
  below := s.below
  height := s.height
  item := s.item
  level := s.level
  allItems := s.allItems
  contains := s.contains
  label := ⟨fun t => .inl (s.names t),fun _ _ h => s.names.injective (Sum.inl.inj h)⟩
  named := s.named
  allLabels := by
    rintro (l|l) h
    · obtain ⟨t,rfl⟩ := s.allNames l h
      exact ⟨t,rfl⟩
    · exact False.elim h
  reads := s.reads
  block := F.label
  allowed := F.allowed
  allBlocks := F.allBlocks
  order := F.label_order

end Bridge

end Program
end
end Moore.Mixed.Block
