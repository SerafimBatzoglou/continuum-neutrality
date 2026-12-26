import Moore.Places

/-!
Constructing the stage over a fixed set of available nodes. The facts
needed about their cuts are local statements, insensitive to subsequent
collapse of the higher regular cardinals.
-/
namespace Moore.Coding
open Traces Set Cardinal Ordinal Reading Iteration
open Reading.Check (index index_val)
open Continuum (Index)
noncomputable section
universe u

structure CodingOf {A : Type u} (s : Set A) where
  carrier : Type
  elem : carrier ↪ A
  range_eq : range elem = s

theorem reindex {τ : Cardinal.{0}} {A : Type u} {s : Set A} (l : Lists τ s) :
    Nonempty (CodingOf s) := by
  classical
  obtain ⟨V,_,f,sub⟩ := l
  choose g e using (fun x : s => sub x.property)
  let Y : Set V := range g
  let a : Y → A := fun y => f y.val
  have inj : Function.Injective a := by
    rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ h
    have xy : x = y := Subtype.ext ((e x).symm.trans (h.trans (e y)))
    subst y
    rfl
  refine ⟨Y,⟨a,inj⟩,?_⟩
  ext x
  constructor
  · rintro ⟨⟨_,⟨y,rfl⟩⟩,rfl⟩
    change f (g y) ∈ s
    rw [e]
    exact y.property
  · intro h
    exact ⟨⟨_,mem_range_self ⟨x,h⟩⟩,e _⟩

namespace CodingOf
variable {A : Type u} {s : Set A} (E : CodingOf s)

theorem mem (x : E.carrier) : E.elem x ∈ s :=
  E.range_eq.le (mem_range_self x)

theorem onto (x : A) (h : x ∈ s) : ∃ y, E.elem y = x :=
  show x ∈ range E.elem from E.range_eq.symm ▸ h

end CodingOf

namespace Data
variable {θ τ : Cardinal.{0}} {A : Type u} {T : Template}

structure Facts (M : Data A T θ τ) (i : O) (s : Set (Set A)) : Prop where
  level : ∀ x ∈ s, x ⊆ M.frame.H (Order.succ i)
  small : ∀ x ∈ s, x.Countable
  height : ∀ x ∈ s, M.frame.height x < ω₁
  limit : ∀ x ∈ s, Order.IsSuccLimit (M.frame.height x)
  initial : ∀ x ∈ s, otp (M.node i x) ω₁ = M.frame.height x ∧ InitialMu (M.node i x)
  present : ∀ x ∈ s, ∀ C : LadderTable,
    Presents (oscillation C (M.cuts i).a (M.cuts i).b (M.cuts i).c (M.cuts i).hc)
      (M.node i x) (M.target (M.frame.height x)) T.key
  pair : ∀ x ∈ s, ∀ y ∈ s, M.frame.Below (Order.succ i) x y → ∀ C, GoodLadder C →
    PairOK C (M.cuts i).a (M.cuts i).b (M.node i x) (M.node i y)

variable {M : Data A T θ τ} {i : O} {s : Set (Set A)}

theorem facts {G : Skolem.Geometry M.order} (a : M.aligned G i)
    (t : Targets T.key M.target) (ok : ∀ x ∈ s, OnLevel G i x) : Facts M i s :=
  ⟨fun x h => (ok x h).level,fun x h => (ok x h).small,
    fun x h => (ok x h).count.trans_eq (ord_aleph 1),fun x h => (ok x h).limit,
    fun x h => (ok x h).starts,fun x h => (ok x h).presents t,
    fun x h y k l _ => (ok x h).pair (ok y k) l a⟩

structure Platform (M : Data A T θ τ) (i : O) (s : Set (Set A)) where
  level : CodingOf (M.frame.H (Order.succ i))
  actual : CodingOf s
  facts : Facts M i s
  stamp : ∀ j : (M.cuts i).c.ToType, M.frame.obj j.toOrd.val ∈ M.frame.H (Order.succ i)

namespace Platform
variable (P : Platform M i s)

structure Point where
  val : P.actual.carrier

def read (x : P.Point) := P.actual.elem x.val

theorem inj : Function.Injective P.read := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg Point.mk (P.actual.elem.injective h)

instance : PartialOrder P.Point where
  le x y := x = y ∨ M.frame.Below (Order.succ i) (P.read x) (P.read y)
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro x y z (rfl|h) (rfl|k)
    · exact Or.inl rfl
    · exact Or.inr k
    · exact Or.inr h
    · exact Or.inr (M.frame.below_trans h k)
  le_antisymm := by
    rintro x y (h|h) (k|k) <;> first | exact h | exact k.symm | exact (h.1.not_ge k.1.le).elim

theorem strict (x y : P.Point) :
    x < y ↔ M.frame.Below (Order.succ i) (P.read x) (P.read y) :=
  ⟨fun t => Or.resolve_left t.le t.ne,fun h =>
    lt_of_le_of_ne (Or.inr h) (fun e => h.1.ne (congrArg _ (congrArg P.read e)))⟩

abbrev X := WithBot P.Point
def body : P.X → Set A := WithBot.recBotCoe ∅ P.read

@[simp] theorem bot : P.body ⊥ = ∅ := rfl
@[simp] theorem coe (x : P.Point) : P.body x = P.read x := rfl

theorem known {x : P.X} (ne : x ≠ ⊥) : P.body x ∈ s := by
  obtain ⟨x,rfl⟩ := WithBot.ne_bot_iff_exists.mp ne
  exact P.actual.mem x.val

theorem below {x y : P.X} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    x < y ↔ M.frame.Below (Order.succ i) (P.body x) (P.body y) := by
  obtain ⟨x,rfl⟩ := WithBot.ne_bot_iff_exists.mp hx
  obtain ⟨y,rfl⟩ := WithBot.ne_bot_iff_exists.mp hy
  exact WithBot.coe_lt_coe.trans (P.strict x y)

def ht (x : P.X) := index (M.frame.height (P.body x))

theorem ht_eq {x : P.X} (hx : x ≠ ⊥) :
    (P.ht x).toOrd.val = M.frame.height (P.body x) :=
  index_val (P.facts.height _ (P.known hx))

theorem inc (empty : M.frame.height ∅ = 0) : StrictMono P.ht := by
  intro x y lt
  have hy := (bot_lt_iff_ne_bot.mp (bot_le.trans_lt lt))
  apply ToType.mk.symm.lt_iff_lt.mp
  change (P.ht x).toOrd.val < (P.ht y).toOrd.val
  rw [P.ht_eq hy]
  by_cases hx : x = ⊥
  · rw [hx,ht,bot,empty,index_val (omega_pos 1)]
    exact (P.facts.limit _ (P.known hy)).bot_lt
  rw [P.ht_eq hx]
  exact ((P.below hx hy).mp lt).1

theorem mono : Monotone P.body := by
  intro x y le
  rcases le.eq_or_lt with rfl|lt
  · exact Subset.rfl
  by_cases hx : x = ⊥
  · rw [hx,bot]; exact empty_subset _
  have hy := bot_lt_iff_ne_bot.mp (bot_le.trans_lt lt)
  exact ((P.below hx hy).mp lt).2.2.1

def stampCode (j : (M.cuts i).c.ToType) := (P.level.onto _ (P.stamp j)).choose
theorem stamp_eq (j : (M.cuts i).c.ToType) :
    P.level.elem (P.stampCode j) = M.frame.obj j.toOrd.val :=
  (P.level.onto _ (P.stamp j)).choose_spec

variable {J : Type} (empty : M.frame.height ∅ = 0)
    (lad : J → LadderTable) (good : ∀ j, GoodLadder (lad j))

def stage (empty : M.frame.height ∅ = 0) (lad : J → LadderTable)
    (good : ∀ j, GoodLadder (lad j)) :
    Successor.Stage P.X P.level.carrier J (M.cuts i).a (M.cuts i).b (M.cuts i).hc T.key where
  body x := P.level.elem ⁻¹' (P.body x)
  mono := fun _ _ le => preimage_mono (P.mono le)
  stamp := P.stampCode
  label := lad
  ht := P.ht
  inc := P.inc empty
  node x := M.node i (P.body x)
  proj x j := by
    change M.frame.obj j.toOrd.val ∈ P.body x ↔ P.level.elem (P.stampCode j) ∈ P.body x
    rw [P.stamp_eq]
  count _ hx := M.node_count _ (P.facts.small _ (P.known hx))
  initial _ hx := (P.facts.initial _ (P.known hx)).2
  align _ hx := (P.ht_eq hx).trans (P.facts.initial _ (P.known hx)).1.symm
  pair j x y hx lt := by
    have hy := bot_lt_iff_ne_bot.mp (bot_le.trans_lt lt)
    exact P.facts.pair _ (P.known hx) _ (P.known hy) ((P.below hx hy).mp lt) _ (good j)
  target x := M.target (M.frame.height (P.body x))
  present j x hx := P.facts.present _ (P.known hx) (lad j)
  ladders j x hx := by
    obtain ⟨eq,h⟩ := P.facts.initial _ (P.known hx)
    exact good j _ h.1 (eq.symm ▸ P.facts.limit _ (P.known hx))

theorem body_inj {x y : P.X} (hx : x ≠ ⊥) (hy : y ≠ ⊥)
    (eq : P.body x = P.body y) : x = y := by
  obtain ⟨x,rfl⟩ := WithBot.ne_bot_iff_exists.mp hx
  obtain ⟨y,rfl⟩ := WithBot.ne_bot_iff_exists.mp hy
  exact congrArg (fun a : P.Point => (a : P.X)) (P.inj eq)

theorem body_onto {x : Set A} (hx : x ∈ s) : ∃ y : P.X, y ≠ ⊥ ∧ P.body y = x := by
  obtain ⟨v,e⟩ := P.actual.onto _ hx
  exact ⟨↑(Point.mk v : P.Point),WithBot.coe_ne_bot,e⟩

theorem contains {x : P.X} (v : P.level.carrier) :
    P.level.elem v ∈ P.body x ↔ v ∈ (P.stage empty lad good).body x := Iff.rfl

end Platform
end Data
end
end Moore.Coding
