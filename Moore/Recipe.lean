import Moore.RowCode
import Moore.BlockWorld
import Moore.BlockRawCC
import Moore.HullCardinals

/-!
Actual stage rule. A left label identifies a ladder name. A right
label is a finite condition in the mixed tree block with Cohen bits.
-/
namespace Moore.Coding
open Traces Set Cardinal Ordinal Reading Iteration
open Continuum (Index)
noncomputable section

abbrev Bits (τ : Cardinal.{0}) := Index τ × ℕ
abbrev Labels (τ : Cardinal.{0}) := Mixed.Block.Alphabet (Index τ) (Index τ) (Bits τ)

structure Cuts where
  a : O
  b : O
  c : O
  hc : ω₁ < c

universe u
variable {θ τ : Cardinal.{0}} {A : Type u} {T : Template}

structure Data (A : Type u) (T : Template) (θ τ : Cardinal.{0}) where
  table : Mixed.Block.Table T (Index τ) (Index θ)
  frame : Frame A
  shape : O → Set A → Prop
  cuts : O → Cuts
  target : O → Word

theorem size (le : ℵ₁ ≤ τ) : Lists τ (univ : Set (Labels τ)) := by
  have h := aleph0_lt_aleph_one.le.trans le
  have len : # (Index τ) ≤ τ := (mk_ord_toType _).le
  refine ⟨Labels τ,Mixed.Block.alphabet_size le len len
    (Continuum.Iteration.ListName.prod h len (mk_nat.le.trans h)),id,?_⟩
  exact fun x _ => ⟨x,rfl⟩

namespace Data
variable (M : Data A T θ τ)

abbrev base := M.table.skeleton (J := Index τ) (V := Bits τ) M.frame M.shape

def node (i : O) (x : Set A) : Set (M.cuts i).c.ToType :=
  {j | M.frame.obj j.toOrd.val ∈ x}

def trial (i : O) (d : Mark) (y x : Set A) :=
  Mark.Yes d (M.cuts i).a (M.cuts i).b (M.cuts i).hc
    (M.node i x) (M.node i y) (M.target (M.frame.height y))

abbrev Record (τ : Cardinal.{0}) (A : Type u) := O → Signals A (Labels τ)
variable {i : O} {D E : Record τ A}

def signal (i : O) (D : Record τ A) (R : Presentation (M.base.language D) i)
    (b : Books (Cond _ R) (Index τ)) : Signals A (Labels τ) where
  named := Sum.elim (fun j => Ladder (b.catalog j)) (fun _ => False)
  test := Sum.elim (fun j y x p => M.trial i (marks M.base R (b.catalog j) p) y x)
    (fun _ _ _ _ => False)
  accepts := M.table.accepts M.base (Order.succ i) (fun q : Cond _ R => q.plan) b
  nil := M.table.nil M.base (Order.succ i) (fun q : Cond _ R => q.plan) b

def rule : M.base.Handler τ where
  apply := M.signal
  stable := by
    intro i D E h R b
    have eq : (fun j => Ladder (b.catalog j)) =
        (fun j => Ladder ((M.base.move h R b).catalog j)) :=
      funext fun j => propext (M.base.move_ladder h R b j).symm
    have same : (fun j => marks M.base R (b.catalog j)) =
        (fun j => marks M.base (M.base.adjust h R) ((M.base.move h R b).catalog j)) :=
      funext fun j => marks_adjust M.base R h (b.catalog j)
    have test : (fun j y x p => M.trial i (marks M.base R (b.catalog j) p) y x) =
        (fun j y x p => M.trial i (marks M.base (M.base.adjust h R)
          ((M.base.move h R b).catalog j) p) y x) := by
      funext j y x p
      rw [show marks M.base R (b.catalog j) = _ from congrFun same j]
    unfold signal
    rw [eq,test,Signals.mk.injEq]
    exact ⟨rfl,rfl,M.table.accepts_adjust M.base h R b⟩

def record : Record τ A := M.base.run M.rule
abbrev order := M.base.language M.record

theorem persistent : Persistent M.order := M.base.persistent M.record
theorem nonvacuous : Nonvacuous M.order θ.ord := M.base.live M.record _

structure Bounds where
  reg : θ.IsRegular
  high : ℵ₁ < θ
  exp : ∀ ρ < θ, ρ ^ ℵ₀ < θ
  lt : θ < τ
  pow : ∀ ρ < θ, τ ^ ρ ≤ τ
  heights : CountableHeights M.order θ.ord
  cut : O → Cardinal.{0}
  mono : Monotone cut
  small : ∀ j < θ.ord, cut j < θ ∧ SmallLevel M.order j (cut j)
  above : ∀ j < θ.ord, ℵ₁ < cut j

namespace Bounds
variable {M} (h : M.Bounds)

theorem books (hi : i < θ.ord) (cc : CC M.order i (h.cut i)) :
    ∃ (R : Presentation M.order i) (b : Books (Cond _ R) (Index τ)),
      M.record (Order.succ i) = M.signal i M.record R b :=
  M.base.stage M.rule h.reg h.high h.lt.le h.pow h.heights
    (levels_of_small M.order h.lt.le (fun _ hj => ⟨_,h.small _ hj⟩))
    (size (h.high.trans h.lt).le) hi (weaker_cc (h.small i hi).1.le cc)

theorem blocks (j : O) (hj : Order.succ j < θ.ord) (cc : CC M.order j (h.cut j)) :
    BlockCC M.order j (h.cut (Order.succ j)) := by
  obtain ⟨R,b,e⟩ := h.books ((Order.lt_succ j).trans hj) cc
  exact M.table.blockCC M.base M.record (fun _ _ => rfl)
    (i := j) (toPlan := fun q : Cond _ R => q.plan) (b := b)
    (congrArg Signals.accepts e) (h.small _ hj).2.1 (h.above _ hj)
    (h.mono (Order.le_succ _)) cc

theorem chain :
    (∀ j < θ.ord, CC M.order j (h.cut j)) ∧ CC M.order θ.ord θ :=
  iterate_cc M.order M.persistent h.reg h.high h.exp h.cut h.mono h.small h.blocks

include h in
theorem cohen : Nonempty (FirstCohen M.order τ) := by
  have pos : 0 < θ.ord := lt_ord.mpr (by simpa using aleph0_pos.trans (aleph0_lt_aleph_one.trans h.high))
  obtain ⟨R,b,e⟩ := h.books pos (h.chain.1 0 pos)
  exact ⟨M.table.firstCohen M.base M.record (read := fun q : Cond _ R => q.plan)
    (book := b) (fun _ _ => rfl) (congrArg Signals.accepts e)⟩

include h in
theorem cardinals (models : Rich M.order θ.ord) :
    ∃ T : Presentation M.order θ.ord, Outcome (Cond _ T) θ τ := by
  obtain ⟨C⟩ := h.cohen
  exact cardinal_result M.persistent h.reg h.high h.exp h.lt h.pow h.cut h.mono h.small
    h.blocks models M.nonvacuous h.heights (size (h.high.trans h.lt).le) C

/-- The books in this theorem are the ones used by the forcing.
They were chosen at the corresponding prefixes. -/
structure PlanData (M : Data A T θ τ) (U : Presentation M.order θ.ord) where
  earlier : ∀ j : Index θ, Presentation M.order j.toOrd.val
  book : ∀ j, Books (Cond _ (earlier j)) (Index τ)
  eq : ∀ j, M.record (Order.succ j.toOrd.val) =
    M.signal j.toOrd.val M.record (earlier j) (book j)
  project : ∀ j, Restriction U (earlier j)

def PlanData.log {U : Presentation M.order θ.ord} (z : PlanData M U) :=
  assemble h.reg h.high h.chain.2 z.project z.book

include h in
theorem construct (models : Rich M.order θ.ord) :
    ∃ U : Presentation M.order θ.ord, Outcome (Cond _ U) θ τ ∧ Nonempty (PlanData M U) := by
  obtain ⟨U,out⟩ := h.cardinals models
  choose R b eq using fun j : Index θ => h.books j.toOrd.property (h.chain.1 _ j.toOrd.property)
  exact ⟨U,out,⟨R,b,eq,fun j => Classical.choice (restriction U (R j) j.toOrd.property.le)⟩⟩

end Bounds

end Data
end
end Moore.Coding
