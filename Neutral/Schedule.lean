import Neutral.ManualBlock
import Moore.Recipe

/-! The local version of Moore.Recipe. The chain condition, Cohen
projection and prefix presentations precede the proof of properness.
A simultaneous master induction can now certify every chosen manual. -/
namespace Moore.Coding.Data
open Traces Set Cardinal Ordinal Reading Iteration
open Continuum (Index)
noncomputable section
universe u
variable {θ τ : Cardinal.{0}} {A : Type u} {T : Template} (M : Data A T θ τ)
variable {i : O} {D E : Record τ A}

def localSignal (i : O) (D : Record τ A) (R : Presentation (M.base.language D) i)
    (b : Manual (Cond _ R) (Index τ)) : Signals A (Labels τ) where
  named := Sum.elim (fun j => Ladder (b.catalog j)) (fun _ => False)
  test := Sum.elim (fun j y x p => M.trial i (marks M.base R (b.catalog j) p) y x)
    (fun _ _ _ _ => False)
  accepts := M.table.stageAccepts M.base (Order.succ i) (fun q : Cond _ R => q.plan) b
  nil := M.table.stageNil M.base (Order.succ i) (fun q : Cond _ R => q.plan) b

def localRule : M.base.Policy τ where
  apply := M.localSignal
  stable := by
    intro i D E h R b
    have eq : (fun j => Ladder (b.catalog j)) =
        (fun j => Ladder ((M.base.shift h R b).catalog j)) :=
      funext fun j => propext (M.base.shift_ladder h R b j).symm
    have same : (fun j => marks M.base R (b.catalog j)) =
        (fun j => marks M.base (M.base.adjust h R) ((M.base.shift h R b).catalog j)) :=
      funext fun j => marks_adjust M.base R h (b.catalog j)
    have test : (fun j y x p => M.trial i (marks M.base R (b.catalog j) p) y x) =
        (fun j y x p => M.trial i (marks M.base (M.base.adjust h R)
          ((M.base.shift h R b).catalog j) p) y x) := by
      funext j y x p
      rw [show marks M.base R (b.catalog j) = _ from congrFun same j]
    unfold localSignal
    rw [eq,test,Signals.mk.injEq]
    exact ⟨rfl,rfl,M.table.stageAccepts_adjust M.base h R b⟩

def localRecord : Record τ A := M.base.schedule M.localRule
abbrev localOrder := M.base.language M.localRecord

theorem localPersistent : Persistent M.localOrder := M.base.persistent M.localRecord
theorem localLive : Nonvacuous M.localOrder θ.ord := M.base.live M.localRecord _

structure LocalBounds where
  reg : θ.IsRegular
  high : ℵ₁ < θ
  exp : ∀ ρ < θ, ρ ^ ℵ₀ < θ
  lt : θ < τ
  pow : τ ^ ℵ₀ ≤ τ
  heights : CountableHeights M.localOrder θ.ord
  cut : O → Cardinal.{0}
  mono : Monotone cut
  small : ∀ j < θ.ord, cut j < θ ∧ SmallLevel M.localOrder j (cut j)
  above : ∀ j < θ.ord, ℵ₁ < cut j

namespace LocalBounds
variable {M} (h : M.LocalBounds)


include h in
theorem obtain_manual (hi : i < θ.ord) (want : Prop) (models : want → Rich M.localOrder i) :
    ∃ (R : Presentation M.localOrder i) (b : Manual (Cond _ R) (Index τ)),
      M.localRecord (Order.succ i) = M.localSignal i M.localRecord R b ∧ (want → b.Full) :=
  M.base.offered M.localRule h.reg h.high h.lt.le h.pow h.heights
    (levels_of_small M.localOrder h.lt.le (fun _ hj => ⟨_,h.small _ hj⟩))
    (size (h.high.trans h.lt).le) hi want models

include h in
theorem books (hi : i < θ.ord) :
    ∃ (R : Presentation M.localOrder i) (b : Manual (Cond _ R) (Index τ)),
      M.localRecord (Order.succ i) = M.localSignal i M.localRecord R b := by
  obtain ⟨R,b,e,_⟩ := h.obtain_manual hi False False.elim
  exact ⟨R,b,e⟩

theorem blocks (j : O) (hj : Order.succ j < θ.ord) (cc : CC M.localOrder j (h.cut j)) :
    BlockCC M.localOrder j (h.cut (Order.succ j)) := by
  obtain ⟨R,b,e⟩ := h.books ((Order.lt_succ j).trans hj)
  exact M.table.manualCC M.base M.localRecord (fun _ _ => rfl)
    (i := j) (toPlan := fun q : Cond _ R => q.plan) (b := b)
    (congrArg Signals.accepts e) (h.small _ hj).2.1 (h.above _ hj)
    (h.mono (Order.le_succ _)) cc

theorem chain :
    (∀ j < θ.ord, CC M.localOrder j (h.cut j)) ∧ CC M.localOrder θ.ord θ :=
  iterate_cc M.localOrder M.localPersistent h.reg h.high h.exp h.cut h.mono h.small h.blocks

include h in
theorem cohen : Nonempty (FirstCohen M.localOrder τ) := by
  have pos : 0 < θ.ord := lt_ord.mpr (by simpa using aleph0_pos.trans (aleph0_lt_aleph_one.trans h.high))
  obtain ⟨R,b,e⟩ := h.books pos
  exact ⟨M.table.manualCohen M.base M.localRecord (read := fun q : Cond _ R => q.plan)
    (book := b) (fun _ _ => rfl) (congrArg Signals.accepts e)⟩

include h in
theorem cardinals (models : Rich M.localOrder θ.ord) :
    ∃ T : Presentation M.localOrder θ.ord, Outcome (Cond _ T) θ τ := by
  obtain ⟨C⟩ := h.cohen
  exact Neutral.Local.outcome M.localPersistent h.reg h.high h.exp h.lt.le h.pow h.cut h.mono h.small
    h.blocks models M.localLive h.heights (size (h.high.trans h.lt).le) C

/-- The books in this theorem are the ones used by the forcing.
They were chosen at the corresponding prefixes. -/
structure PlanData (M : Data A T θ τ) (U : Presentation M.localOrder θ.ord) where
  earlier : ∀ j : Index θ, Presentation M.localOrder j.toOrd.val
  book : ∀ j, Manual (Cond _ (earlier j)) (Index τ)
  eq : ∀ j, M.localRecord (Order.succ j.toOrd.val) =
    M.localSignal j.toOrd.val M.localRecord (earlier j) (book j)
  project : ∀ j, Restriction U (earlier j)
  full : ∀ j, (book j).Full

include h in
theorem construct (models : ∀ i ≤ θ.ord, Rich M.localOrder i) :
    ∃ U : Presentation M.localOrder θ.ord, Outcome (Cond _ U) θ τ ∧ Nonempty (PlanData M U) := by
  obtain ⟨U,out⟩ := h.cardinals (models _ le_rfl)
  choose R b eq using fun j : Index θ =>
    h.obtain_manual j.toOrd.property True (fun _ => models _ j.toOrd.property.le)
  exact ⟨U,out,⟨R,b,fun j => (eq j).1,
    fun j => Classical.choice (restriction U (R j) j.toOrd.property.le),
    fun j => (eq j).2 trivial⟩⟩

end LocalBounds
end
end Moore.Coding.Data
