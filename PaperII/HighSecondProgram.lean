import PaperII.HighSecondPolicy

/-! # The recursion choosing manuals on actual prefixes -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

structure Program (θ κ : Cardinal.{0}) (Y : Type) [Preorder Y] where
  h : Prepared θ
  lt : θ < κ
  pow : κ ^ ℵ₀ ≤ κ
  reader : Reader Y
  size : #Y ≤ 𝔠
  closed : Prep.Closed Y

namespace Program

variable (P : Program θ κ Y)

def M : Desk θ κ Y := (basis θ κ Y).schedule (policy θ κ P.reader)
abbrev F := (basis θ κ Y).language P.M

def interpretation : Interpretation (Label θ κ Y) (Set (Lot θ κ Y)) (Store θ κ Y) where
  admits := P.F.admits
  named := P.F.named
  read := P.F.read
  allowed := P.F.allowed
  block := P.F.block
  blankOk := P.F.blankOk
  blankTop := P.F.blankTop

def geom : Skolem.Geometry P.F := P.interpretation.geometry
theorem pers : Persistent P.F := (basis θ κ Y).persistent _
theorem live : Nonvacuous P.F θ.ord := (basis θ κ Y).live _ _
omit [OrderTop Y] in
include P in
theorem high : ℵ₀ < θ := aleph0_lt_aleph_one.trans P.h.large
omit [OrderTop Y] in
include P in
theorem pos : 0 < θ.ord := Cardinal.lt_ord.mpr (by simpa using aleph0_pos.trans P.high)
theorem levels : ∀ k < θ.ord, Lists κ (P.F.H k) :=
  levels_of_small P.F P.lt.le (fun _ hj => ⟨_,P.interpretation.small P.h _ hj⟩)

omit [OrderTop Y] in
include P in
theorem labels : Lists κ (univ : Set (Label θ κ Y)) := by
  have l : 𝔠 ≤ κ := (sc_lt 0).le.trans ((P.h.a_lt _ P.pos).trans P.lt).le
  exact ⟨Label θ κ Y,width l P.lt.le P.pow (P.size.trans l),id,fun x _ => ⟨x,rfl⟩⟩

theorem prefixes (hi : i ≤ θ.ord) : ∃ R : Presentation P.F i, #(Cond _ R) ≤ κ :=
  present P.pers (plan_bound P.F P.h.regular P.high P.lt.le P.pow
    (shape_bounds P.pers P.h.large P.live (P.geom.heights θ.ord))
    P.levels P.labels hi)

theorem traces (models : Base P.geom i) (R : Presentation P.F i) :
    Neutral.Local.Traces (Cond _ R) := by
  intro J cnt D dense p
  obtain ⟨q,l,d⟩ := models.cover R J D p (fun j r _ => dense j r)
  choose s sm sub all using d
  refine ⟨q,l,⋃ j, s j,countable_iUnion sm,?_⟩
  intro j r hr
  obtain ⟨t,ht,h⟩ := all j _ hr
  exact ⟨t,mem_iUnion.mpr ⟨j,ht⟩,sub j ht,h⟩

theorem obtainSignal (hi : i < θ.ord) (want : Prop) (models : want → Base P.geom i) :
    ∃ (R : Presentation P.F i) (b : Manual (Cond _ R) (Index κ)),
    P.M (Order.succ i) = (if i = 0 then quiet θ κ Y else signals R b P.reader) ∧
      (want → b.Full) := by
  let S := basis θ κ Y
  let H := policy θ κ P.reader
  obtain ⟨E,h,eq⟩ := Skeleton.build_spec (S.prefer H) (Order.succ i)
  have same (j) (hj : j ≤ i) : E j = P.M j := h j (Order.lt_succ_iff.mpr hj)
  have ex : ∃ s, S.Offer H P.M i want s := by
    obtain ⟨R,sz⟩ := P.prefixes hi.le
    by_cases w : want
    · obtain ⟨b⟩ := Neutral.Local.books (P.traces (models w) R) (P.h.large.trans P.lt).le P.pow sz
      exact ⟨_,R,⟨b.word,b.tables⟩,rfl,fun _ => ⟨b.words,b.rows⟩⟩
    exact ⟨_,R,⟨fun _ _ => ⊥,fun _ _ => ⊥⟩,rfl,fun a => (w a).elim⟩
  obtain ⟨s,hs⟩ := ex
  have alt := S.send H (fun j hj => (same j hj).symm) hs
  change P.M (Order.succ i) = _ at eq
  rw [eq]
  exact S.send H same (S.preferred H E i want ⟨s,alt⟩)

theorem quietOne : P.M 1 = quiet θ κ Y := by
  obtain ⟨R,b,e,_⟩ := P.obtainSignal P.pos False False.elim
  rw [ite_eq_left rfl] at e
  simpa using e

theorem obtainManual (hi : i < θ.ord) (pos : 1 ≤ i) (want : Prop)
    (models : want → Base P.geom i) :
    ∃ (R : Presentation P.F i) (b : Manual (Cond _ R) (Index κ)),
      P.M (Order.succ i) = signals R b P.reader ∧ (want → b.Full) := by
  obtain ⟨R,b,e,h⟩ := P.obtainSignal hi want models
  rw [ite_eq_right (zero_lt_one.trans_le pos).ne'] at e
  exact ⟨R,b,e,h⟩

theorem all_one (d : Option (Label θ κ Y)) (w : Set (Lot θ κ Y)) :
    P.F.allowed 1 w d := by
  by_cases e : w = ∅
  · exact Or.inl (Or.inr e)
  obtain ⟨p,m⟩ := nonempty_iff_ne_empty.mpr e
  refine Or.inr ⟨p,⟨p,m,(basis θ κ Y).refl _ _⟩,?_⟩
  rw [P.quietOne]
  trivial

def beginStep : Begin (basis θ κ Y) P.M (Site θ κ) Y where
  read := initial
  write p := some (.inr (.inl p))
  inverse _ := rfl
  nil := rfl
  allowed _ w := P.all_one _ w
  order := initial_le
  quiet d := by
    change ¬ (P.M 1).named d
    rw [P.quietOne]
    exact id

end Program
end
end PaperII.HighSecond
