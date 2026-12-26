import PaperII.CHSecondReply
import PaperII.CHFirstAnswer
import Neutral.Widths

/-! # Passing ordinal tuples along arbitrary complete projections -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Language (Matrix)
open Moore.PhiTree.Boolean (env)
open scoped Flypitch bSet
variable {Q : Type} [Preorder Q] {θ : Cardinal.{0}} {A : Address} {r : Q}

namespace Pass
def ord (p : P) (β : O) (h : β < θ.ord) : SmallName θ P :=
  .node β.ToType ((mk_toType β).le.trans (lt_ord.mp h).le)
    (fun _ => p) (fun i => ord p i.toOrd.val (i.toOrd.property.trans h))
termination_by β
decreasing_by exact i.toOrd.property

omit [Preorder P] [Preorder Q] in
theorem ord_map' (g : P → Q) (p : P) (β : O) (h : β < θ.ord) :
    SmallName.map g (ord p β h) = ord (g p) β h := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rw [ord,SmallName.map,ord]
    congr 1
    exact funext fun i => ih _ i.toOrd.property _

variable [Nonempty P] {t : P} (top : ∀ q, q ≤ t)

include top in
theorem ord_eq' (β : O) (h : β < θ.ord) :
    (ord t β h).interpretation = ground P β := by
  have e : Value.cone t = ⊤ := top_unique fun _ _ q _ => ⟨q,le_rfl,top _⟩
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rw [ord,interpretation,ground_eq,family,e]
    congr 1
    exact funext fun i => ih _ i.toOrd.property _

variable [Nonempty Q] (π : CH.Cut P Q)

omit [Nonempty P] [Nonempty Q] in
include top in
theorem high (r : Q) : r ≤ π.send t := (π.le ..).mpr (top _)

omit [Nonempty P] in
def rise (z : SmallName θ P) : Obj Q := (z.map π.send).interpretation

theorem iff_at {α : Type} (f : Matrix α) (v : α → SmallName θ P) (r : Q) :
    (truth f (rise π ∘ v)).atCond r ↔ (truth f (SmallName.interpretation ∘ v)).atCond (π.proj r) := by
  rw [check_value]
  exact (check_value f (SmallName.map π.send ∘ v) r).trans (π.check_iff f v r)

include top in
theorem ordinal (x : SmallName θ P) (b : O) (m : b < θ.ord) :
    (rise π x =ᴮ ground Q b).atCond r ↔ (x.interpretation =ᴮ ground P b).atCond (π.proj r) := by
  let v : Bool → SmallName θ P := fun i => if i then x else ord t b m
  have h := iff_at π (.eq true false) v r
  change (rise π x =ᴮ (SmallName.map π.send (ord t b m)).interpretation).atCond r ↔
    (x.interpretation =ᴮ (ord t b m).interpretation).atCond (π.proj r) at h
  rwa [ord_map',ord_eq' top,ord_eq' (high top π)] at h

include top in
theorem row (x : SmallName θ P) (y : O) (ys : List O)
    (b : ∀ a ∈ y :: ys, a < θ.ord) :
    trace (rise π x) (y :: ys) = BooleanTest.pull π.map (trace x.interpretation (y :: ys)) := by
  let I := θ.ord.ToType
  let z : I → SmallName θ P := fun a => ord t a.toOrd.val a.toOrd.property
  let v : Option I → SmallName θ P := (Option.elim · x z)
  let g (a : O) : Option I := some (ToType.mk (if l : a < θ.ord then ⟨a,l⟩ else ⟨y,b y (by simp)⟩))
  have e (a) (m : a < θ.ord) : v (g a) = ord t a m := by
    simp [g,v,z,m,ToType.toOrd]
  have f := fun r => iff_at π (Bounded.member none (g y) (ys.map g)) v r
  have m (a) (h : a ∈ ys) := e a (b _ (List.mem_cons_of_mem y h))
  have n : List.map (SmallName.interpretation ∘ v ∘ g) ys = ys.map (ground P) := by
    apply List.map_congr_left
    intro a l
    simp only [Function.comp_apply,m a l,ord_eq' top]
  have u : List.map (rise π ∘ v ∘ g) ys = ys.map (ground Q) := by
    apply List.map_congr_left
    intro a l
    simp only [Function.comp_apply,m a l,rise,ord_map',ord_eq' (high top π)]
  apply Value.ext
  intro r
  have h := f r
  simp only [member_ok,List.map_map,Function.comp_assoc,n,u,Function.comp_apply,
    e y (b y (by simp)),rise,ord_map',ord_eq' top,ord_eq' (high top π)] at h
  exact h
end Pass

end Filter

end
end PaperII.CHSecond
