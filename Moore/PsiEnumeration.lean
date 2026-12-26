import Moore.PsiDelivery
import Continuum.LocalBounds

/-!
# Boolean increasing enumeration of a generic chain of ground objects

Use partial decisions. A selected object is the least by height
above all earlier decisions possible below the condition. Regularity
in the Boolean extension bounds the countable family of earlier
partial names. No simultaneous ground enumeration is assumed.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
open Cardinal Set
open Continuum.StationaryName (RegularIn)

universe u

structure Sequence (P : Type) [Preorder P] (X : Type u) where
  ht : X → Level
  occ : P → X → Prop
  down : ∀ {p q x}, q ≤ p → occ p x → occ q x
  unique : ∀ {p x y}, occ p x → occ p y → ht x = ht y → x = y
  high : ∀ p i, ∃ q ≤ p, ∃ x, occ q x ∧ i < ht x
  regular : RegularIn ℵ₁ P

namespace Sequence

variable {X : Type u} (C : Sequence P X) {i j : Level} {q : P} {x y : X}

def next (i : Level) (g : ∀ j : Level, j < i → P → X → Prop) (p : P) (x : X) : Prop :=
  let ready := fun q y => C.occ q y ∧ ∀ j, ∀ h : j < i,
    ∀ r ≤ q, ∀ z, g j h r z → C.ht z < C.ht y
  ready p x ∧ ∀ q ≤ p, ∀ y, ready q y → C.ht x ≤ C.ht y

def pick : Level → P → X → Prop := wellFounded_lt.fix C.next

def ready (i : Level) (p : P) (x : X) : Prop :=
  C.occ p x ∧ ∀ j < i, ∀ r ≤ p, ∀ z, C.pick j r z → C.ht z < C.ht x

theorem picked : C.pick i p x ↔
    C.ready i p x ∧ ∀ q ≤ p, ∀ y, C.ready i q y → C.ht x ≤ C.ht y := by
  rw [pick,WellFounded.fix_eq]
  rfl

theorem ready_down (l : q ≤ p) (h : C.ready i p x) : C.ready i q x :=
  ⟨C.down l h.1,fun j t r k => h.2 j t r (k.trans l)⟩

theorem lower (l : q ≤ p) (h : C.pick i p x) : C.pick i q x := by
  obtain ⟨a,b⟩ := C.picked.mp h
  exact C.picked.mpr ⟨C.ready_down l a,fun r k => b r (k.trans l)⟩

theorem seen (h : C.pick i p x) : C.occ p x := (C.picked.mp h).1.1

theorem same (a : C.pick i p x) (b : C.pick i p y) : x = y := by
  apply C.unique (C.seen a) (C.seen b)
  exact le_antisymm ((C.picked.mp a).2 p le_rfl _ (C.picked.mp b).1)
    ((C.picked.mp b).2 p le_rfl _ (C.picked.mp a).1)

theorem inc (a : C.pick i p x) (b : C.pick j p y) (e : i < j) : C.ht x < C.ht y :=
  (C.picked.mp b).1.2 _ e p le_rfl x a

theorem lt (a : C.pick i p x) (b : C.pick j p y) (e : C.ht x < C.ht y) : i < j := by
  rcases lt_trichotomy i j with h|h|h
  · exact h
  · subst j
    exact (e.ne (congrArg C.ht (C.same a b))).elim
  exact (e.asymm (C.inc b a h)).elim

theorem total (i : Level) (p : P) : ∃ q ≤ p, ∃ x, C.pick i q x := by
  let val (y : X) := index (lv_lt (C.ht y))
  let D (j : Iio i) (u : Iteration.Mu) (q : P) := ∃ x, C.pick j.val q x ∧ val x = u
  have one : ∀ j a b p q, D j a p → D j b q → Continuum.Compatible p q → a = b := by
    rintro j _ _ p q ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ ⟨r,k,l⟩
    exact congrArg val (C.same (C.lower k a) (C.lower l b))
  have small : #↥(Iio i) < ℵ₁ := lt_aleph_one_iff.mpr
    (mk_le_aleph0_iff.mpr (initial_countable i).to_subtype)
  obtain ⟨q,k,u,b⟩ := C.regular.bound (index (lv_lt i)) small D one p
  obtain ⟨r,l,y,h,high⟩ := C.high q (lev (point u))
  have a : C.ready i r y := by
    refine ⟨h,?_⟩
    intro j hj t m x f
    apply lt_trans _ high
    have v := (points ..).mpr (b ⟨j,hj⟩ (val x) t ⟨t,m.trans l,le_rfl⟩ ⟨x,f,rfl⟩)
    unfold val at v
    rw [point_index] at v
    exact (lv_ord ..).mp (v.trans_eq (lv_lev (point_lt _)).symm)
  let s : Set Level := {j | ∃ t ≤ r, ∃ x, C.ready i t x ∧ C.ht x = j}
  obtain ⟨_,⟨t,m,x,f,rfl⟩,minimum⟩ := wellFounded_lt.has_min s
    ⟨_,r,le_rfl,y,a,rfl⟩
  refine ⟨t,m.trans (l.trans k),x,C.picked.mpr ⟨f,?_⟩⟩
  intro z j w g
  exact le_of_not_gt (minimum _ ⟨z,j.trans m,w,g,rfl⟩)

theorem ge (a : C.pick i p x) : i ≤ C.ht x := by
  induction i using WellFoundedLT.induction generalizing p x with
  | ind i ih =>
    by_contra! h
    obtain ⟨q,l,y,b⟩ := C.total (C.ht x) p
    exact (C.inc b (C.lower l a) h).not_ge (ih _ h b)

theorem indexed (a : C.occ p x) : ∃ q ≤ p, ∃ i, C.pick i q x := by
  let s : Set Level := {i | ∃ q ≤ p, ∃ y, C.pick i q y ∧ C.ht x ≤ C.ht y}
  obtain ⟨r,k,z,t⟩ := C.total (C.ht x) p
  obtain ⟨i,⟨q,l,y,b,u⟩,least⟩ := wellFounded_lt.has_min s ⟨_,r,k,z,t,C.ge t⟩
  have h : C.ready i q x := by
    refine ⟨C.down l a,?_⟩
    intro j ji r m z g
    exact lt_of_not_ge fun v => least _ ⟨r,m.trans l,z,g,v⟩ ji
  have e := le_antisymm u ((C.picked.mp b).2 _ le_rfl _ h)
  have eq := C.unique (C.down l a) (C.seen b) e
  exact ⟨q,l,i,eq.symm ▸ b⟩

end Sequence


end
end Moore.PsiBool
