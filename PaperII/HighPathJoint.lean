import PaperII.HighPathPalette
import PaperII.HighPathPhiForced

/-!
# Joint realization of P and Q

There is no hypothesis on the fallback scheme for the nontrivial
cube. Use the initial scheme for a standalone construction.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Forest
open Moore Moore.Branches Moore.PhiTree
open Neutral.Local (Traces)
variable {p q r : P} {T : Input P} {W : Listing P} {x y z : Node}

open Cardinal
open Neutral.Jobs (TreeBits)
variable {θ : K}

def encode (T : Input P) : TreeBits Empty → Value P := fun j => T j.1
def decode (v : TreeBits Empty → Value P) : Input P := fun j => v (j,0,⟨∅,∅⟩)

def build (i : Stage θ) (O : Preorder (Weak.P i)) (o : @Weak.FitsOrder _ O (Weak.cap i))
    (v : TreeBits Empty → @Value _ O) : @Procedure _ O (Weak.cap i) (Age i) := by
  let _ := O
  let _ : Nonempty (Weak.P i) := ⟨Plan.blank _ _⟩
  exact (exists_step (Weak.enough i).1 o (age_small i) (decode v)).choose

theorem law (i : Stage θ) (O : Preorder (Weak.P i)) (o : @Weak.FitsOrder _ O (Weak.cap i))
    (v : TreeBits Empty → @Value _ O) :
    let _ := O
    let B := build i O o v
    HighPath.live B.action ∧ (TreeLaw (decode v) → AnswersTree (decode v) B) := by
  let _ := O
  let _ : Nonempty (Weak.P i) := ⟨Plan.blank _ _⟩
  exact (exists_step (Weak.enough i).1 o (age_small i) (decode v)).choose_spec

def scheme (g : Scheme θ) : Scheme θ :=
  fun i O o x => match x with
  | ⟨.zero,v⟩ => build i O o v
  | ⟨.compact,v⟩ => g i O o ⟨.compact,v⟩
  | ⟨.wide,v⟩ => g i O o ⟨.wide,v⟩

theorem adds (g : Scheme θ) : Scheme.Adds (scheme g) :=
  fun i O o v => (law i O o v).1

abbrev program (g : Scheme θ) := withCompact (scheme g)

theorem scheduled (g : Scheme θ) (i : Stage θ) (O : Preorder (Weak.P i))
    (o : @Weak.FitsOrder _ O (Weak.cap i)) (x : @Weak.Input _ O)
    (T : @Input _ (program g).run.last) (h : @TreeLaw _ (program g).run.last T) :
    let _ := (program g).run.last
    let _ := O
    let B := program g i O o x
    let _ := B.action.order
    ∀ π : Projection (Weak.Poset θ) (Weak.P i × B.alphabet),
      (∀ p, (π.proj p).1 = p.cut i) →
      (⟨.zero,encode T⟩ : Weak.Input _) = Scheme.pull π (Scheme.pull B.action.projection x) →
      Solved T := by
  let _ := (program g).run.last
  let _ := O
  obtain ⟨k,v⟩ := x
  cases k with
  | zero =>
    let B := build i O o v
    let _ := B.action.order
    intro _ _ _ _ π k e
    have eq : encode T = fun j => BooleanTest.pull π (BooleanTest.pull B.action.projection (v j)) :=
      eq_of_heq (Sigma.mk.inj e).2
    have m : Agrees π T (pull B.action.projection (decode v)) := by
      intro f r
      change (encode T (f,0,⟨∅,∅⟩)).atCond r ↔ _
      rw [eq]
      exact Iff.rfl
    let σ : Projection (Weak.Poset θ) (Weak.P i) := {
      proj r := (π.proj r).1
      mono _ _ l := B.action.base (π.mono l)
      lift r w l := by
        obtain ⟨t,b,a⟩ := π.lift r (w,(π.proj r).2) (B.action.same l _)
        exact ⟨t,b,B.action.base a⟩ }
    have a : Agrees σ T (decode v) := m
    have surj : Function.Surjective σ.proj :=
      fun p => ⟨p.send,(k p.send).trans p.restore⟩
    exact m.solved ((law i O o v).2 (a.reflects h surj))
  | compact | wide =>
    intro _ _ _ _ π k e
    cases (Sigma.mk.inj e).1

theorem certified (g : Scheme θ) (h : θ.IsInaccessible) :
    @Neutral.WeakTree.Certified _ (program g).run.last := by
  let _ := (program g).run.last
  intro T v
  obtain ⟨i,o,π,k,e⟩ := (program g).scheduled h ⟨.zero,encode T⟩
  exact scheduled g i _ o _ T v π k e

theorem both (g : Scheme θ) (h : θ.IsInaccessible) :
    Joint θ PaperII.P PaperII.Q := by
  let _ := (program g).run.last
  let _ : Nonempty (Weak.Poset θ) := ⟨Plan.blank _ _⟩
  have o := (program g).outcome h (Scheme.compact_adds (adds g))
  exact HighPath.joint (scheme g) h (adds g) (phi o (certified g h))

end Forest

theorem joint_model {θ : K} (h : θ.IsInaccessible) :
    Joint θ PaperII.P PaperII.Q :=
  Forest.both (initial θ) h

end
end PaperII.HighPath
