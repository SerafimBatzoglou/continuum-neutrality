import PaperII.HighRandomGeneric
import PaperII.HighPathNamed
import Neutral.PanelCode

/-! # The named random order

The code of an event is total, whether or not it converges in measure.
Its evaluation uses the lower limit of finite cylinder events.
A condition has countable ground range to keep the size of the forcing
small. The full, unrestricted codes are used for names.
-/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}

open Neutral
open scoped ENNReal

def read [Nonempty X] (n : Mix.Name P X) (G : Point P) : X :=
  if h : ∃ x, ∃ p ∈ G, (n.val x).atCond p then h.choose else Classical.arbitrary X

abbrev Event (P X : Type) [Preorder P] := ℕ → Mix.Name P (Random.Cut X)

theorem cut_nonempty (X : Type) : Nonempty (Random.Cut X) := ⟨⟨∅,∅⟩⟩

def eval (e : Event P X) (G : Point P) : Random.Event X :=
  let _ := cut_nonempty X
  Random.fromCuts fun n => read (e n) G

def Limited (e : Event P X) :=
  {u | ∃ (n : ℕ) (p : P), ((e n).val u).atCond p}.Countable

structure Cond (P X : Type) [Preorder P] where
  stem : P
  event : Event P X
  small : Limited event
  pos : ∀ᶠ G in generic stem, eval event G ≠ ⊥

namespace Cond
variable {a b c : Cond P X}

instance : Preorder (Cond P X) where
  le a b := a.stem ≤ b.stem ∧ ∀ᶠ G in generic a.stem, eval a.event G ≤ eval b.event G
  le_refl _ := ⟨le_rfl,Eventually.of_forall fun _ => le_refl _⟩
  le_trans a b c h k := ⟨h.1.trans k.1,
    (h.2.and (k.2.filter_mono (generic_mono h.1))).mono fun _ u => u.1.trans u.2⟩

theorem stem_le (l : a ≤ b) : a.stem ≤ b.stem := l.1

theorem event_le (l : a ≤ b) : ∀ᶠ G in generic a.stem, eval a.event G ≤ eval b.event G := l.2

def shift (a : Cond P X) (l : p ≤ a.stem) : Cond P X :=
  ⟨p,a.event,a.small,a.pos.filter_mono (generic_mono l)⟩

theorem shift_le (l : p ≤ a.stem) : a.shift l ≤ a :=
  ⟨l,Eventually.of_forall fun _ => le_refl _⟩

def proj : Projection (Cond P X) P where
  proj := stem
  mono _ _ := stem_le
  lift x _ l := ⟨x.shift l,shift_le _,le_rfl⟩

end Cond

def Represents (v : Value (Cond P X)) (e : Event P X) :=
  ∀ a : Cond P X, v.atCond a ↔ ∀ᶠ G in generic a.stem, eval a.event G ≤ eval e G

def mass (e : Event P X) (G : Point P) : ℝ≥0∞ := Random.weight (eval e G)

variable [Nonempty X] {n : Mix.Name P X} {x : X}

theorem read_at (a : (n.val x).atCond p) : ∀ᶠ G in generic p, read n G = x := by
  filter_upwards [base p] with G b
  have h : ∃ y, ∃ r ∈ G, (n.val y).atCond r := ⟨x,p,b.mem,a⟩
  rw [read,dite_eq_left h]
  obtain ⟨r,l,z⟩ := h.choose_spec
  obtain ⟨q,_,v,k⟩ := b.dir l b.mem
  exact n.single q _ _ (Value.down _ v z) (Value.down _ k a)

theorem read_iff : (n.val x).atCond p ↔ ∀ᶠ G in generic p, read n G = x := by
  refine ⟨read_at,fun h => Value.regular _ ?_⟩
  intro q l
  obtain ⟨r,i,y,o⟩ := n.total q
  obtain ⟨G,d,e⟩ := ((h.filter_mono (generic_mono (i.trans l))).and (read_at o)).exists
  exact ⟨r,i,e.symm.trans d ▸ o⟩

theorem read_pure (p : P) (x : X) :
    ∀ᶠ G in generic p, read (Mix.Name.pure x) G = x :=
  read_at (show ((Mix.Name.pure x).val x).atCond p from rfl)

end
end PaperII.HighRandom
