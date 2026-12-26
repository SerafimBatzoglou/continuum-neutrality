import PaperII.HighPathDemand
import PaperII.HighPathClosed

/-!
# Named compact chains

Use a ternary relation on prefix conditions, countable indices, and
ground nodes. A label decides individual nodes on local cones. It need
never decide an entire countable sequence at once. In particular, the
prefix forcing is allowed to add reals.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame
open Neutral.Compact Ordinal
variable {P ι : Type} [Preorder P] {a b c : O} {K : Cuts a b c}
    {F : Field P c.ToType} {X Y : Set c.ToType} {p q : P} {ν : I}
    {s : Cuts.State a b c} {u : ℕ → Bool} {N : ℕ}

namespace Strand
open Neutral.Long
variable {d : Demand P K}
    {i j δ : I} {Z : Set c.ToType} {t r : P}

abbrev Rel (P : Type) (c : O) := P → I → Set c.ToType → Prop

variable {A B : Rel P c}

def Blank (A : Rel P c) (p : P) := ∀ q ≤ p, ∀ i X, ¬ A q i X

structure Last (A : Rel P c) (p : P) (i : I) (X : Set c.ToType) : Prop where
  atIndex : A p i X
  bound : ∀ q ≤ p, ∀ j Y, A q j Y → j ≤ i

def Ends (A : Rel P c) (p : P) :=
  Blank A p ∨ ∃ i X, Last A p i X

def Ext (A B : Rel P c) (p : P) :=
  ∀ q ≤ p, ∀ i X, B q i X → A q i X

structure Spine (_K : Cuts a b c) (A : Rel P c) : Prop where
  down : ∀ {p q i X}, q ≤ p → A p i X → A q i X
  one : ∀ {p i X Y}, A p i X → A p i Y → X = Y
  shape : ∀ {p i X}, A p i X → Shape X
  strict : ∀ {p i j X Y}, A p i X → A p j Y → i < j → Ahead a b X Y
  fill : ∀ {p j Y}, A p j Y → ∀ i < j, ∃ q ≤ p, ∃ X, A q i X

structure Core (d : Demand P K) (A : Rel P c) : Prop extends Spine K A where
  cont : ∀ {p δ Y}, A p δ Y → Limit δ → ∀ z ∈ Y,
    ∃ q ≤ p, ∃ i < δ, ∃ X, A q i X ∧ z ∈ X
  tail : ∀ {p δ Y}, A p δ Y → Limit δ → ∀ n, ∃ q ≤ p, ∃ i < δ,
    ∀ t ≤ q, ∀ j < δ, i < j → ∀ X, A t j X → (d.test Y n X).atCond t

structure Path (d : Demand P K) where
  node : Rel P c
  laws : Core d node
  ends : ∀ p, ∃ q ≤ p, Ends node q
  regular : ∀ {p i X}, (∀ q ≤ p, ∃ r ≤ q, node r i X) → node p i X

theorem Spine.sub (l : Spine K A) (x : A p i X) (y : A p j Y) (h : i ≤ j) : X ⊆ Y := by
  obtain rfl|g := eq_or_lt_of_le h
  · rw [l.one x y]
  exact (l.strict x y g).sub

theorem Last.lower (l : Spine K A) (s : Last A p i X) (k : q ≤ p) :
    Last A q i X :=
  ⟨l.down k s.atIndex,fun t g => s.bound t (g.trans k)⟩

theorem Ext.lower (h : Ext A B p) (l : q ≤ p) : Ext A B q :=
  fun _ k => h _ (k.trans l)

theorem Ext.chain {C : Rel P c} (u : Ext A B p) (v : Ext B C p) : Ext A C p :=
  fun r l i X x => u _ l _ _ (v r l i X x)

theorem Spine.old (l : Spine K A) (b : Core d B) (h : Ext A B p) (y : B p j Y)
    (e : i ≤ j) (x : A p i X) : ∃ q ≤ p, B q i X := by
  obtain rfl|f := eq_or_lt_of_le e
  · rw [l.one x (h p le_rfl _ _ y)]
    exact ⟨_,le_rfl,y⟩
  obtain ⟨q,k,Z,z⟩ := b.fill y i f
  rw [l.one (l.down k x) (h q k _ _ z)]
  exact ⟨_,k,z⟩

theorem Spine.inherit (l : Spine K A) (b : Core d B) (h : Ext A B p) (y : B p δ Y)
    (m : Limit δ) (n : ℕ) :
    ∃ q ≤ p, ∃ i < δ, ∀ t ≤ q, ∀ j < δ, i < j → ∀ X, A t j X →
      (d.test Y n X).atCond t := by
  obtain ⟨q,g,i,k,v⟩ := b.tail y m n
  refine ⟨q,g,i,k,?_⟩
  intro t u j f w X x
  apply Value.regular
  intro r e
  have z := e.trans (u.trans g)
  obtain ⟨s,a,o⟩ := l.old b (h.lower z) (b.down z y) f.le (l.down e x)
  exact ⟨s,a,v s (a.trans (e.trans u)) j f w X o⟩

def cl (A : Rel P c) : Rel P c := fun p i X => ∀ q ≤ p, ∃ t ≤ q, A t i X

theorem Spine.closed (l : Spine K A) : Spine K (cl A) where
  down g h t k := h t (k.trans g)
  one := by
    intro p i X Y x y
    obtain ⟨q,h,e⟩ := x p le_rfl
    obtain ⟨r,k,o⟩ := y q h
    exact l.one (l.down k e) o
  shape := by
    intro p i X x
    obtain ⟨q,_,e⟩ := x p le_rfl
    exact l.shape e
  strict := by
    intro p i j X Y x y z
    obtain ⟨q,h,e⟩ := x p le_rfl
    obtain ⟨r,k,o⟩ := y q h
    exact l.strict (l.down k e) o z
  fill := by
    intro p j Y y i h
    obtain ⟨q,k,e⟩ := y p le_rfl
    obtain ⟨r,u,X,x⟩ := l.fill e i h
    exact ⟨r,u.trans k,X,fun t m => ⟨_,le_rfl,l.down m x⟩⟩

theorem Spine.inc (l : Spine K A) (p : P) : Ext (cl A) A p :=
  fun _ _ _ _ x _ m => ⟨_,le_rfl,l.down m x⟩

def close (l : Core d A) (v : ∀ p, ∃ q ≤ p, Ends A q) : Path d where
  node := cl A
  laws := {
    toSpine := l.closed
    cont := by
      intro p δ Y g m x o
      obtain ⟨q,e,w⟩ := g _ le_rfl
      obtain ⟨r,h,i,u,Z,t,z⟩ := l.cont w m x o
      exact ⟨_,h.trans e,i,u,Z,l.inc _ _ le_rfl _ _ t,z⟩
    tail := by
      intro p δ Y g m n
      obtain ⟨q,e,w⟩ := g _ le_rfl
      obtain ⟨r,h,b⟩ := l.closed.inherit l (l.inc _) w m n
      exact ⟨r,h.trans e,b⟩ }
  ends := by
    intro p
    obtain ⟨q,g,b|⟨i,X,x⟩⟩ := v p
    · refine ⟨q,g,.inl ?_⟩
      intro t o i Y y
      obtain ⟨r,k,w⟩ := y _ le_rfl
      exact b _ (k.trans o) _ _ w
    refine ⟨q,g,.inr ⟨i,X,l.inc _ _ le_rfl _ _ x.atIndex,?_⟩⟩
    intro t o j Y y
    obtain ⟨r,k,w⟩ := y _ le_rfl
    exact x.bound _ (k.trans o) _ _ w
  regular := by
    intro p i X h q g
    obtain ⟨r,k,b⟩ := h q g
    obtain ⟨t,m,w⟩ := b _ le_rfl
    exact ⟨_,m.trans k,w⟩

end Strand
end NamedGame

end
end PaperII.HighPath
