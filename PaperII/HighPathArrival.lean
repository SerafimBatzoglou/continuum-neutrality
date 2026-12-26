import PaperII.HighPathMatches
import PaperII.HighPathBitMenu

/-!
# Reading the chain through a later projection

Individual nodes and finite tests are evaluated in the whole order.
Coverage of every point implies coverage of every index by the
countable trace property of the whole order.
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

variable {A B : Rel P c} {x y : Path d}

variable {e w : Duo d} {D : Set (Duo d)} {z : c.ToType} {g : Finset c.ToType}

variable {R : Type} [Preorder R] {A' : Rel R c}

def Covers (A : Rel P c) := ∀ p z, ∃ q ≤ p, ∃ i X, A q i X ∧ z ∈ X

theorem total (s : Spine K A) (h : Covers A) (v : Neutral.Local.Traces P)
    (p : P) (i : I) : ∃ q ≤ p, ∃ X, A q i X := by
  by_contra! bad
  have gap : Gap A p i := bad
  let D (j : Iio i) := {q | (∃ X, A q j.val X) ∨ Gap A q j.val}
  have dense (j : Iio i) (q : P) : ∃ t ≤ q, t ∈ D j := by
    by_cases l : ∃ t ≤ q, ∃ X, A t j.val X
    · obtain ⟨t,k,w⟩ := l
      exact ⟨_,k,.inl w⟩
    exact ⟨q,le_rfl,.inr fun t k X x => l ⟨t,k,X,x⟩⟩
  obtain ⟨q,k,S,b,u⟩ := v _ (Branches.initial_countable i).to_subtype D dense p
  let B (t : P) (j : I) := {x | ∃ X, A t j X ∧ x ∈ X}
  have cnt (t : P) (j : I) : (B t j).Countable := by
    by_cases e : ∃ X, A t j X
    · obtain ⟨X,x⟩ := e
      apply (s.shape x).small.mono
      rintro z ⟨Y,y,g⟩
      rwa [s.one x y]
    exact countable_empty.mono fun _ ⟨Y,y,_⟩ => (e ⟨Y,y⟩).elim
  have count : (⋃ t ∈ S, ⋃ j ∈ Iio i, B t j).Countable :=
    b.biUnion fun t _ => (Branches.initial_countable i).biUnion fun j _ => cnt t j
  have all : (Set.univ : Set I).Countable := by
    apply (count.preimage (up_mono K.mu.le).injective).mono
    intro z _
    obtain ⟨t,l,j,X,x,r⟩ := h q (Game.up K.mu.le z)
    have ji := (gap.lower (l.trans k)).lt s x
    obtain ⟨w,g,y,t',o,f⟩ := u ⟨j,ji⟩ t l
    obtain ⟨Y,a⟩ := y.resolve_right (fun b => b t' f _ (s.down o x))
    rw [s.one (s.down o x) (s.down f a)] at r
    exact mem_iUnion₂.mpr ⟨w,g,mem_iUnion₂.mpr ⟨j,ji,Y,a,r⟩⟩
  have := Branches.level_uncountable
  exact not_countable_univ (α := I) all

/-- Node name, indexed only by old countable subsets. -/
structure Chain (d : Demand P K) where
  node : I → Mix.Name P (Set c.ToType)
  laws : Core d (fun p i X => ((node i).val X).atCond p)
  covers : Covers (fun p i X => ((node i).val X).atCond p)

theorem chain (l : Core d A) (h : Covers A) (v : Neutral.Local.Traces P) :
    Nonempty (Chain d) := by
  let N (i) (X) := Value.close (fun p => A p i X)
  have co : Core d (cl A) := by
    refine ⟨l.closed,?_,?_⟩
    · intro p δ Y g m x o
      obtain ⟨q,e,w⟩ := g _ le_rfl
      obtain ⟨r,h,i,u,Z,t,z⟩ := l.cont w m x o
      exact ⟨_,h.trans e,i,u,Z,l.inc _ _ le_rfl _ _ t,z⟩
    intro p δ Y g m n
    obtain ⟨q,e,w⟩ := g _ le_rfl
    obtain ⟨r,k,b⟩ := l.closed.inherit l (l.inc _) w m n
    exact ⟨r,k.trans e,b⟩
  have c : Covers (cl A) := by
    intro p z
    obtain ⟨q,k,i,X,x,a⟩ := h p z
    exact ⟨q,k,i,X,l.inc _ _ le_rfl _ _ x,a⟩
  exact ⟨⟨fun i => ⟨N i,fun _ _ _ => co.one,fun p => total co.toSpine c v p i⟩,co,c⟩⟩

local instance pathOrder (d : Demand P K) : Preorder (Duo d) := (block d).order

variable (d) (π : Projection R (Duo d))

def base : Projection R P where
  proj r := (π.proj r).1
  mono _ _ h := (π.mono h).1
  lift r q l := by
    obtain ⟨s,k,h⟩ := π.lift r _ ((block d).same l (π.proj r).2)
    exact ⟨s,k,h.1⟩

def arrival : Rel R c := fun r i X => (π.proj r).2.node (π.proj r).1 i X

theorem read {r : R} {u : Duo d} (l : (block d).order.le (π.proj r) u)
    (x : u.2.node u.1 i X) : arrival d π r i X :=
  l.2 _ le_rfl _ _ (u.2.laws.down l.1 x)

theorem decide {r : R} (k : p ≤ (π.proj r).1) (x : (π.proj r).2.node p i X) :
    ∃ s ≤ r, arrival d π s i X := by
  obtain ⟨s,e,l⟩ := π.lift r _ ((block d).same k (π.proj r).2)
  exact ⟨s,e,read d π l x⟩

theorem covers : Covers (arrival d π) := by
  intro r z
  obtain ⟨q,k,⟨w⟩⟩ := answer (d := d) (D := univ)
    (fun y => ⟨y,trivial,(block d).order.le_refl _⟩) z ∅ (π.proj r) (π.proj r).1 le_rfl
  have b := (block d).order.le_trans _ _ _ ((block d).same w.below w.response.2) w.le
  obtain ⟨s,h,t⟩ := π.lift r _ b
  exact ⟨s,h,w.lastIndex,w.lastNode,read d π t w.last.atIndex,w.adds⟩

theorem arrives (d' : Demand R K)
    (tr : ∀ Y n X r, (d.test Y n X).atCond (π.proj r).1 → (d'.test Y n X).atCond r) :
    Core d' (arrival d π) := by
  have sp : Spine K (arrival d π) := by
    constructor
    · intro p q i X l h
      exact read d π (π.mono l) h
    · exact fun {p _ _ _} => (π.proj p).2.laws.one
    · exact fun {p _ _} => (π.proj p).2.laws.shape
    · exact fun {p _ _ _ _} => (π.proj p).2.laws.strict
    intro r j Y y i l
    obtain ⟨p,k,X,x⟩ := (π.proj r).2.laws.fill y i l
    obtain ⟨s,e,t⟩ := decide d π k x
    exact ⟨s,e,X,t⟩
  refine ⟨sp,?_,?_⟩
  · intro r i Y y l z h
    obtain ⟨p,k,j,m,X,x,b⟩ := (π.proj r).2.laws.cont y l z h
    obtain ⟨s,e,t⟩ := decide d π k x
    exact ⟨s,e,j,m,X,t,b⟩
  intro r δ Y y l n
  obtain ⟨p,k,i,m,u⟩ := (π.proj r).2.laws.tail y l n
  obtain ⟨s,e,t⟩ := (base d π).lift r p k
  refine ⟨s,e,i,m,?_⟩
  intro v g j f a X x
  apply tr
  have b := (π.mono (g.trans e))
  apply Value.regular
  intro q o
  obtain ⟨w,d',z⟩ := (π.proj v).2.laws.old (π.proj r).2.laws (b.2.lower o)
    ((π.proj r).2.laws.down (o.trans b.1) y) f.le ((π.proj v).2.laws.down o x)
  have h : w ≤ p := d'.trans (o.trans (((base d π).mono g).trans t))
  exact ⟨w,d',u _ h _ f a X z⟩

theorem solution {T : Menu.Book R} {S : Menu.Book P}
    (π : Projection R (Duo (Menu.demand K S)))
    (e : BitMenu.Agrees (base _ π) T S) (h : Neutral.Local.Traces R) :
    Nonempty (Chain (Menu.demand K T)) :=
  chain (arrives _ π _ (e.trial K)) (covers _ π) h

end Strand
end NamedGame

end
end PaperII.HighPath
