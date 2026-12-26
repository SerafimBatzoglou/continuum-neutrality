import Moore.GroundChart
import Moore.GameAlong
import Moore.RelativeSignal

/-!
Sparse selectors on the ground records of one fixed chart. The only
prefix information in a selected record is a condition stronger than
the restriction of its representative.
-/
namespace Moore.Iteration.Chart
open Traces Set Ordinal Reading Successor Skolem Skolem.Tag
open Game.Forced (Along ChainAt)
open scoped Classical
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
  {X Z J U : Type} [PartialOrder X] [OrderBot X] [Preorder U]
  {a b c : O} {hc : ω₁ < c} {K : Key} {P : Stage X Z J a b hc K}
  {H : Skeleton A L B} {D : O → Signals A L} {i : O}
  {R : Presentation (H.language D) i}
  (V : Chart (H.language D) i P)
  (E : DenseFamily A L U)

structure Answer (A : Type u) (L : Type v) (X Z J U : Type) where
  recd : Plan A L
  aux : U
  localStep : Stage.Step X Z J

structure Query (X Z J : Type) where
  bare : Stage.Step X Z J
  last : X
  pat : Finset X

variable (r : Query X Z J) (p : Cond _ R) (x : Answer A L X Z J U)

def Accept : Prop :=
  Good (H.language D) (Order.succ i) x.recd ∧ E x.recd x.aux ∧
    Through (H.language D) i p.plan x.recd ∧
    V.code x.localStep (x.recd.data (Order.succ i)).block = last (H.language D) i x.recd ∧
    Successor.Ext x.localStep r.bare ∧ pattern x.localStep r.last = r.pat ∧
    (∀ w, (H.language D).admits (Order.succ i) w p.plan →
      Successor.Valid (V.frame w) x.localStep)

omit [Preorder U] in
theorem Accept.down {p q : Cond _ R} (le : q ≤ p) (m : V.Accept E r p x) :
    V.Accept E r q x :=
  ⟨m.1,m.2.1,through_trans _ (H.persistent D) le m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,
    m.2.2.2.2.2.1,fun w adm => m.2.2.2.2.2.2 w (admits_succ _ (H.persistent D) le adm)⟩

omit [Preorder U] in
theorem Accept.allowed (m : V.Accept E r p x) :
    (H.language D).allowed (Order.succ i) {p.plan} (x.recd.data (Order.succ i)).block :=
  (m.1.valid _ le_rfl _ (admits_succ _ (H.persistent D) m.2.2.1 (H.sat_self _ _))).1

def Common (y : Answer A L X Z J U) : Prop :=
  ∃ e s, (D (Order.succ i)).accepts e p.plan ∧
    H.value (Order.succ i) e ≤ H.value (Order.succ i) (x.recd.data (Order.succ i)).block ∧
    H.value (Order.succ i) e ≤ H.value (Order.succ i) (y.recd.data (Order.succ i)).block ∧
    s ≤ x.aux ∧ s ≤ y.aux

structure Picks (V : Chart (H.language D) i P) (R : Presentation (H.language D) i)
    (E : DenseFamily A L U) where
  all : Query X Z J → Sparse R (Answer A L X Z J U)
  good : ∀ r p, ∀ x ∈ (all r).output p, V.Accept E r p x
  find : ∀ r p x, V.Accept E r p x → ∃ q ≤ p, ∃ y ∈ (all r).output q, Common q x y

end
end Moore.Iteration.Chart

namespace Moore.Relative
open Set Traces Mixed.Block Iteration.Chart Moore.Successor
open Iteration (Presentation Cond Skeleton Signals Books DenseFamily Chart)
noncomputable section
universe u
variable {A : Type u} {U Idx V J S : Type} [Preorder U] {T : Template}
  {C : Table T Idx S} {i : O}
  {H : Skeleton A (Alphabet J Idx V) (C.OrderSpace V)}
  {D : O → Signals A (Alphabet J Idx V)}
  {R : Presentation (H.language D) i}
  {b : Books (Cond _ R) Idx}
  {X Z I : Type} [PartialOrder X] [OrderBot X]
  {a a' c : O} {hc : Ordinal.omega 1 < c} {K : Key} {P : Stage X Z I a a' hc K}

theorem picks (eq : (D (Order.succ i)).accepts =
    C.accepts H (Order.succ i) (fun q : Cond _ R => q.plan) b)
    (al : C.Aligned H) {words : Idx → Word}
    (cc : Static (Cond _ R) U (C.row (Order.succ i) words))
    (W : Chart (H.language D) i P) (E : DenseFamily A (Alphabet J Idx V) U) :
    Nonempty (Picks W R E) := by
  let f := fun x : Answer A (Alphabet J Idx V) X Z I U =>
    ((x.recd.data (Order.succ i)).block,x.aux)
  have good (r) (p : Cond _ R) (x) (m : W.Accept E r p x) : (D (Order.succ i)).accepts (f x).1 p.plan := by
    have yes := Accept.allowed W E r p x m
    rcases yes with (nil|e)|⟨q,⟨z,hz,l⟩,hq⟩
    · change (D (Order.succ i)).accepts (x.recd.data (Order.succ i)).block _
      rw [nil]
      exact (D _).nil _
    · exact (singleton_ne_empty _ e).elim
    · obtain rfl := mem_singleton_iff.mp hz
      rw [eq] at hq ⊢
      exact C.accepts_down H _ _ b l hq
  choose M g h using fun r => selector eq al cc f (W.Accept E r)
    (fun p q l x => Accept.down W E r x l) (good r)
  refine ⟨⟨M,g,?_⟩⟩
  intro r p x m
  obtain ⟨q,l,y,my,z,hz⟩ := h r p x m
  exact ⟨q,l,y,my,z.1,z.2,hz⟩

end
end Moore.Relative
