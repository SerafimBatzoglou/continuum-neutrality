import Moore.Along
import Moore.GroundChart

/-!
# Ground charts with local readings

The geometric data of the chart are fixed. A countable list of
dense sets is allowed to depend on the external condition q.
For any family meeting them, one ladder per label works for all
its upper tests and every legal lower node.
-/
namespace Moore.Iteration.Chart
open Traces Ordinal Reading Set Successor Game.Forced
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
    {X Z J : Type} [PartialOrder X] [OrderBot X]
    {F : Language A L (Set (Plan A L)) B} {i : O}
    {a b c : O} {hc : ω₁ < c} {K : Key} {P : Stage X Z J a b hc K}

structure Setup (V : Chart F i P) (R : Presentation F i) : Prop where
  nil : P.body ⊥ = ∅
  stamp : ∀ j : c.ToType, V.item (P.stamp j) = F.obj j.toOrd.val
  along : ∀ (p : Cond _ R) (q : Stage.Step X Z J), Along p fun g =>
    ∃ E : J → LadderTable, (∀ j, GoodLadder (E j)) ∧
      (∀ y ∈ q.nodes, y ≠ ⊥ → ∀ t ∈ q.tests y, ∀ x, x ≠ ⊥ → x < y →
        (F.read (Order.succ i) (Cond.plan '' g) (V.label t.1) (V.node y) (V.node x) ↔
          Pass (E t.1) a b hc (P.node x) (P.node y) (P.target y))) ∧
      (∀ j x y, x ≠ ⊥ → x < y → PairOK (E j) a b (P.node x) (P.node y)) ∧
      ∀ m, m ≠ ⊥ → Game.Cuts.Ladders a b (P.node m) E

end Moore.Iteration.Chart
