import Neutral.CubeBound
import Neutral.Coherent
/-! Product random forcing. The D component is the regular-open
name interpretation in Coherent. Compilation to the literal sentence is separate. -/
namespace Neutral.Random
open Moore Moore.PhiTree.Boolean Cardinal Continuum
open Continuum.SmallName.Internal (atMost)
open Fol (boolean_realize_sentence)
open scoped Flypitch bSet
noncomputable section
variable {τ : Cardinal.{0}}

theorem result (pfa : PhiTree.PFA) (i : ℵ₀ ≤ τ) (h : τ ^ ℵ₀ ≤ τ) :
    CCC (OrderP τ) ∧ #(OrderP τ) ≤ τ ∧ continuumEq (OrderP τ) τ = ⊤ ∧
      named (prob τ) = ⊤ ∧
      (ℵ_ 2 < τ → boolean_realize_sentence (_root_.V (Value (OrderP τ))) (atMost 2) = ⊥) :=
  ⟨Condition.ccc _,(bound i h).1,continuum i h,named_top pfa _,continuum_large⟩

end
end Neutral.Random
