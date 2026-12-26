import Moore.HullAmbient
import Moore.IterationContinuum

/-!
# Cardinal conclusions with ground hulls constructed

This version of the cardinal theorem takes a concrete geometry and
the successor implication for ambient models closed under one fixed
system of countable-valued operations. Neither an existence assumption
on elementary submodels nor a separate bound on heights is needed.
-/

namespace Moore.Iteration.Skolem

open Moore.Traces Set Cardinal
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {G : Geometry F} {C : AntichainChoice U}
  {E : Type*} {g : Rule E} {α : O} {θ τ : Cardinal.{0}}

theorem AmbientStep.rich {D : AntichainChoice Unit} {code : Tag A L Unit ↪ E}
    (step : AmbientStep G D α g code) : Rich F α :=
  Skolem.rich step.induction

theorem AmbientStep.future {code : Tag A L U ↪ E} (step : AmbientStep G C α g code)
    (hF : Persistent F) (cc : Continuum.CCC U) (T : AntichainName F α U)
    {p : Plan A L} (hp : Good F α p) :
    ∃ q, Good F α q ∧ Through F α q p ∧
      {x | ∃ u, Good F α u ∧ Through F α u q ∧ T.decides u x}.Countable :=
  antichain_bound hF cc step.induction T hp

theorem AmbientStep.cardinals {D : AntichainChoice Unit} {code : Tag A L Unit ↪ E}
    (step : AmbientStep G D θ.ord g code) (hF : Persistent F) (reg : θ.IsRegular)
    (hθ : ℵ₁ < θ) (hpow : ∀ ρ < θ, ρ ^ ℵ₀ < θ)
    (le : θ < τ) (pow : ∀ ρ < θ, τ ^ ρ ≤ τ)
    (a : O → Cardinal.{0}) (inc : Monotone a)
    (small : ∀ β < θ.ord, a β < θ ∧ SmallLevel F β (a β))
    (blocks : ∀ i, Order.succ i < θ.ord → CC F i (a i) → BlockCC F i (a (Order.succ i)))
    (live : Nonvacuous F θ.ord)
    (labels : Lists τ (Set.univ : Set L)) (K : FirstCohen F τ) :
    ∃ T : Presentation F θ.ord, Outcome (Cond F T) θ τ :=
  cardinal_result hF reg hθ hpow le pow a inc small blocks step.rich live
    (G.heights θ.ord) labels K

end
end Moore.Iteration.Skolem
