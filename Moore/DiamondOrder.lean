import Moore.ChartSolve
import Moore.FixedGround
import Moore.SealRecipe

/-!
# The actual coding order from diamond

The ground master implication and the simultaneous preservation of the
unused products are proved for the very catalogues defining the order.
No separate hypothesis on successor transfers or on filter existence
occurs in the cardinal theorem.
-/
namespace Moore.Iteration.Ground
open Moore.Traces Cardinal Ordinal
open Continuum (Index)
noncomputable section

variable {θ κ : K} {T : Template}
  (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word)
  (ok : Coding.Targets T.key t) (h : Prepared θ) (lt : θ < κ)
  (pow : ∀ ρ < θ, κ ^ ρ ≤ κ)
  (scheduled : table.Scheduled (fun j => j.toOrd.val) θ.ord)

include ok h lt pow scheduled

theorem at_stage (i : O) (hi : i < θ.ord) :
    Relative.AtStage (data table t) (geometry table t) i := by
  intro R b e base
  let C : Coding.Data.Catalogue R := ⟨b.catalog,congrArg Signals.named e,congrArg Signals.test e⟩
  let V := legalChart table t ok C
  have a₀ := legalSetup table t ok C
  have cc := R.chain ((bounds table t h lt pow).chain.1 i hi)
  have sm : (a i) ≤ Order.cof (cuts i).a.ToType := by
    change a i ≤ Order.cof (a i).ord.ToType
    rw [cof_toType,(regular_a i).cof_ord]
  apply Relative.rule_of_general scheduled.roots
  intro U inst ne static d
  apply V.next_step (geometry table t) d a₀ (game i) base cc sm
  intro E
  exact Relative.picks (b := b) (congrArg Signals.accepts e) (fun _ _ => rfl) static V E

theorem iteration :
    ProductsAndOrder table t ∧
      ∀ α ≤ θ.ord, Relative.Base (geometry table t) α ∧
        Future.ForceAll table (fun j => j.toOrd.val) (data table t).order α :=
  of_local table t (bounds table t h lt pow) scheduled
    (at_stage table t ok h lt pow scheduled)

theorem result :
    ∃ U : Presentation (data table t).order θ.ord,
      Outcome (Cond _ U) θ κ ∧ Nonempty (Coding.Data.Bounds.PlanData (data table t) U) := by
  obtain ⟨U,o,z,_⟩ := (iteration table t ok h lt pow scheduled).1.2.2
  exact ⟨U,o,z⟩

end
end Moore.Iteration.Ground

namespace Moore.PathFamily
open Iteration Iteration.Ground Traces
open Continuum (Index)
open Cardinal
noncomputable section

theorem diamond_order {θ κ : K} (d : Diamond)
    (many : κ ≤ 2 ^ (ℵ₁ : Cardinal.{0})) (h : Prepared θ)
    (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ) :
    ∃ (T : Template) (C : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word),
      C.Scheduled (fun j => j.toOrd.val) θ.ord ∧ Coding.Targets T.key t ∧
      ProductsAndOrder C t ∧ ∀ α ≤ θ.ord, Relative.Base (geometry C t) α ∧
        Future.ForceAll C (fun j => j.toOrd.val) (data C t).order α := by
  obtain ⟨T,_,C,t,_,sched,_,ok,_⟩ := diamond_recipe d many h lt pow
  exact ⟨T,C,t,sched,ok,iteration C t ok h lt pow sched⟩

end
end Moore.PathFamily
