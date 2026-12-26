import PaperII.CHFirstSingle
import PaperII.FirstCollapse

/-! # First CH endpoint from preservation

The original ground need not satisfy CH. Totality and collapsing all
positive ordinals below the inaccessible already supply CH at the
endpoint. In particular no preliminary change of universe or transfer
of the measure is needed for this forcing.
-/
namespace PaperII.CHFirst
open Moore Moore.Iteration Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {θ : Long.K} (s : Source θ Measurable)

abbrev order := Aside.order s ACode.a (tests s)
abbrev forcing := Whole (Aside.Labels s)

theorem result (pr : Aside.Preservation (tests s)) :
    let _ := (order s).last
    let R := forcing s
    #R ≤ θ ∧ TotalProper R ∧ CHDom.Frame R θ ∧ Target.Effects R θ ∧
      Boolean.Forces R ACode.a ∧ Realizes R PaperII.P ℵ₁ := by
  let _ := (order s).last
  obtain ⟨_,ef,y⟩ := FirstCollapse.first_of_rules pr (single s)
  exact ⟨(s.bounded s.line).whole s.inaccessible,Aside.total pr (single s),
    Aside.endpoint pr (single s),ef,Aside.literal pr (single s),y⟩

end
end PaperII.CHFirst
