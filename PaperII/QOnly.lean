import PaperII.Reduction
import PaperII.HighSecond

/-! # The full range of targets for Q from inaccessibility alone -/
namespace PaperII

theorem qOnly : InaccessibleCases Q :=
  qReduction (fun _ => HighSecond.above)

theorem remaining (highP : ∀ θ, θ.IsInaccessible → Product.Above θ P) :
    MainTheorems P Q :=
  reduction highP (fun _ => HighSecond.above)

end PaperII
