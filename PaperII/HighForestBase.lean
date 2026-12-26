import PaperII.HighRandomPrior
import Neutral.Encode

/-! # Boolean inputs of a countable random-stage circuit

The constant labels do not supply any random event. The independent
prefix parameter of the gate supplies its constant contribution.
-/
namespace PaperII.HighRandom
open Continuum Moore Moore.Reading Moore.PsiBool Neutral Neutral.Probability DBool
noncomputable section
variable {P X : Type} [Preorder P] {δ : I}

def source (D : Data (Cond P X)) : Probability.Label δ → Value (Cond P X)
  | .history i k => cell D 6 (lv i.val) k
  | .ladder d _ k j => entry D (lv d) k (lv j)
  | .on | .off => ⊥

end
end PaperII.HighRandom
