import PaperII.SmallIteration
import PaperII.TowerStep
/-! # Successor conditions for the long iteration of B and U -/
namespace PaperII.Small
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open CHSecond
open scoped Classical
noncomputable section
variable {θ : Long.K} {P E : Type} [Preorder P]

def test (L : Book θ) : Rule L := fun j O F =>
  Towers.Common O F (Towers.generic O) ∧ Towers.TowerStep O F ∧
  ∃ (Y : Type) (T : @Mix.System _ Y O) (c : @Mix.Coding _ _ O T (L j)), F = c.order

end
end PaperII.Small
