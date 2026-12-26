import PaperII.HighPathWide
import PaperII.HighCube

/-!
# Uniform tree certificates for the final named random extensions

One countable support iteration, chosen at θ before choosing the
cube, treats the compact requests, ordinary trees and random trees.

* HighPathListed transports exhaustive branch lists across a dense
  rectangular presentation of the closed collapse. Exhaustion is
  used only at that step.
* HighPathHot and HighPathFew prove the bound on rich predecessors
  by testing finite simultaneous decisions on positive pieces. This
  replaces weak-star limits in the proof of the chain condition.
* HighPathSheetCost charges a finite union of comparison events.
  Its volume may be smaller than the sum of the individual costs.
  The same cross-pair estimate bounds the extra charge on a union of
  two conditions. HighPathAuction proves the relative chain condition.
* HighPathProf transfers the finite inequalities through projection
  and through cube embeddings. HighPathAlarm gives the coloring by
  taking the least trial free of earlier conflicts.
* HighPathWide handles all small-cube inputs by scheduling their
  Boolean names. HighCube allows the reduction to the small cube
  to depend on the prefix generic.

The conclusion is the tree certificate needed by Forest.phi.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Cardinal
noncomputable section

namespace Rain
open PaperII.HighRandom

theorem certified {θ : K} (h : θ.IsInaccessible) (X : Type) (x : ℵ₁ ≤ #X) :
    let _ := (Forest.program (scheme θ)).run.last
    Neutral.WeakTree.Certified (Cond (Weak.Poset θ) X) := by
  let _ := (play θ).run.last
  have t := Neutral.Local.of_proper ((play θ).prepared h).2.1
  apply extension h X
  intro T
  obtain ⟨U,b,e⟩ := reduction t x T
  exact ⟨U,idProj _,fun p => ⟨p,rfl⟩,b,e⟩

end Rain

end
end PaperII.HighPath
