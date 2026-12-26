import PaperII.HighSecondSupply
import PaperII.ProductIndex
import PaperII.Fixed
import Moore.GroundPrepared
import Neutral.Connect

/-! # The high side of the second sentence from the original ground

No preliminary diamond or cardinal arithmetic assumption is used.
The first letter of the set forcing simultaneously numbers histories
and prepares the trees. The formal conclusion is a single small order
with all the required Boolean values in the original Lean universe.
-/
namespace PaperII.HighSecond
open Cardinal Moore Moore.Iteration Neutral
variable {θ κ : Cardinal.{0}}

theorem achieves (h : Ground.Prepared θ) (lt : θ < κ) (pow : κ ^ ℵ₀ ≤ κ) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Local.Achieves R θ κ := by
  let L := concrete h lt pow
  obtain ⟨T,o⟩ := L.outcome
  exact ⟨Cond _ T,inferInstance,inferInstance,o,L.traces L.topModel T,
    PsiBool.scheduled_closed o lt (Program.supply (P := L) rfl T)⟩

theorem above (h : θ.IsInaccessible) : Product.Above θ Q := by
  intro κ lt pow
  obtain ⟨R,s,n,u⟩ := achieves (Ground.Prepared.of_inaccessible h) lt pow.le
  exact ⟨R,s,n,⟨u.1.chain,u.1.second⟩,u.1.upper,u.1.lower,
    Boolean.second_large u.1 lt u.2.2.1⟩

end PaperII.HighSecond
