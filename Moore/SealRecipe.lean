import Moore.SealDiamond
import Moore.FutureRecipe

/-!
# Ground products directly from diamond

The combinatorial preparation for the coding iteration follows
from diamond and the ground arithmetic. Only the subsequent
forcing transfer is conditional on Future.Relative.
-/

namespace Moore.PathFamily
open Iteration Iteration.Ground Traces
open Continuum (Index)
open Cardinal
noncomputable section

theorem diamond_template (d : Diamond) :
    ∃ (T : Template) (H : Mixed.Block.Designated T Path),
      ∀ p n b i, {u | (H.trees p n b).tree.ht u = i}.Countable :=
  template binaryLayerTheorem d

theorem diamond_designated {κ : K} (d : Diamond) (many : κ ≤ 2 ^ (ℵ₁ : Cardinal.{0})) :
    ∃ (T : Template) (H : Mixed.Block.Designated T (Index κ)),
      ∀ p n b i, {u | (H.trees p n b).tree.ht u = i}.Countable :=
  designated binaryLayerTheorem d many

theorem diamond_recipe {θ κ : K} (diamond : Diamond)
    (many : κ ≤ 2 ^ (ℵ₁ : Cardinal.{0})) (h : Prepared θ)
    (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ) :
    ∃ (T : Template) (H : Mixed.Block.Designated T (Index κ))
      (C : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word),
      (∀ p n d i, {u | (H.trees p n d).tree.ht u = i}.Countable) ∧
      C.Scheduled (fun j => j.toOrd.val) θ.ord ∧
      (∀ j k, ∃ d, C.paths j k = H.path d) ∧ Coding.Targets T.key t ∧
      (Future.Relative C (fun j => j.toOrd.val) (geometry C t) θ.ord →
        ProductsAndOrder C t ∧
        ∀ α ≤ θ.ord, Future.ForceAll C (fun j => j.toOrd.val) (data C t).order α) :=
  relative_recipe binaryLayerTheorem diamond many h lt pow

end
end Moore.PathFamily
