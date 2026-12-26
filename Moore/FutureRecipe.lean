import Moore.PathFamily
import Moore.FutureInduction
import Moore.FutureCapture

/-!
Ground statement with the external layer theorem and the conditional
successor transfer separated. The exact scheduled family is retained.
-/
namespace Moore.PathFamily
open Iteration Iteration.Ground Traces
open Continuum (Index)
open Cardinal
noncomputable section

theorem relative_recipe {θ κ : K} (external : BinaryLayerTheorem) (diamond : Diamond)
    (many : κ ≤ 2 ^ (ℵ₁ : Cardinal.{0})) (h : Prepared θ)
    (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ) :
    ∃ (T : Template) (H : Mixed.Block.Designated T (Index κ))
      (C : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word),
      (∀ p n d i, {u | (H.trees p n d).tree.ht u = i}.Countable) ∧
      C.Scheduled (fun j => j.toOrd.val) θ.ord ∧
      (∀ j k, ∃ d, C.paths j k = H.path d) ∧ Coding.Targets T.key t ∧
      (Future.Relative C (fun j => j.toOrd.val) (geometry C t) θ.ord →
        ProductsAndOrder C t ∧
        ∀ α ≤ θ.ord, Future.ForceAll C (fun j => j.toOrd.val) (data C t).order α) := by
  obtain ⟨T,H,count⟩ := designated external diamond many
  obtain ⟨C,t,s,paths,ok,run⟩ := allocate_relative H (mk_ord_toType κ).ge h lt pow
  exact ⟨T,H,C,t,count,s,paths,ok,run⟩

end
end Moore.PathFamily
