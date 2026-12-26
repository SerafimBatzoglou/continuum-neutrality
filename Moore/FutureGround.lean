import Moore.GroundIteration
import Moore.FutureReply
import Moore.BlockFinal

/-!
Ground consequences for a table allocated among the designated branches.
The local interpretation and reply data remain hypotheses.
-/
namespace Moore.Iteration.Ground
open Moore.Traces Cardinal Ordinal
open Continuum (Index)
open Mixed.Block (Designated)
noncomputable section

variable {θ κ : K} {T : Template} {D : Type}

def ProductsAndOrder (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word) : Prop :=
  (∀ α ≤ θ.ord, Future.Keeps table (fun j => j.toOrd.val) (data table t).order α) ∧
  Rich (data table t).order θ.ord ∧
  ∃ U : Presentation (data table t).order θ.ord,
    Outcome (Cond _ U) θ κ ∧ Nonempty (Coding.Data.Bounds.PlanData (data table t) U) ∧
    Nonempty (Archive (data table t).order (Cond _ U) (Index θ) ×
      Log (Cond _ U) (Index θ) (Index κ))

theorem products_and_order (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word)
    (h : Prepared θ) (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ)
    (scheduled : table.Scheduled (fun j => j.toOrd.val) θ.ord)
    (reply : Future.AllReplies table (fun j => j.toOrd.val) (data table t).order θ.ord) :
    ProductsAndOrder table t := by
  obtain ⟨models,keep⟩ := reply.result (data table t).persistent (geometry table t) scheduled
  have b := bounds table t h lt pow
  obtain ⟨U,out,⟨z⟩⟩ := b.construct models
  exact ⟨keep,models,U,out,⟨z⟩,⟨z.store b models⟩⟩

theorem allocate_ground (H : Designated T D) (many : κ ≤ #D)
    (h : Prepared θ) (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ) :
    ∃ (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word),
      table.Scheduled (fun j => j.toOrd.val) θ.ord ∧
      (∀ j k, ∃ d, table.paths j k = H.path d) ∧
      Coding.Targets T.key t ∧
      (Future.AllReplies table (fun j => j.toOrd.val) (data table t).order θ.ord →
        ProductsAndOrder table t) := by
  have pos : 0 < θ.ord := lt_ord.mpr (by
    simpa using aleph0_pos.trans (aleph0_lt_aleph_one.trans h.large))
  have inf : ℵ₀ ≤ κ := ((aleph0_lt_aleph_one.trans h.large).trans lt).le
  obtain ⟨table,scheduled,paths⟩ := H.allocate pos inf lt.le many
  obtain ⟨t,ok⟩ := Coding.targets T.key
  exact ⟨table,t,scheduled,paths,ok,products_and_order table t h lt pow scheduled⟩

end
end Moore.Iteration.Ground
