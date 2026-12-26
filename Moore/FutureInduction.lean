import Moore.FutureBoolean

/-!
The successor transfer may use the already proved Boolean bounds at
earlier cuts. This version does not require one universe containing
generic filters for its own prefix forcings.
-/
namespace Moore.Iteration.Future
open Traces Skolem
open Mixed.Block (Bundle)
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {α length : O} {U : Type} [Preorder U]
  {T : Template} {S Idx : Type} {C : Mixed.Block.Table T Idx S}
  {time : S → O} {G : Geometry F}

def ForceAll (C : Mixed.Block.Table T Idx S) (time : S → O)
    (F : Language A L W B) (i : O) : Prop :=
  ∀ R : Presentation F i, ∀ u : Bundle S Idx, u.Unused time i →
    ForceBound (Cond F R) (C.product u)

theorem Keeps.force {i : O} (keep : Keeps C time F i) : ForceAll C time F i :=
  fun R => (keeps_iff R).mp keep

/-- A transfer already established under earlier Boolean assumptions
can ignore the extra input to Transfer. -/
theorem of_successors {d : AntichainChoice U} {extra : Rule (Tag A L U)}
    (steps : Successors G d extra α) : Transfer C time G α U :=
  ⟨d,extra,fun s h cl mem i hi mi m _ => steps s h cl mem i hi mi m⟩

/-- Only earlier cuts, with arbitrary presentations of their own,
occur in the conditional hypothesis. -/
structure Relative (C : Mixed.Block.Table T Idx S) (time : S → O) (G : Geometry F)
    (length : O) : Prop where
  products : ∀ α ≤ length, (∀ i < α, ForceAll C time F i) →
    ∀ u : Bundle S Idx, u.Unused time α → Transfer C time G α (C.product u)
  unit : (∀ i < length, ForceAll C time F i) → Transfer C time G length Unit

theorem AllReplies.relative (r : AllReplies C time F length) (hF : Persistent F)
    (G : Geometry F) : Relative C time G length :=
  ⟨fun α ha _ u hu => (r.2 α ha u hu).transfer hF G,
   fun _ => r.1.transfer hF G⟩

theorem Relative.result (r : Relative C time G length) (hF : Persistent F)
    (scheduled : C.Scheduled time length) :
    Rich F length ∧ ∀ α ≤ length, Keeps C time F α ∧ ForceAll C time F α := by
  have keep : ∀ α ≤ length, Keeps C time F α := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα u hu
      have cc := scheduled.initial u (u.earlier hu zero_le)
      have step := r.products α hα (fun i hi => (ih i hi (hi.le.trans hα)).force) u hu
      refine step.bounded hF cc ?_
      intro i hi
      exact (ih i hi (hi.le.trans hα)).test scheduled.toAssignments (hi.trans_le hα)
        u (u.earlier hu (Order.succ_le_of_lt hi))
  have unit := r.unit (fun i hi => (keep i hi.le).force)
  obtain ⟨d,g,steps⟩ := unit.successors
    (fun i hi => (keep i hi.le).test_unit scheduled.toAssignments hi)
  exact ⟨Skolem.rich steps,fun α ha => ⟨keep α ha,(keep α ha).force⟩⟩

end
end Moore.Iteration.Future

namespace Moore.Iteration.Ground
open Moore.Traces Cardinal Ordinal
open Continuum (Index)
open Mixed.Block (Designated)
noncomputable section

variable {θ κ : K} {T : Template} {D : Type}

theorem relative_order (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word)
    (h : Prepared θ) (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ)
    (scheduled : table.Scheduled (fun j => j.toOrd.val) θ.ord)
    (rule : Future.Relative table (fun j => j.toOrd.val) (geometry table t) θ.ord) :
    ProductsAndOrder table t ∧
    ∀ α ≤ θ.ord, Future.ForceAll table (fun j => j.toOrd.val) (data table t).order α := by
  obtain ⟨models,keep⟩ := rule.result (data table t).persistent scheduled
  have b := bounds table t h lt pow
  obtain ⟨U,out,⟨z⟩⟩ := b.construct models
  exact ⟨⟨fun α ha => (keep α ha).1,models,U,out,⟨z⟩,⟨z.store b models⟩⟩,
    fun α ha => (keep α ha).2⟩

theorem allocate_relative (H : Designated T D) (many : κ ≤ #D)
    (h : Prepared θ) (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ) :
    ∃ (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word),
      table.Scheduled (fun j => j.toOrd.val) θ.ord ∧
      (∀ j k, ∃ d, table.paths j k = H.path d) ∧ Coding.Targets T.key t ∧
      (Future.Relative table (fun j => j.toOrd.val) (geometry table t) θ.ord →
        ProductsAndOrder table t ∧
        ∀ α ≤ θ.ord, Future.ForceAll table (fun j => j.toOrd.val) (data table t).order α) := by
  obtain ⟨table,t,scheduled,paths,ok,_⟩ := allocate_ground H many h lt pow
  exact ⟨table,t,scheduled,paths,ok,relative_order table t h lt pow scheduled⟩

end
end Moore.Iteration.Ground
