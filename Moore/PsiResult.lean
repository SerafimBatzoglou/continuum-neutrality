import Moore.PsiScan
import Moore.FutureGround

/-!
# Boolean Ψ for the particular ground forcing

BookGraphs is proved here for the explicit ground recipe. The residual
forcing hypothesis used by the final theorems is model availability
(Rich), or the independently specified local reply condition implying it.
-/

namespace Moore.PsiBool.Concrete
noncomputable section
open scoped Flypitch bSet Classical
open Cardinal Ordinal
open Moore.Iteration Moore.Iteration.Ground
open Moore.Coding.Data.Bounds (PlanData)
open Moore.PhiTree.Boolean (closed continuumEq)
open Continuum.SmallName.Internal (atMost)
open Continuum (Index Value)

variable {θ κ : Cardinal.{0}} {T : Template}
    (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Moore.Word)
    {U : Presentation (Ground.data table t).order θ.ord}
    (ok : Coding.Targets T.key t)
    (assign : table.Assignments (fun j => j.toOrd.val) θ.ord)
    (h : Prepared θ)
    (rich : Rich (Ground.data table t).order θ.ord)
    (o : Outcome (Cond _ U) θ κ)

include ok h rich o in
theorem ground_reads (z : PlanData (Ground.data table t) U) (j : Index θ) (l : Index κ)
    (live : Ladder (Arrange.label z l j)) :
    Reads θ (groundKey (Cond _ U) T) (Arrange.projected z l j) := by
  let R := Arrange.series (frame table t ok rich o j) z l live
  exact R.reads T rfl (Arrange.projected_ladder z l live) (ord_high j.toOrd.val)
    (ord_lt_ord.mpr (a_lt_b j.toOrd.val)) (ord_lt_ord.mpr (b_lt_c j.toOrd.val))
    (ord_lt_ord.mpr (h.c_lt j.toOrd.val j.toOrd.property))

include ok assign h rich o in
theorem book_graphs (z : PlanData (Ground.data table t) U) : BookGraphs z := by
  apply Delivery.book_graphs z assign
  intro α lt
  let j : Index θ := ToType.mk ⟨α,lt⟩
  exact ⟨j,by simp [j,ToType.toOrd],ground_reads table t ok h rich o z j⟩

def Result (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Moore.Word) :=
  ∃ U : Presentation (Ground.data table t).order θ.ord, Outcome (Cond _ U) θ κ ∧
    Fol.boolean_realize_sentence (_root_.V (Value (Cond _ U))) (closed Syntax.psi) = ⊤ ∧
    Fol.boolean_realize_sentence (_root_.V (Value (Cond _ U))) (atMost 2) = ⊥ ∧
    continuumEq (Cond _ U) κ = ⊤

variable (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ)

include ok assign h rich lt pow in
theorem result : Result table t := by
  let b := Ground.bounds table t h lt pow
  obtain ⟨U,o,⟨z⟩⟩ := b.construct rich
  exact ⟨U,o,plan_closed b o z (book_graphs table t ok assign h rich o z)⟩

open Fol in
theorem independent {P : Type} [Preorder P] [Nonempty P]
    (yes : Fol.boolean_realize_sentence (_root_.V (Value P)) (closed Syntax.psi) = ⊤)
    (no : Fol.boolean_realize_sentence (_root_.V (Value P)) (atMost 2) = ⊥) :
    ¬ (ZFC ⊢ₛ' (bd_imp (closed Syntax.psi) (atMost 2) : Fol.sentence L_ZFC)) := by
  intro pr
  let p : P := Classical.choice inferInstance
  have a : Continuum.SmallName.Internal.forcedAt p (closed Syntax.psi) :=
    Value.le_cone.mpr (by rw [yes]; trivial)
  have b := Value.le_cone.mp (Continuum.SmallName.Internal.modus pr a)
  rw [no] at b
  exact b

open Fol in
theorem Result.no_bound {table : Mixed.Block.Table T (Index κ) (Index θ)} {t : O → Moore.Word}
    (r : Result table t) :
    ¬ (ZFC ⊢ₛ' (bd_imp (closed Syntax.psi) (atMost 2) : Fol.sentence L_ZFC)) := by
  obtain ⟨U,_,yes,no,_⟩ := r
  exact independent (P := Cond _ U) yes no

include ok h lt pow in
theorem of_replies (schedule : table.Scheduled (fun j => j.toOrd.val) θ.ord)
    (reply : Future.AllReplies table (fun j => j.toOrd.val) (Ground.data table t).order θ.ord) :
    Result table t := by
  obtain ⟨models,_⟩ := reply.result (Ground.data table t).persistent
    (Ground.geometry table t) schedule
  exact result table t ok schedule.toAssignments h models lt pow

include h lt pow in
theorem allocate {D : Type} (paths : Mixed.Block.Designated T D) (many : κ ≤ #D) :
    ∃ (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Moore.Word),
      table.Scheduled (fun j => j.toOrd.val) θ.ord ∧
      (∀ j k, ∃ d, table.paths j k = paths.path d) ∧
      Coding.Targets T.key t ∧
      (Rich (Ground.data table t).order θ.ord → Result table t) ∧
      (Future.AllReplies table (fun j => j.toOrd.val) (Ground.data table t).order θ.ord →
        Result table t) := by
  obtain ⟨L,r,s,p,good,_⟩ := Ground.allocate_ground paths many h lt pow
  exact ⟨L,r,s,p,good,fun rich => result L r good s.toAssignments h rich lt pow,
    of_replies L r good h lt pow s⟩

end
end Moore.PsiBool.Concrete
