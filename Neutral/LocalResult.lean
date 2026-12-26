import Neutral.LocalPins
import Neutral.LocalPaths
import Neutral.LocalGround

/-! Singular targets. The result uses no bound on κ^ℵ₁. -/
namespace Neutral.Local
open Moore Moore.Iteration Moore.Iteration.Ground Moore.PsiBool
open Moore.Coding.Data.LocalBounds (PlanData)
open Continuum (Index Value)
open Cardinal Ordinal
noncomputable section
variable {θ κ : Cardinal.{0}} {T : Template}
  (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : Traces.O → Moore.Word)
  {U : Presentation (Ground.data table t).localOrder θ.ord}
  (h : Prepared θ) (lt : θ < κ) (pow : κ ^ ℵ₀ ≤ κ)
  (ok : Coding.Targets T.key t)
  (scheduled : table.Scheduled (fun j => j.toOrd.val) θ.ord)

def stage (h : Prepared θ) (ok : Coding.Targets T.key t)
    (scheduled : table.Scheduled (fun j => j.toOrd.val) θ.ord)
    (rich : Rich (Ground.data table t).localOrder θ.ord)
    (o : Outcome (Cond _ U) θ κ) (z : PlanData (Ground.data table t) U) (j : Index θ) :
    Stage U (z.earlier j) (z.project j) ((z.book j).checked (z.full j)) T where
  a := (a j.toOrd.val).ord
  bCut := (b j.toOrd.val).ord
  c := (c j.toOrd.val).ord
  high := ord_high j.toOrd.val
  ab := ord_lt_ord.mpr (a_lt_b j.toOrd.val)
  bc := ord_lt_ord.mpr (b_lt_c j.toOrd.val)
  below := ord_lt_ord.mpr (h.c_lt j.toOrd.val j.toOrd.property)
  X := LocalRows.Carrier (Ground.data table t) j
  rows := LocalRows.rows (LocalConcrete.frame table t ok rich o j)
  tests := LocalRows.tests (LocalConcrete.frame table t ok rich o j) z
  write := LocalPaths.writes z j scheduled.toAssignments

def Achieves (P : Type) [Preorder P] [Nonempty P] (θ κ : Cardinal.{0}) : Prop :=
  Outcome P θ κ ∧ Traces P ∧
    Fol.boolean_realize_sentence (_root_.V (Value P)) (PhiTree.Boolean.closed Syntax.psi) = ⊤ ∧
    Fol.boolean_realize_sentence (_root_.V (Value P)) (Continuum.SmallName.Internal.atMost 2) = ⊥ ∧
    PhiTree.Boolean.continuumEq P κ = ⊤

include h lt pow ok scheduled in
theorem scheduled_result :
    ∃ U : Presentation (Ground.data table t).localOrder θ.ord, Achieves (Cond _ U) θ κ := by
  let m := localBounds table t h lt pow
  have models := local_models table t h lt pow ok scheduled
  obtain ⟨U,o,⟨z⟩⟩ := m.construct models
  refine ⟨U,o,of_rich U (models _ le_rfl),closed h.regular h.large m.chain.2 z.project
    (fun j => (z.book j).checked (z.full j)) T ?_ o lt⟩
  intro α ha
  let j : Index θ := ToType.mk ⟨α,ha⟩
  exact ⟨j,by simp [j,ToType.toOrd],⟨stage table t h ok scheduled (models _ le_rfl) o z j⟩⟩

include h lt pow in
theorem result (d : PathFamily.Diamond) (many : κ ≤ 2 ^ (ℵ₁ : Cardinal.{0})) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Achieves P θ κ := by
  obtain ⟨T,H,_⟩ := PathFamily.diamond_designated d many
  have inf := aleph0_lt_aleph_one.trans h.large
  have pos : 0 < θ.ord := lt_ord.mpr (by simpa using aleph0_pos.trans inf)
  obtain ⟨C,sched,_⟩ := H.allocate pos (inf.trans lt).le lt.le (mk_ord_toType κ).ge
  obtain ⟨t,tg⟩ := Coding.targets T.key
  obtain ⟨U,ans⟩ := scheduled_result C t h lt pow tg sched
  exact ⟨Cond _ U,inferInstance,inferInstance,ans⟩

end
end Neutral.Local
