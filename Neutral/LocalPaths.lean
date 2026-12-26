import Neutral.Schedule
import Moore.PsiDelivery

/-! Direct verification of the path-reading law for the new localOrder.
Adapt the reduction from Moore.PsiDelivery to the manual votes. -/
namespace Moore.PsiBool
noncomputable section
open Ordinal Cardinal Set Moore.Iteration
open Continuum (Value Index)
open Continuum.BooleanTest (pull)
open scoped Classical

namespace LocalPaths
open Moore.Mixed.Block
open Moore.Coding.Data.LocalBounds (PlanData)
universe u
variable {A : Type u} {θ τ : Cardinal.{0}} {T : Template} {M : Coding.Data A T θ τ}
    {U : Presentation M.localOrder θ.ord} (z : PlanData M U) (j : Index θ)

abbrev level (j : Index θ) := Order.succ j.toOrd.val
abbrev label (j : Index θ) (p : Cond _ U) := (p.plan.data (level j)).block
abbrev raw (j : Index θ) (p : Cond _ U) := unpack (label j p)
abbrev bitName (k : Index τ × ℕ) := pull (z.project j).map ((z.book j).book k.1 k.2)

theorem vote (p : Cond _ U) (k : Index τ × ℕ) (d : Bool) :
    M.table.stageVote M.base (level j) (fun q : Cond _ (z.earlier j) => q.plan)
      (z.book j) p.plan k d ↔ (decided (bitName z j k) d).atCond p := by
  let b := (z.project j).map.proj p
  let f := fun q : Cond _ (z.earlier j) => q.plan
  have eq : M.table.stageVote M.base (level j) f (z.book j) p.plan k d ↔
      M.table.stageVote M.base (level j) f (z.book j) b.plan k d :=
    ⟨M.table.stageVote_down M.base _ f _ ((M.base.through M.localRecord _ _ _).mp ((z.project j).down p)),
     M.table.stageVote_down M.base _ f _ ((M.base.through M.localRecord _ _ _).mp ((z.project j).up p))⟩
  rw [eq,M.table.stageVote_plan M.base M.localRecord]
  cases d
  · constructor
    · intro h q l e
      exact h _ ((z.project j).map.mono l) e
    · intro h q l e
      obtain ⟨r,a,c⟩ := (z.project j).map.lift p q l
      exact h r a (((z.book j).book k.1 k.2).down c e)
  · rfl

theorem check (p : Cond _ U) :
    Check (M.table.paths (M.table.stage (level j)))
      (fun k d => (decided (bitName z j k) d).atCond p) (raw j p) := by
  let H := M.base
  let f := fun q : Cond _ (z.earlier j) => q.plan
  have h := (p.good.valid (level j) (Order.succ_le_of_lt j.toOrd.property)
    {p.plan} (H.sat_self _ _)).1
  have a : (M.localRecord (level j)).accepts (label j p) p.plan := by
    rcases h with (e|e)|⟨q,⟨r,hr,l⟩,t⟩
    · rw [show label j p = none from e]
      exact (M.localRecord _).nil _
    · exact (singleton_ne_empty _ e).elim
    obtain rfl := mem_singleton_iff.mp hr
    unfold level at t ⊢
    rw [z.eq j] at t ⊢
    exact M.table.stageAccepts_down H _ f _ l t
  unfold level at a
  rw [z.eq j] at a
  have c : Check (M.table.paths (M.table.stage (level j)))
      (M.table.stageVote H (level j) f (z.book j) p.plan) (raw j p) := a.2
  exact ⟨fun x hx => ⟨(c.branch _ hx).1,(vote z j p _ _).mp (c.branch _ hx).2⟩,
    c.unique,fun x hx => ⟨(c.color _ hx).1,(vote z j p _ _).mp (c.color _ hx).2⟩,c.safe⟩

theorem mono {p q : Cond _ U} (h : p ≤ q) :
    value (M.table.paths (M.table.stage (level j))) (raw j p) ≤
    value (M.table.paths (M.table.stage (level j))) (raw j q) :=
  ((M.base.step M.localRecord _ _ _).mp (h _ (Order.succ_le_of_lt j.toOrd.property))).2.2

theorem extend (p : Cond _ U) (r : Raw (Index τ) (Coding.Bits τ))
    (c : Check (M.table.paths (M.table.stage (level j)))
      (fun k d => (decided (bitName z j k) d).atCond p) r)
    (le : value (M.table.paths (M.table.stage (level j))) r ≤
      value (M.table.paths (M.table.stage (level j))) (raw j p)) :
    ∃ q ≤ p, raw j q = r := by
  let d := pack (J := Index τ) r
  let e := FirstCohen.replace (p.plan.data (level j)) d
  have a : (M.localRecord (level j)).accepts d p.plan := by
    unfold level
    rw [z.eq j]
    change M.table.stageAccepts M.base (level j) (fun q : Cond _ (z.earlier j) => q.plan)
      (z.book j) d p.plan
    rw [Mixed.Block.Table.stageAccepts,show unpack d = r from unpack_pack _]
    exact ⟨rfl,fun x hx => ⟨(c.branch _ hx).1,(vote z j p _ _).mpr (c.branch _ hx).2⟩,
      c.unique,fun x hx => ⟨(c.color _ hx).1,(vote z j p _ _).mpr (c.color _ hx).2⟩,c.safe⟩
  have ha : Order.succ j.toOrd.val ≤ θ.ord := Order.succ_le_of_lt j.toOrd.property
  suffices ∃ q ≤ p, q.plan.data (level j) = e ∧ q.plan.gens = p.plan.gens by
    obtain ⟨q,m,g,_⟩ := this
    exact ⟨q,m,by rw [raw,label,g]; exact unpack_pack _⟩
  apply changeEntry p ha e (p.good.typed _) ⟨Subset.rfl,Subset.rfl⟩
  intro w h
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩ := (p.good.valid _ ha w h).2
  refine ⟨⟨Or.inr ⟨p.plan,h,a⟩,a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩,?_⟩
  change value (M.table.paths (M.table.stage (level j))) (unpack d) ≤
    value (M.table.paths (M.table.stage (level j))) (raw j p)
  rwa [show unpack d = r from unpack_pack _]

def block : RawRead.Block (Cond _ U)
    (M.table.paths (M.table.stage (level j))) (Coding.Bits τ) where
  names := bitName z j
  raw := raw j
  check := check z j
  mono := mono j
  extend := extend z j

theorem writes (h : M.table.Assignments (fun i => i.toOrd.val) θ.ord) (k : Index τ) :
    Writes (groundKey (Cond _ U) T)
      (fun n => pull (z.project j).map ((z.book j).book k n)) :=
  (RawRead.laws (block z j) (M.table.sides (M.table.stage (level j))) k
    (h.roots _ _) (h.normal _ _)).writes

end LocalPaths
end
end Moore.PsiBool
