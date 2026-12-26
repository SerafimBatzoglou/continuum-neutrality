import Moore.PsiRaw

/-!
# Direct block extensions in the ground presentation

The lower prefix of a condition interprets a vote exactly at its
projection. Replace one successor label, leaving all lower levels intact.
Persistence then revalidates every higher level. This proves the path
half of BookGraphs without a generic object.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Cardinal Set Moore.Iteration
open Continuum (Value Index)
open Continuum.BooleanTest (pull)
open scoped Classical

section Change
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
    [PartialOrder B] [OrderTop B] {α i : O} {F : Language A L W B}

theorem changeEntry {U : Presentation F α} (p : Cond _ U) (ha : Order.succ i ≤ α)
    (e : Entry A L) (ty : Typed F (Order.succ i) e)
    (sub : Enlarges e (p.plan.data (Order.succ i)))
    (run : ∀ w, F.admits (Order.succ i) w p.plan →
      Checks F (Order.succ i) (F.nodes p.plan.gens (Order.succ i)) e w ∧
      Moves F (Order.succ i) e (p.plan.data (Order.succ i)) w) :
    ∃ q ≤ p, q.plan.data (Order.succ i) = e ∧ q.plan.gens = p.plan.gens := by
  let j := Order.succ i
  let r : Iteration.Plan A L := ⟨p.plan.gens,Function.update p.plan.data j e⟩
  have top : r.data j = e := Function.update_self ..
  have off (k) (h : k ≠ j) : r.data k = p.plan.data k := Function.update_of_ne h _ _
  have unchanged (k) (hk : k ≠ j) : Step F k r p.plan := by
    unfold Step
    rw [off k hk]
    exact ⟨Subset.rfl,en_self _,fun _ _ => le_rfl⟩
  have earlier : ∀ k < j, Step F k r p.plan := fun k h => unchanged k h.ne
  have ext : Through F α r p.plan := by
    intro k _
    by_cases h : k = j
    · subst k
      unfold Step
      rw [top]
      exact ⟨Subset.rfl,sub,fun w h => (run w (U.persistent _ _ _ earlier w h)).2⟩
    exact unchanged k h
  have good : Good F α r := by
    refine ⟨p.good.gen,?_,p.good.chain,?_,?_⟩
    · obtain ⟨s,hs,empty⟩ := p.good.data
      refine ⟨insert j s,?_,?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact ⟨ha,i,rfl⟩
        exact hs _ hk
      intro k hk
      simp only [Finset.mem_insert,not_or] at hk
      exact (off _ hk.1).trans (empty k hk.2)
    · intro k
      by_cases h : k = j
      · rw [h,top]; exact ty
      rw [off _ h]; exact p.good.typed _
    · intro k hk w hw
      have v := persist F U.persistent ext hk hw
      by_cases h : k = j
      · subst k
        rw [top]
        exact (run w v).1
      rw [off _ h]
      exact p.good.valid _ hk _ v
  obtain ⟨q,hq⟩ := U.cover good
  exact ⟨q,show Through F α q.plan p.plan by rwa [hq],by rw [hq]; exact top,
    by rw [hq]⟩

end Change

namespace Delivery
open Moore.Mixed.Block
open Moore.Coding.Data.Bounds (PlanData)
universe u
variable {A : Type u} {θ τ : Cardinal.{0}} {T : Template} {M : Coding.Data A T θ τ}
    {U : Presentation M.order θ.ord} (z : PlanData M U) (j : Index θ)

abbrev level (j : Index θ) := Order.succ j.toOrd.val
abbrev label (j : Index θ) (p : Cond _ U) := (p.plan.data (level j)).block
abbrev raw (j : Index θ) (p : Cond _ U) := unpack (label j p)
abbrev bitName (k : Index τ × ℕ) := pull (z.project j).map ((z.book j).book k.1 k.2)

theorem vote (p : Cond _ U) (k : Index τ × ℕ) (d : Bool) :
    M.table.vote M.base (level j) (fun q : Cond _ (z.earlier j) => q.plan)
      (z.book j) p.plan k d ↔ (decided (bitName z j k) d).atCond p := by
  let b := (z.project j).map.proj p
  let f := fun q : Cond _ (z.earlier j) => q.plan
  have eq : M.table.vote M.base (level j) f (z.book j) p.plan k d ↔
      M.table.vote M.base (level j) f (z.book j) b.plan k d :=
    ⟨M.table.vote_down M.base _ f _ ((M.base.through M.record _ _ _).mp ((z.project j).down p)),
     M.table.vote_down M.base _ f _ ((M.base.through M.record _ _ _).mp ((z.project j).up p))⟩
  rw [eq,M.table.vote_plan M.base M.record]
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
  have a : (M.record (level j)).accepts (label j p) p.plan := by
    rcases h with (e|e)|⟨q,⟨r,hr,l⟩,t⟩
    · rw [show label j p = none from e]
      exact (M.record _).nil _
    · exact (singleton_ne_empty _ e).elim
    obtain rfl := mem_singleton_iff.mp hr
    unfold level at t ⊢
    rw [z.eq j] at t ⊢
    exact M.table.accepts_down H _ f _ l t
  unfold level at a
  rw [z.eq j] at a
  have c : Check (M.table.paths (M.table.stage (level j)))
      (M.table.vote H (level j) f (z.book j) p.plan) (raw j p) := a.2
  exact ⟨fun x hx => ⟨(c.branch _ hx).1,(vote z j p _ _).mp (c.branch _ hx).2⟩,
    c.unique,fun x hx => ⟨(c.color _ hx).1,(vote z j p _ _).mp (c.color _ hx).2⟩,c.safe⟩

theorem mono {p q : Cond _ U} (h : p ≤ q) :
    value (M.table.paths (M.table.stage (level j))) (raw j p) ≤
    value (M.table.paths (M.table.stage (level j))) (raw j q) :=
  ((M.base.step M.record _ _ _).mp (h _ (Order.succ_le_of_lt j.toOrd.property))).2.2

theorem extend (p : Cond _ U) (r : Raw (Index τ) (Coding.Bits τ))
    (c : Check (M.table.paths (M.table.stage (level j)))
      (fun k d => (decided (bitName z j k) d).atCond p) r)
    (le : value (M.table.paths (M.table.stage (level j))) r ≤
      value (M.table.paths (M.table.stage (level j))) (raw j p)) :
    ∃ q ≤ p, raw j q = r := by
  let d := pack (J := Index τ) r
  let e := FirstCohen.replace (p.plan.data (level j)) d
  have a : (M.record (level j)).accepts d p.plan := by
    unfold level
    rw [z.eq j]
    change M.table.accepts M.base (level j) (fun q : Cond _ (z.earlier j) => q.plan)
      (z.book j) d p.plan
    rw [Mixed.Block.Table.accepts,show unpack d = r from unpack_pack _]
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

/-- After the path construction the only remaining input to BookGraphs
is the filtration law on live ladder labels. -/
def LadderGraphs (z : PlanData M U) : Prop :=
  ∀ α < θ.ord, ∃ j : Index θ, α ≤ j.toOrd.val ∧
    ∀ l, Iteration.Ladder ((z.book j).catalog l) →
      Reads θ (groundKey (Cond _ U) T)
        (fun a => pull (z.project j).map ((z.book j).catalog l a))

theorem book_graphs (h : M.table.Assignments (fun i => i.toOrd.val) θ.ord)
    (g : LadderGraphs z) : BookGraphs z := by
  intro α lt
  obtain ⟨j,k,a⟩ := g α lt
  exact ⟨j,k,groundKey _ T,a,writes z j h⟩

end Delivery

end
end Moore.PsiBool
