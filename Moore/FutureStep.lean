import Moore.FutureName

/-!
Simultaneous induction on the cut. The input for a local master step
may use the ccc of one actual mixed block times its fixed later product.
The induction derives that ccc from the earlier antichain bounds and
the positive names for antichains in the chosen prefix world.
-/
namespace Moore.Iteration.Future
open Traces Set Skolem
open Mixed.Block (Bundle Small)
open Continuum (CCC)
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {i α length : O} {U : Type} [Preorder U]
  {T : Template} {S Idx : Type} {C : Mixed.Block.Table T Idx S}
  {time : S → O} {G : Geometry F}

/-- The only chain condition a local transfer needs. The hypotheses
on antichain names pertain just to this prefix interpretation. -/
def Test (C : Mixed.Block.Table T Idx S) (time : S → O)
    (F : Language A L W B) (i : O) (U : Type) [Preorder U] :=
  ∀ w ground old, PrefixFilter F i w → Meets F i w ground →
    Named C time F i w ground old →
    ∀ (words : Idx → Word) (V : Type), CCC (Small (C.row (Order.succ i) words) V × U)

theorem Keeps.test (keep : Keeps C time F i) (static : C.Assignments time length)
    (hi : i < length) (u : Bundle S Idx) (late : u.Unused time (Order.succ i)) :
    Test C time F i (C.product u) := by
  intro _ _ old filter gen names words _
  exact (independent filter gen names (keep.store old)).mixed_ccc static hi u late words

theorem Keeps.test_unit (keep : Keeps C time F i) (static : C.Assignments time length)
    (hi : i < length) : Test C time F i Unit := by
  intro _ _ old filter gen names words _
  exact (independent filter gen names (keep.store old)).unit_ccc static hi words

/-- A local transfer rule. The extra closure operations can depend on
the final cut and the fixed product. They are uniform in the hull. -/
def Transfer (C : Mixed.Block.Table T Idx S) (time : S → O)
    (G : Geometry F) (α : O) (U : Type) [Preorder U] : Prop :=
  ∃ (d : AntichainChoice U) (extra : Rule (Tag A L U)),
    ∀ s, ∀ h : Standard G d s, Closed extra s → F.obj α ∈ objects s →
      ∀ i < α, F.obj i ∈ objects s → Master F h.elementary i →
        Test C time F i U → Master F h.elementary (Order.succ i)

theorem Transfer.successors (h : Transfer C time G α U)
    (test : ∀ i < α, Test C time F i U) :
    ∃ (d : AntichainChoice U) (extra : Rule (Tag A L U)), Successors G d extra α := by
  obtain ⟨d,extra,step⟩ := h
  exact ⟨d,extra,fun s hs cl top i hi m ih => step s hs cl top i hi m ih (test i hi)⟩

/-- A transfer stated for larger ambient models also works. -/
theorem transfer_of_ambient {E : Type*} (d : AntichainChoice U)
    (g : Rule E) (code : Tag A L U ↪ E)
    (step : ∀ M, M.Countable → Closed g M →
      ∀ h : Standard G d (code ⁻¹' M), F.obj α ∈ objects (code ⁻¹' M) →
      ∀ i < α, F.obj i ∈ objects (code ⁻¹' M) → Master F h.elementary i →
        Test C time F i U → Master F h.elementary (Order.succ i)) :
    Transfer C time G α U := by
  refine ⟨d,induced g code,?_⟩
  intro s hs cl
  obtain ⟨M,cnt,closed,rfl⟩ := ambient g code hs.count cl
  exact step M cnt closed hs

theorem Transfer.bounded (h : Transfer C time G α U) (hF : Persistent F)
    (cc : CCC U) (test : ∀ i < α, Test C time F i U) : Bounded F α U := by
  obtain ⟨d,extra,steps⟩ := h.successors test
  intro R ok p hp
  obtain ⟨M,sub,max⟩ := extend ok
  obtain ⟨q,hq,qp,small⟩ := antichain_bound hF cc steps (asName hF max) hp
  refine ⟨q,hq,qp,small.mono ?_⟩
  rintro x ⟨a,m,r,hr,rq,ra⟩
  exact ⟨r,hr,rq,a,sub m,ra⟩

/-- The hypotheses for nontrivial auxiliary products. -/
def Transfers (C : Mixed.Block.Table T Idx S) (time : S → O)
    (G : Geometry F) (length : O) :=
  ∀ α ≤ length, ∀ u : Bundle S Idx, u.Unused time α →
    Transfer C time G α (C.product u)

/-- At α, use the fixed ground ccc for the product itself. At every
earlier cut i use only the already proved name bounds for cut i.
This also handles limit cuts. -/
theorem simultaneous (hF : Persistent F) (scheduled : C.Scheduled time length)
    (transfer : Transfers C time G length) :
    ∀ α ≤ length, Keeps C time F α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα u hu
    have cc := scheduled.initial u (u.earlier hu zero_le)
    refine (transfer α hα u hu).bounded hF cc ?_
    intro i hi
    have low := hi.trans_le hα
    exact (ih i hi low.le).test scheduled.toAssignments low u
      (u.earlier hu (Order.succ_le_of_lt hi))

theorem rich (hF : Persistent F) (scheduled : C.Scheduled time length)
    (transfer : Transfers C time G length) (unit : Transfer C time G length Unit) :
    Rich F length := by
  have earlier := simultaneous hF scheduled transfer
  obtain ⟨d,g,steps⟩ := unit.successors
    (fun i hi => (earlier i hi.le).test_unit scheduled.toAssignments hi)
  exact Skolem.rich steps

end
end Moore.Iteration.Future
