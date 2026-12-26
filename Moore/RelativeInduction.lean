import Moore.RelativeSignal
import Moore.Often

/-!
Simultaneous prefix induction using only ground successor rules and
the Boolean block lemma. At cut i the rule can invoke unit master steps
up to i and the sparse selector at the actual prefix presentation.
-/
namespace Moore.Relative
open Set Traces Iteration Iteration.Skolem
open Mixed.Block (Bundle)
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {i α length : O} {Idx S U : Type} [Preorder U]
  {T : Template} {C : Mixed.Block.Table T Idx S} {time : S → O}
  {G : Geometry F} {d : AntichainChoice U}

def Base (G : Geometry F) (i : O) : Prop :=
  ∃ d : AntichainChoice Unit, ∃ extra : Rule (Tag A L Unit), Successors G d extra i

theorem Base.rich (h : Base G i) : Rich F i := by
  obtain ⟨_,_,k⟩ := h
  exact Skolem.rich k

def Next (G : Geometry F) (d : AntichainChoice U) (i : O) :=
  Often fun s => ∀ h : Standard G d s, F.obj i ∈ objects s →
    Master F h.elementary i → Master F h.elementary (Order.succ i)

theorem steps (next : ∀ i < α, Next G d i) :
    ∃ extra, Successors G d extra α := by
  let E (s : Set (Tag A L U)) := {i | i < α ∧ F.obj i ∈ objects s}
  let P (i : O) (s : Set (Tag A L U)) :=
    i < α → ∀ h : Standard G d s, F.obj i ∈ objects s →
      Master F h.elementary i → Master F h.elementary (Order.succ i)
  have all (i : O) : Often (P i) := by
    by_cases h : i < α
    · exact (next i h).mono (fun _ m _ => m)
    exact Often.all (fun _ _ e => (h e).elim)
  obtain ⟨g,cl⟩ := Often.finite E (fun _ cnt =>
    ((objects_countable cnt).preimage F.ord_inj).mono (fun _ h => h.2))
    (fun _ i m => ⟨{Tag.raw (F.obj i)},singleton_subset_iff.mpr m.2,finite_singleton _,
      m.1,mem_singleton _⟩) all
  exact ⟨g,fun s h closed _ i hi m => cl s h.count closed i ⟨hi,m⟩ hi h m⟩

def Local (C : Mixed.Block.Table T Idx S) (G : Geometry F) {i : O}
    (R : Presentation F i) (U : Type) [Preorder U] :=
  Static (Cond F R) U (C.row (Order.succ i) (fun _ _ => false)) →
    ∀ d : AntichainChoice U, Next G d i

structure Rules (C : Mixed.Block.Table T Idx S) (time : S → O) (G : Geometry F)
    {i : O} (R : Presentation F i) : Prop where
  unit : Local C G R Unit
  products : ∀ u : Bundle S Idx, u.Unused time (Order.succ i) → Local C G R (C.product u)

theorem simultaneous (hF : Persistent F) (scheduled : C.Scheduled time length)
    (localStep : ∀ i < length, Base G i → ∃ R : Presentation F i, Rules C time G R) :
    ∀ α ≤ length, Base G α ∧ Future.Keeps C time F α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro ha
    have earlier (i) (hi : i < α) := ih i hi (hi.le.trans ha)
    have local' (i) (hi : i < α) := localStep i (hi.trans_le ha) (earlier i hi).1
    constructor
    · obtain ⟨d⟩ := choose_antichains Unit
      refine ⟨d,steps ?_⟩
      intro i hi
      obtain ⟨R,a⟩ := local' i hi
      exact a.unit (static_unit R (earlier i hi).2.force (earlier i hi).1.rich
        scheduled.toAssignments (hi.trans_le ha) _) d
    intro u late
    obtain ⟨d⟩ := choose_antichains (C.product u)
    have next (i : O) (hi : i < α) : Next G d i := by
      obtain ⟨R,a⟩ := local' i hi
      have live := u.earlier late (Order.succ_le_of_lt hi)
      exact a.products u live (static R (earlier i hi).2.force (earlier i hi).1.rich
        scheduled.toAssignments (hi.trans_le ha) u live _) d
    obtain ⟨extra,all⟩ := steps next
    intro M sound p hp
    obtain ⟨N,sub,max⟩ := Future.extend sound
    obtain ⟨q,hq,qp,small⟩ := antichain_bound hF
      (scheduled.initial u (u.earlier late zero_le)) all (Future.asName hF max) hp
    refine ⟨q,hq,qp,small.mono ?_⟩
    rintro x ⟨a,m,r,hr,rq,ra⟩
    exact ⟨r,hr,rq,a,sub m,ra⟩

end
end Moore.Relative
