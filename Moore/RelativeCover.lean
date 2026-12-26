import Moore.RelativeBase

namespace Moore.Relative
open Set Cardinal Iteration Traces
noncomputable section
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {α : O}

/-- Prefix properness in the ground hull formulation gives simultaneous
countable reductions of countable families of dense sets. -/
theorem cover (R : Presentation F α) (models : Rich F α) : Cover (Cond F R) := by
  intro J inst D p total
  let Q := Cond F R
  obtain ⟨e⟩ : Nonempty (Q ↪ (#Q).ord.ToType) :=
    (Cardinal.le_def _ _).mp (mk_ord_toType _).ge
  let f := fun q => (e q).toOrd.val
  have inj : Function.Injective f :=
    Subtype.val_injective.comp (Ordinal.ToType.mk.symm.injective.comp e.injective)
  let φ (j : J) (r : Plan A L) (a : O) :=
    (a = 0 ∧ ¬ Compatible F α r p.plan) ∨
    ∃ q : Q, q.plan = r ∧ q ≤ p ∧ f q = a ∧ q ∈ D j
  obtain ⟨M,N,m,np,_,known,witness⟩ := models p.plan p.good ∅ countable_empty _ inst φ
  have dense (j : J) : Dense F α (fun r (_ : Unit) => ∃ a, φ j r a) := by
    intro r hr t
    by_cases h : Compatible F α r p.plan
    · obtain ⟨v,hv,hvr,hvp⟩ := h
      obtain ⟨s,rfl⟩ := R.cover hv
      obtain ⟨q,hq,y⟩ := total j s hvp
      exact ⟨q.plan,t,q.good,through_trans F R.persistent hq hvr,le_rfl,
        f q,Or.inr ⟨q,rfl,hq.trans hvp,rfl,y⟩⟩
    exact ⟨r,t,hr,through_self F _ _,le_rfl,0,Or.inl ⟨rfl,h⟩⟩
  obtain ⟨v,hv,hvp,mv,_⟩ :=
    add_master F R.persistent N.model m.count m.shape p.good (N.unpack _ _ p.good np)
  obtain ⟨s,rfl⟩ := R.cover hv
  refine ⟨s,hvp,?_⟩
  intro j
  refine ⟨{t ∈ D j | F.obj (f t) ∈ M},
    (m.count.preimage (F.ord_inj.comp inj)).mono (fun _ h => h.2),
    fun _ h => h.1,?_⟩
  intro q qs
  obtain ⟨t,_,nt,_,_,dt,⟨x,hx,xq,xt⟩,_⟩ :=
    m.master R.persistent _ q.good (contains_mono F qs mv) _ (known j) (dense j) ()
  obtain ⟨w,rfl⟩ := R.cover hx
  obtain ⟨a,ma,(⟨_,no⟩|⟨u,rfl,_,rfl,hu⟩)⟩ := witness j t nt dt
  · exact (no ⟨w.plan,w.good,xt,through_trans F R.persistent xq
      (through_trans F R.persistent qs hvp)⟩).elim
  exact ⟨u,⟨hu,ma⟩,w,xq,xt⟩

end
end Moore.Relative
