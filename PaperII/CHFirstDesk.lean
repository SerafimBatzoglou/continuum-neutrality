import PaperII.CHFirstJobs

/-! # The closure requirements for mutable initial segments -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e}
open HighPath.Tag
open Neutral.ListStep

namespace Frame
variable (R : Frame e) {M N : Set (World e)} {A : Set c.ToType} {J : Set (Set (World e))}
    {u v : Fiber e} {r : P}

def Grow (R : Frame e) (M : Set (World e)) :=
  ∀ x, Known M x → ∀ t : Finset c.ToType, ↑t ⊆ R.m.points M →
    ∃ y, Known M y ∧ y.base = x.base ∧ y.stem ≤ x.stem ∧ Step.New x.stem y.stem ↑t

theorem grow_often : Often R.Grow := by
  apply visit_step
  intro x
  apply visit_finite
  intro t
  obtain ⟨y,b,l,n⟩ := x.grow t.countable_toSet
  exact (Often.include_one (HighPath.Tag.next (y.pack e))).mono
    fun _ a => ⟨y,a,b,l,n⟩

end Frame

variable {D : Input P} {K : Cuts a b c}
  {e' : Mix.Coding (D.task K).system E}

structure Desk (R : Frame e') (M : Set (World e')) : Prop where
  count : M.Countable
  good : R.Good M
  mu : R.m R.muPoint ∈ M
  rich : ∀ A, A.Countable → Plain R.m (R.hull M A) ∧ R.Grow (R.hull M A) ∧
    R.Labels (R.hull M A)

namespace Desk
variable {R : Frame e'} {M : Set (World e')} {A : Set c.ToType} {r : P}

theorem often [Nonempty P] (R : Frame e') (t : Total P) (sm : #P < Order.cof a.ToType) :
    Often (Desk R) := by
  let _ : Nonempty (World e') := ⟨HighPath.Tag.past (Classical.arbitrary P)⟩
  have k := R.C.inherits ((plain_often R.m t sm).and (R.grow_often.and R.labels_often))
  have c := Often.all (P := fun M : Set (World e') => M.Countable) fun _ h => h
  exact (c.and (R.good_often.and ((Often.include_one (R.m R.muPoint)).and k))).mono
    fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem countPts (m : Desk R M) (v : A.Countable) : (R.pts M A).Countable :=
  Eval.small (R.terms_small m.count) v _

theorem init (m : Desk R M) (v : A.Countable) : InitialMu (R.pts M A) :=
  (m.good.pts A).symm ▸ (m.rich A v).1.1.ini

theorem well (m : Desk R M) (v : A.Countable) : Well a b (R.pts M A) :=
  (m.good.pts A).symm ▸ (m.rich A v).1.2.2.2.2.1

theorem singleton (m : Desk R M) (t : Total P) (v : A.Countable) (s : R.Same M A)
    (k : Met M r) {u : Fiber e'} (a : HighPath.Tag.next u ∈ R.hull M A) (b : r ≤ u.base) :
    R.Possible {M} r u := by
  obtain ⟨P,_,H⟩ := m.rich A v
  obtain ⟨q,l,y,d,e,u⟩ := P.one t (m.good.met s k) a b
  exact ⟨q,l,y,d,e,Frame.one_hits m.good s H u⟩

theorem start (m : Desk R M) (v : A.Countable) (s : R.Same M A)
    (k : Met M r) {u : Fiber e'} (a : HighPath.Tag.next u ∈ R.hull M A) (b : r ≤ u.base) :
    ∃ x, Known (R.hull M A) x ∧ r ≤ x.base ∧ x.pack e' ≤ u := by
  have h := (m.rich A v).1
  obtain ⟨x,c,w,t⟩ := h.1.start _ a _ ((m.good.met s k).generic h.2.2.1)
    ⟨h.2.2.2.2.2 _ a,b⟩
  exact ⟨x,c,w.2,t⟩

end Desk

end
end PaperII.CHFirst
