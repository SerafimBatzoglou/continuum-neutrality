import PaperII.CHFirstFrameMarks

/-! # Reflecting success on a previous interval

A single query in the prefix asks whether the interval has a solution
under a prescribed upper condition. Total genericity for a later
model yields one solution from that model whenever a solution remains
possible below the given prefix.
-/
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

def Hits (J : Set (Set (World e))) (u : Fiber e) :=
  ∀ m ∈ J, Satisfies e.order R.j R.h m u

def Job (J : Set (Set (World e))) (u : Fiber e) (p : P) :=
  ∃ v ≤ u, v.base = p ∧ R.Hits J v

def Possible (J : Set (Set (World e))) (r : P) (u : Fiber e) :=
  ∃ p ≤ r, R.Job J u p

def probe (J : Set (Set (World e))) (u : Fiber e) :=
  {p | R.Job J u p ∨ ¬R.Possible J p u}

def Reflect (J : Set (Set (World e))) (N : Set (World e)) :=
  ∀ u, HighPath.Tag.next u ∈ N → before (R.probe J u) ∈ N ∧
    ∀ p, HighPath.Tag.past p ∈ N → R.Job J u p →
      ∃ v, HighPath.Tag.next v ∈ N ∧ v ≤ u ∧ v.base = p ∧ R.Hits J v

theorem probe_often (J : Set (Set (World e))) : Often (R.Reflect J) := by
  apply visit (fun _ _ k => HighPath.Tag.next.inj k)
  intro u
  apply (Often.include_one _).and
  apply visit (fun _ _ k => HighPath.Tag.past.inj k)
  intro p
  exact HighPath.select HighPath.Tag.next (fun v =>
    v ≤ u ∧ v.base = p ∧ R.Hits J v)

structure Knows (J : Set (Set (World e))) (N : Set (World e)) : Prop where
  heights : ∀ M ∈ J, R.C (R.higher M) ∈ N
  reflect : ∀ A : Set c.ToType, A.Countable → R.Reflect J (R.hull N A)

theorem suitable [Nonempty P] : Towers.Suitable R.Knows := by
  let _ : Nonempty (World e) := ⟨HighPath.Tag.past (Classical.arbitrary P)⟩
  intro u h
  exact ((Often.include_set (h.image (R.C ∘ R.higher))).and
    (R.C.inherits (R.probe_often u))).mono fun _ b =>
      ⟨fun M t => b.1 (mem_image_of_mem _ t),b.2⟩

variable {R}

theorem Hits.down (k : R.Hits J v) (l : u ≤ v) : R.Hits J u := by
  intro m a d b h
  obtain ⟨z,x,y,p,w⟩ := k m a d b h
  exact ⟨z,x,y,p,e.order.le_trans _ _ _ l w⟩

theorem Reflect.obtain (m : R.Reflect J N) (k : Met N r)
    (n : HighPath.Tag.next u ∈ N) (p : R.Possible J r u) :
    ∃ v ≤ u, HighPath.Tag.next v ∈ N ∧ r ≤ v.base ∧ R.Hits J v := by
  obtain ⟨a,b⟩ := m u n
  obtain ⟨q,x,y,l⟩ := k _ a (by
    intro p
    by_cases t : R.Possible J p u
    · obtain ⟨w,z,v⟩ := t
      exact ⟨w,z,Or.inl v⟩
    exact ⟨p,le_rfl,Or.inr t⟩)
  obtain ⟨w,g,z⟩ := p
  obtain ⟨v,t,h,e,d⟩ := b _ x (y.resolve_right (not_not.mpr ⟨w,g.trans l,z⟩))
  exact ⟨v,h,t,l.trans e.ge,d⟩

def Labels (R : Frame e) (M : Set (World e)) :=
  ∀ d, coded R.h d ∈ M → after (Prod.fst '' d) ∈ M ∧
    ∀ y, HighPath.Tag.next y ∈ M → y ∈ Prod.fst '' d →
      ∃ z, after (output R.j z) ∈ M ∧ (y,z) ∈ d

theorem labels_often (R : Frame e) : Often R.Labels := by
  apply visit (coded_inj _)
  intro d
  apply (Often.include_one _).and
  apply visit (fun _ _ k => HighPath.Tag.next.inj k)
  intro y
  refine (HighPath.select (fun z => after (output R.j z))
    (fun z => (y,z) ∈ d)).mono ?_
  rintro M f ⟨⟨x,z⟩,h,k⟩
  exact f ⟨z,by rw [←k]; exact h⟩

theorem one_hits (g : R.Good M) (s : R.Same M A) (k : R.Labels (R.hull M A))
    (r : Raised (R.hull M A) v) : R.Hits {M} v := by
  rintro _ a d b t
  cases mem_singleton_iff.mp a
  obtain ⟨m,y⟩ := k _ (g.sub A b)
  obtain ⟨u,z,h,t⟩ := r _ m (by
    intro x
    obtain ⟨u,z,l,b⟩ := t x
    exact ⟨u,l,(u,z),b,rfl⟩)
  obtain ⟨w,n,c⟩ := y _ z h
  exact ⟨u,w,c,g.stay s (.inr (.inr w)) n,t⟩

end Frame

end
end PaperII.CHFirst
