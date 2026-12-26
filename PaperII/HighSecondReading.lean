import PaperII.HighSecondLayout

/-! # Simultaneously reading a ladder and the moving target word

After deciding a target, restrict the interpretations of the ladder to
actual stronger members of the given directed family. This gives the
reverse implication with one witness for both conjuncts.
-/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

namespace Program
variable {P : Program θ κ Y}

namespace Page
open Layout Moore.Game.Forced
variable (A : P.Page i)

theorem heard (d : Finset O) (q : Cond _ A.R) :
    ∃ r ≤ q, ∀ δ ∈ d, ∃ u, P.reader.word (start r.plan).aux δ u := by
  induction d using Finset.induction_on with
  | empty => exact ⟨q,le_rfl,by simp⟩
  | @insert δ d _ ih =>
    obtain ⟨r,l,f⟩ := ih
    obtain ⟨y,h,u,w⟩ := P.reader.dense (start r.plan).aux δ
    let z := {start r.plan with aux := y}
    have zy : z ≤ P.beginStep.atOne r.plan := ⟨h,fun _ => Twig.Near.refl _⟩
    obtain ⟨ok,le⟩ := P.beginStep.install A.pos r.good zy
    obtain ⟨s,eq⟩ := A.R.cover ok
    have sr : s ≤ r := by
      change Through P.F _ s.plan _
      rw [eq]
      exact le
    refine ⟨s,sr.trans l,?_⟩
    intro k mk
    change ∃ v, P.reader.word (P.beginStep.atOne s.plan).aux k v
    rw [eq,P.beginStep.at_put]
    rcases Finset.mem_insert.mp mk with rfl|m
    · exact ⟨u,w⟩
    obtain ⟨v,n⟩ := f _ m
    exact ⟨v,P.reader.lower h n⟩

theorem along_words (p : Cond _ A.R) (d : Finset O) :
    Along p fun G => ∃ K t, Coding.Targets K t ∧
      ∀ δ ∈ d, ∃ q ∈ G, P.reader.word (start q.plan).aux δ (t δ) := by
  let D := {q : Cond _ A.R | ∀ δ ∈ d, ∃ u, P.reader.word (start q.plan).aux δ u}
  apply (Along.one D (fun q _ => A.heard d q)).mono
  rintro G _ ⟨q,m,f⟩
  obtain ⟨K,t,ok,e⟩ := P.reader.sound (start q.plan).aux
  refine ⟨K,t,ok,?_⟩
  intro δ l
  obtain ⟨u,h⟩ := f δ l
  exact ⟨q,m,(e δ u h) ▸ h⟩

variable {G : Set (Cond _ A.R)} {q : Cond _ A.R}

theorem yes_after (dir : DirectedOn (· ≥ ·) G) (mq : q ∈ G)
    {t : Table (Cond _ A.R)} {C : LadderTable}
    (ev : Log.TableMatches G C (decisions t))
    {x y : Set (cuts i).c.ToType}
    (cnt : y.Countable) (pair : PairOK C (cuts i).a (cuts i).b x y)
    {u : Word} (test : Pass C (cuts i).a (cuts i).b (cuts i).hc x y u) :
    ∃ r ∈ G, r ≤ q ∧ (marks (basis θ κ Y) A.R t r.plan).Yes
      (cuts i).a (cuts i).b (cuts i).hc x y u := by
  let S := basis θ κ Y
  let H := {r : Cond _ A.R | r ∈ G ∧ r ≤ q}
  let d := fun r : Cond _ A.R => marks S A.R t r.plan
  have all := marks_read S A.R dir ev
  have up (r : Cond _ A.R) (m : r ∈ H) : r.plan ∈ upwards S A.R G :=
    ⟨_,mem_image_of_mem _ m.1,S.refl _ _⟩
  have dn {r s : Cond _ A.R} (h : s ≤ r) : d r ≤ d s :=
    marks_down S A.R t ((S.through _ _ _ _).mp h)
  have read : Reading.Mark.Reads H d C := by
    constructor
    · intro a ma b mb
      obtain ⟨r,mr,ra,rb⟩ := dir _ ma.1 _ mb.1
      exact ⟨r,⟨mr,le_trans ra ma.2⟩,dn ra,dn rb⟩
    · exact fun r m => all.agree _ (up r m)
    intro δ l ok n
    obtain ⟨p,⟨_,⟨s,ms,rfl⟩,u⟩,a⟩ := all.decide δ l ok n
    obtain ⟨r,mr,rs,rq⟩ := dir _ ms _ mq
    exact ⟨r,⟨mr,rq⟩,dn rs _ _ _ (marks_down _ _ _ u _ _ _ a)⟩
  obtain ⟨r,⟨m,l⟩,h⟩ := (read.pass_iff cnt (cuts i).hc pair u).mp test
  exact ⟨r,m,l,h⟩

theorem read_word (dir : DirectedOn (· ≥ ·) G) (mq : q ∈ G)
    {x y : Set Object} {u : Word} (word : P.reader.word (start q.plan).aux (frame.height y) u)
    (j : A.J) {E C : LadderTable} {s : Set O}
    (ev : Log.TableMatches G E (decisions (Iteration.Label.trimmed s C (A.b.catalog j))))
    (sub : Iteration.Label.rows (cuts i).a (cuts i).b (point i y) ⊆ s)
    (cnt : (point i y).Countable)
    (pair : PairOK E (cuts i).a (cuts i).b (point i x) (point i y)) :
    P.F.read (Order.succ i) (Cond.plan '' G) (.inl j.val) y x ↔
      Pass E (cuts i).a (cuts i).b (cuts i).hc (point i x) (point i y) u := by
  let S := basis θ κ Y
  change S.Positive _ _ ((P.M (Order.succ i)).test (.inl j.val) y x) ↔ _
  rw [A.eq]
  constructor
  · rintro ⟨p,⟨_,⟨r,mr,rfl⟩,rp⟩,v,w,yes⟩
    obtain ⟨z,mz,zr,zq⟩ := dir _ mr _ mq
    have k := start_mono A.pos (S.trans ((S.through _ _ _ _).mp zr) rp)
    have n := start_mono A.pos ((S.through _ _ _ _).mp zq)
    obtain ⟨_,_,_,e⟩ := P.reader.sound (start z.plan).aux
    have eq := (e _ _ (P.reader.lower k.1 w)).trans (e _ _ (P.reader.lower n.1 word)).symm
    subst v
    exact (Iteration.Label.read_rows S A.R dir ev sub _ cnt pair u).mp
      ⟨p,⟨_,mem_image_of_mem _ mr,rp⟩,yes⟩
  intro test
  obtain ⟨r,mr,l,yes⟩ := A.yes_after dir mq ev cnt pair test
  have n := start_mono A.pos ((S.through _ _ _ _).mp l)
  refine ⟨r.plan,⟨_,mem_image_of_mem _ mr,S.refl _ _⟩,u,P.reader.lower n.1 word,?_⟩
  exact (Iteration.Label.yes_congr
    (fun _ m => Iteration.Label.marks_row S A.R (sub m) r.plan) _ u).mp yes

end Page
end Program
end
end PaperII.HighSecond
