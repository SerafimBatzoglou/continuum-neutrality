import Neutral.Dense
/-! Meeting dense sets with a sparse prescription. The typed fragment
of the elementary-model assumptions is recorded in Inner and Model.
It contains no generic filter or pre-existing fusion conclusion. -/
namespace Neutral.ListStep
open Moore Moore.Reading Set
open scoped Classical
noncomputable section
variable {C : LadderTable} {g : GoodLadder C} {X : Stream} {δ : I}

def Respects (D : Set I) (w : Writer) (p : Condition g X) :=
  ∀ i ∈ D, i < p.top → p.words i = w i

def Below (q : Condition g X) (f : Writer) :=
  ∀ i < q.top, f i = q.words i

/-- Closure facts about the auxiliary model L chosen inside M.
Only images of finite maps, and witnesses for length and density, are used. -/
structure Inner (M : Set (Condition g X)) (δ : I) (E : Set (Condition g X))
    (p : Condition g X) (α : I) where
  ν : I
  lim : AtLimit ν
  low : ν < δ
  above : α < ν
  L : Set (Condition g X)
  sub : L ⊆ M
  start : p ∈ L
  small : ∀ q ∈ L, q.top < ν
  length : ∀ q ∈ L, ∀ β < ν, ∃ s ∈ L, s ≤ q ∧ β < s.top
  finite : ∀ q ∈ L, ∀ t : Condition g X, t.top = q.top →
    {i | i < q.top ∧ t.words i ≠ q.words i}.Finite →
    ∃ r ∈ L, r.top = t.top ∧ Below t r.words
  dense : ∀ q ∈ L, ∃ r ∈ L, r ≤ q ∧ r ∈ E

structure Model (g : GoodLadder C) (X : Stream) (δ : I) where
  mem : Set (Condition g X)
  dense : ℕ → Set (Condition g X)
  inner : ∀ p ∈ mem, ∀ n : ℕ, ∀ α < δ, Nonempty (Inner mem δ (dense n) p α)

variable {M : Model g X δ} {D : Set I} {w : Writer} {p : Condition g X}

theorem meet_one (sp : Sparse δ D) (hp : p ∈ M.mem) (a : Respects D w p)
    (n : ℕ) {α : I} (hα : α < δ) :
    ∃ q ∈ M.mem, q ≤ p ∧ α < q.top ∧ q ∈ M.dense n ∧ Respects D w q := by
  obtain ⟨L⟩ := M.inner p hp n α hα
  let F := D ∩ Iio L.ν
  have fin : F.Finite := (sp.2 _ L.low).subset (fun _ h => ⟨h.1,(mem_Iio.mp h.2).le⟩)
  have cut : ∃ β < L.ν, ∀ i ∈ F, i ≤ β := by
    by_cases h : F.Nonempty
    · obtain ⟨β,m,b⟩ := fin.exists_maximal h
      exact ⟨β,m.2,fun i hi => le_of_not_gt fun l => l.not_ge (b hi l.le)⟩
    exact ⟨α,L.above,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨β,hβ,m⟩ := cut
  obtain ⟨s,ms,le,ht⟩ := L.length p L.start _ (max_lt L.above hβ)
  let words : Writer := fun i => if i ∈ F then w i else s.words i
  let t : Condition g X := ⟨s.top,words,finite_changes s fin (fun i hi => by simp [words,hi])⟩
  have c : {i | i < s.top ∧ t.words i ≠ s.words i}.Finite :=
    fin.subset fun i hi => by
      by_contra z
      exact hi.2 (show words i = s.words i by simp [words,z])
  obtain ⟨r,mr,tr,br⟩ := L.finite s ms t rfl c
  obtain ⟨q,mq,lq,eq⟩ := L.dense r mr
  have htq : s.top ≤ q.top := (show s.top = r.top from tr.symm).le.trans lq.1
  have same (i) (l : i < s.top) : q.words i = words i :=
    (lq.2 i (l.trans_eq tr.symm)).trans (br i l)
  refine ⟨q,L.sub mq,⟨le.1.trans htq,?_⟩,((le_max_left _ _).trans_lt ht).trans_le htq,eq,?_⟩
  · intro i hi
    rw [same i (hi.trans_le le.1)]
    by_cases h : i ∈ F
    · exact (ite_eq_left h).trans (a i h.1 hi).symm
    exact (ite_eq_right h).trans (le.2 i hi)
  intro i hi l
  have f : i ∈ F := ⟨hi,l.trans (L.small q mq)⟩
  exact (same _ ((m i f).trans_lt ((le_max_right _ _).trans_lt ht))).trans (ite_eq_left f)

def Meets (M : Model g X δ) (f : Writer) : Prop :=
  ∀ n, ∃ q ∈ M.mem, q ∈ M.dense n ∧ q.top < δ ∧ Below q f

theorem limit_writer (Q : ℕ → Condition g X) (down : ∀ n, Q (n+1) ≤ Q n) :
    ∃ f, ∀ n, Below (Q n) f := by
  have anti : Antitone Q := antitone_nat_of_succ_le down
  let f : Writer := fun i => if h : ∃ n, i < (Q n).top then (Q h.choose).words i else (Q 0).words i
  refine ⟨f,?_⟩
  intro n i l
  have h : ∃ k, i < (Q k).top := ⟨n,l⟩
  simp only [f,dite_eq_left h]
  rcases le_total h.choose n with b|b
  · exact ((anti b).2 _ h.choose_spec).symm
  · exact (anti b).2 _ l

theorem fusion (base : Ladder δ) (sp : Sparse δ D) (hp : p ∈ M.mem) (a : Respects D w p) :
    ∃ f : Writer, Below p f ∧ Meets M f ∧ (∀ i ∈ D, f i = w i) ∧
      ∀ γ < δ, ∀ l : AtLimit γ, Success (points C g l) f (X γ) := by
  let A := {q : Condition g X // q ∈ M.mem ∧ Respects D w q}
  have step (n : ℕ) (q : A) : ∃ r : A, r.val ≤ q.val ∧
      base.seq n < r.val.top ∧ r.val ∈ M.dense n ∧ r.val.top < δ := by
    obtain ⟨r,mr,l,t,e,b⟩ := meet_one sp q.property.1 q.property.2 n (base.low n)
    obtain ⟨L⟩ := M.inner r mr n _ (base.low n)
    exact ⟨⟨r,mr,b⟩,l,t,e,(L.small r L.start).trans L.low⟩
  choose next spec using step
  let seq : ℕ → A := Nat.rec (motive := fun _ => A) ⟨p,hp,a⟩ next
  let Q := fun i => (seq i).val
  have ok (n) : Q (n+1) ≤ Q n ∧ base.seq n < (Q (n+1)).top ∧
      Q (n+1) ∈ M.dense n ∧ (Q (n+1)).top < δ := spec n (seq n)
  obtain ⟨f,hf⟩ := limit_writer Q (fun n => (ok n).1)
  refine ⟨f,hf 0,fun n => ⟨_,(seq (n+1)).property.1,(ok n).2.2.1,(ok n).2.2.2,hf (n+1)⟩,?_,?_⟩
  · intro i hi
    obtain ⟨n,hn⟩ := base.high i (sp.1 hi)
    have hi' := hn.trans (ok n).2.1
    exact (hf (n+1) i hi').trans ((seq (n+1)).property.2 i hi hi')
  intro γ l h
  obtain ⟨n,hn⟩ := base.high γ l
  have b := hn.trans (ok n).2.1
  exact same_tail _ ((Q (n+1)).valid γ b.le h)
    ⟨0,fun k _ => hf (n+1) _ (((points C g h).low k).trans b)⟩

theorem Model.small (M : Model g X δ) (h : AtLimit δ) {p} (hp : p ∈ M.mem) :
    p.top < δ := by
  obtain ⟨i,hi⟩ := (Check.limit_iff.mpr h).1
  obtain ⟨L⟩ := M.inner p hp 0 i hi
  exact (L.small p L.start).trans L.low

/-- A single lift works for every possible pair of last values. The last
test need not be the test of the internal generic system. -/
theorem common_lift (M : Model g X δ) (hp : p ∈ M.mem) (h : AtLimit δ)
    (A : Set (Ladder δ)) (ha : A.Countable) (S : Set Word) (hs : S.Countable) :
    ∃ f : Writer, Below p f ∧ Meets M f ∧
      (∀ γ < δ, ∀ l : AtLimit γ, Success (points C g l) f (X γ)) ∧
      ∀ L ∈ A, ∀ x ∈ S, Success L f x := by
  let base := points C g h
  obtain ⟨D,w,z,sp,b,hz,k⟩ := simultaneous base (M.small h hp) A ha S hs
  have r : Respects D w p := fun i a l => (l.not_ge (b i a)).elim
  obtain ⟨f,fp,m,a,t⟩ := fusion base sp hp r
  exact ⟨f,fp,m,t,fun L l x hx => ⟨z,k f a L l,hz x hx⟩⟩

theorem generic_union (G : Set (Condition g X))
    (d : DirectedOn (· ≥ ·) G) (high : ∀ i, ∃ p ∈ G, i < p.top) :
    ∃ f z, Prediction C X f z ∧ ∀ p ∈ G, Below p f := by
  choose p inG gt using high
  let f : Writer := fun i => (p i).words i
  have hit (q) (m : q ∈ G) : Below q f := by
    intro i l
    obtain ⟨r,_,a,b⟩ := d _ (inG i) q m
    exact (a.2 i (gt i)).symm.trans (b.2 i l)
  have atδ (i : I) : ∃ z, ∀ l : AtLimit i, Writes (f ∘ (points C g l).seq) z ∧
      ∃ j, X i = column z j := by
    by_cases l : AtLimit i
    · have e : (f ∘ (points C g l).seq) = ((p i).words ∘ (points C g l).seq) :=
        funext fun k => hit _ (inG i) _ (((points C g l).low k).trans (gt i))
      obtain ⟨z,w,t⟩ := (p i).valid i (gt i).le l
      exact ⟨z,fun _ => ⟨e.symm ▸ w,t⟩⟩
    exact ⟨fun _ => false,fun a => (l a).elim⟩
  choose z hz using atδ
  exact ⟨f,z,fun i l => ⟨⟨(points C g l).seq,Pred.ladderSeq_ok g l,(hz i l).1⟩,
    (hz i l).2⟩,hit⟩

end
end Neutral.ListStep
