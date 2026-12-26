import Neutral.TowerBase
namespace Neutral.ListStep.Tower
open Moore Moore.Reading Set Ordinal
open scoped Classical
noncomputable section

variable {C : LadderTable} {g : GoodLadder C} {X : Stream} {α : I}
variable (T : Tower g X α)

def next (i : I) := Check.index (Order.succ i.toOrd.val)

theorem next_spec {i j : I} : next i ≤ j ↔ i < j := by
  have a := (Cardinal.isSuccLimit_omega 1).succ_lt i.toOrd.property
  rw [← ToType.mk.symm.le_iff_le,← ToType.mk.symm.lt_iff_lt]
  change (next i).toOrd.val ≤ j.toOrd.val ↔ i.toOrd.val < j.toOrd.val
  rw [next,Check.index_val a,Order.succ_le_iff]

theorem next_high (i : I) : i < next i := next_spec.mp le_rfl

/-- Continuity of model membership and dense parameters at a limit. -/
def Continuous : Prop :=
  ∀ j ≤ α, Limit j → ∀ i < j, ∀ n,
    ∃ k, i ≤ k ∧ k < j ∧ (T.atLevel k).mem ⊆ (T.atLevel j).mem ∧
      ∃ m, (T.atLevel k).dense m ⊆ (T.atLevel j).dense n

theorem limit_case (cont : T.Continuous) (ref : T.Reflects) {j : I} (b : j ≤ α) (l : Limit j)
    (sol : ∀ m < j, T.Solves m) : T.Solves j := by
  intro i ij p mp F fin w ok
  rcases ij.eq_or_lt with rfl|ij'
  · obtain ⟨q,hq,e,r,m⟩ := single _ (T.lim _ b) mp fin ok
    exact ⟨q,hq,e,r,fun _ u v => (le_antisymm u v) ▸ m⟩
  have hj := T.lim _ b
  have low := ((T.atLevel i).small (T.lim i (ij.trans b)) mp).trans_le (T.mono ij b)
  obtain ⟨D,v,sp,r,k⟩ := final_prescription hj low fin ok
  let L := points C g (Check.limit_iff.mp l)
  obtain ⟨n₀,h₀⟩ := L.high i ij'
  let endAt := fun n => L.seq (n₀+n)
  have end_inc : StrictMono endAt := fun _ _ a => L.inc (Nat.add_lt_add_left a _)
  have end_lt (n) : endAt n < j := L.low _
  have end_high (x) (h : x < j) : ∃ n, x < endAt n := by
    obtain ⟨n,hn⟩ := L.high x h
    exact ⟨n,hn.trans_le (L.inc.monotone (Nat.le_add_left ..))⟩
  let start : ℕ → I := fun n => Nat.casesOn n i (fun m => next (endAt m))
  have se (n : ℕ) : start n ≤ endAt n := by
    cases n with
    | zero => exact h₀.le
    | succ n => exact next_spec.mpr (end_inc (Nat.lt_succ_self n))
  have st (n) : start n ≤ α := ((se n).trans (end_lt n).le).trans b
  let A (n : ℕ) := {q : Condition g X // q ∈ (T.atLevel (start n)).mem ∧ Respects D v q}
  have step (n) (q : A n) : ∃ u : A (n+1), T.Segment (start n) (endAt n) q.val D v u.val := by
    have lt : T.ht (endAt n) < T.ht j := T.inc ((end_lt n).le.trans b) b (end_lt n)
    have finite : (D ∩ Iio (T.ht (endAt n))).Finite :=
      (sp.2 _ lt).subset (fun _ h => ⟨h.1,(mem_Iio.mp h.2).le⟩)
    obtain ⟨u,m,h⟩ := T.internal ref (sol _ (end_lt n)) (se n)
      (next_high (endAt n)) (st (n+1)) q.property.1 finite q.property.2
    exact ⟨⟨u,m,h.2.2.1⟩,h⟩
  choose f spec using step
  let seq : ∀ n, A n := Nat.rec (motive := A) ⟨p,mp,r⟩ f
  let Q (n : ℕ) := (seq n).val
  have a (n) : T.Segment (start n) (endAt n) (Q n) D v (Q (n+1)) := spec n (seq n)
  have hq (n) : (Q (n+1)).top = T.ht (endAt n) := (a n).2.1
  have cofinal (x : I) (hx : x < T.ht j) : ∃ n, x < (Q (n+1)).top := by
    obtain ⟨y,ly,hy⟩ := T.cont j b l _ hx
    obtain ⟨n,hn⟩ := end_high y ly
    exact ⟨n,(hy.trans_le (T.mono hn.le ((end_lt n).le.trans b))).trans_eq (hq n).symm⟩
  obtain ⟨u,hu⟩ := limit_writer Q (fun n => (a n).1)
  have pres (x) (hx : x ∈ D) : u x = v x := by
    obtain ⟨n,hn⟩ := cofinal x (sp.1 hx)
    exact (hu (n+1) x hn).trans ((a n).2.2.1 x hx hn)
  have valid : Valid g X (T.ht j) u := by
    intro γ lt lim
    rcases lt.eq_or_lt with e|lt
    · subst γ; exact (k u pres).2
    obtain ⟨n,hn⟩ := cofinal γ lt
    exact same_tail _ ((Q (n+1)).valid _ hn.le lim)
      ⟨0,fun t _ => hu (n+1) _ (((points C g lim).low t).trans hn)⟩
  refine ⟨⟨T.ht j,u,valid⟩,⟨low.le,hu 0⟩,rfl,(k u pres).1,?_⟩
  have early (m) (im : i ≤ m) (lt : m < j) : Meets (T.atLevel m) u := by
    obtain ⟨n,hn⟩ := end_high m lt
    have hit : ∃ n, m ≤ endAt n := ⟨n,hn.le⟩
    let t := Nat.find hit
    have upper : m ≤ endAt t := Nat.find_spec hit
    have lower : start t ≤ m := by
      have minimal (k) (lt : k < t) : ¬ m ≤ endAt k := Nat.find_min hit lt
      generalize t = s at minimal ⊢
      cases s with
      | zero => exact im
      | succ s => exact next_spec.mpr (lt_of_not_ge (minimal s (Nat.lt_succ_self _)))
    have h := (a t).2.2.2 _ lower upper
    exact h.extend ((T.mono upper ((end_lt _).le.trans b)).trans_eq (hq t).symm) (hu (t+1))
  intro m im mj
  rcases mj.eq_or_lt with e|lt
  · subst m
    intro n
    obtain ⟨b',il,lj,sub,s,ds⟩ := cont _ b l i ij' n
    obtain ⟨q,x,y,low',inc⟩ := early b' il lj s
    exact ⟨q,sub x,ds y,low'.trans_le (T.mono lj.le b),inc⟩
  exact early _ im lt

theorem solves (cont : T.Continuous) (ref : T.Reflects) (j : I) (b : j ≤ α) :
    T.Solves j := by
  induction j using WellFounded.induction (wellFounded_lt (α := I)) with
  | h j ih =>
    by_cases lim : Limit j
    · exact T.limit_case cont ref b lim (fun k l => ih k l (l.le.trans b))
    intro i ij p mp F fin w ok
    rcases ij.eq_or_lt with rfl|lt
    · obtain ⟨q,hq,e,r,m⟩ := single _ (T.lim _ b) mp fin ok
      exact ⟨q,hq,e,r,fun _ u v => (le_antisymm u v) ▸ m⟩
    have max : ∃ t < j, ∀ k < j, k ≤ t := by
      by_contra! z
      apply lim
      refine ⟨⟨i,lt⟩,fun k hk => ?_⟩
      obtain ⟨u,a,d⟩ := z k hk
      exact ⟨u,d,a⟩
    obtain ⟨t,l,h⟩ := max
    obtain ⟨q,m,u,top,ar,a⟩ := T.internal ref (ih t l (l.le.trans b))
      (h i lt) l b mp (fin.inter_of_left _) ok
    obtain ⟨r,qr,e,good,s⟩ := single _ (T.lim _ b) m fin ar
    refine ⟨r,qr.trans u,e,good,?_⟩
    intro k ik kj
    rcases kj.eq_or_lt with eq|kk
    · subst k; exact s
    exact (a k ik (h k kk)).extend
      ((T.mono (h k kk) (l.le.trans b)).trans_eq top.symm) qr.2

theorem tower_master (cont : T.Continuous) (ref : T.Reflects)
    {i : I} (l : i ≤ α) (p : Condition g X) (hp : p ∈ (T.atLevel i).mem) :
    ∃ q ≤ p, q.top = T.ht α ∧ ∀ j, i ≤ j → j ≤ α →
      ∀ n, ∃ r ∈ (T.atLevel j).mem, r ∈ (T.atLevel j).dense n ∧ q ≤ r := by
  obtain ⟨q,a,b,_,s⟩ := T.solves cont ref _ le_rfl i l p hp ∅ finite_empty p.words
    (fun _ h => h.elim)
  refine ⟨q,a,b,?_⟩
  intro j u v n
  obtain ⟨r,m,e,h,t⟩ := s j u v n
  exact ⟨r,m,e,⟨(h.le.trans (T.mono v le_rfl)).trans_eq b.symm,t⟩⟩

end
end Neutral.ListStep.Tower
