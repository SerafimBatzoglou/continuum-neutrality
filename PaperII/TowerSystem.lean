import PaperII.TowerProject

/-! # Common lifts with an arbitrary master predicate

A common filter needs extra model requirements only at its own
coordinate. The closure rules are activated exactly there. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

def ExtendAll (W : Run L) (D : Set (Stage θ)) (T : MasterTest L)
    (ok : Model L → Prop) (K : Knows (Cell L)) :=
  ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
    (M : J → Model L), Chain ok K M →
    ∀ A ∈ spans (M ⊥), ∀ B ∈ spans (M ⊥),
    Lower A → Lower B → A ⊆ B → B ⊆ D →
    ∀ p ∈ plans (M ⊥), ∃ q, ∀ r, (∀ j, T (M j) A r) → Le W A r p →
      (∀ j, T (M j) B (paste A r q)) ∧ Le W B (paste A r q) (paste A r p)

def Upgrade (W : Run L) (D : Set (Stage θ)) (T : MasterTest L) :=
  ∃ (ok : Model L → Prop) (K : Knows (Cell L)), Often ok ∧ Suitable K ∧ ExtendAll W D T ok K

structure Interface (W : Run L) (D : Set (Stage θ)) (T : MasterTest L)
    (ok : Model L → Prop) (K : Knows (Cell L)) : Prop where
  common : ∀ i ∈ D, ∀ M : ℕ → Model L, Chain ok K M → i ∈ times (M 0) → Projects W i T M
  high : ExtendAll W D T ok K
  zero : ∀ m, ok m → ∀ p, T m ∅ p

theorem collect (main : Upgrade W D T) (zero : Often fun m => ∀ p, T m ∅ p)
    (steps : ∀ i ∈ D, CommonAt W i T) :
    ∃ (ok : Model L → Prop) (K : Knows (Cell L)), Often ok ∧ Suitable K ∧ Interface W D T ok K := by
  obtain ⟨ok,K,a,b,t⟩ := main
  choose good rule o c k using fun i : D => steps _ i.property
  let tag : D → Cell L := fun i => time i.val
  have inj : Function.Injective tag := fun _ _ h => Subtype.ext (time.inj h)
  let K' : Knows (Cell L) := fun u m =>
    K u m ∧ ∀ i : D, tag i ∈ m → rule i u m
  have rich := a.and (zero.and (visit inj o))
  have fine : Suitable K' := fun u h =>
    (b u h).and (visit inj (fun i => c i u h))
  refine ⟨_,K',rich,fine,?_,?_,fun _ h => h.2.1⟩
  · intro i l M g e
    let j : D := ⟨i,l⟩
    have seen (n) : tag j ∈ M n := g.mono (Nat.zero_le _) e
    exact k j M ⟨fun n => (g.good n).2.2 j (seen n),g.count,g.mono,
      fun p q r h l => (g.prior p q r h l).2 j (seen r)⟩
  intro J _ _ _ _ M g
  exact t M ⟨fun i => (g.good i).1,g.count,g.mono,fun i j n h l => (g.prior i j n h l).1⟩

variable {m : Model L}

structure Start (W : Run L) (m : Model L) : Prop where
  count : m.Countable
  basic : HighPath.Closed W (plans m) (groups m) (times m) (spans m)
  empty : ∅ ∈ spans m
  high : ∀ i ∈ times m, Iic i ∈ spans m

def Start.hull (h : Start W m) : Hull W :=
  ⟨plans m,groups m,times m,spans m,h.basic,h.empty,h.high⟩

theorem start (W : Run L) : Often (Start W) := by
  have small := Often.all (P := fun m : Model L => m.Countable) (fun _ c => c)
  have s := visit (ti (L := L)) fun i => Often.include_one (span (Iic i))
  exact (small.and ((Cell.closed W).and ((Often.include_one (span ∅)).and s))).mono
    (fun _ ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩)

def contains (m : Model L) (ok : Model L → Prop) (n : Model L) := ok n ∧ m ⊆ n

abbrev History (m : Model L) (ok : Model L → Prop) (K : Knows (Cell L)) :=
  Stack (contains m ok) K

def oversees (T : MasterTest L) (x y : History m ok K) (A : Set (Stage θ)) (r : Whole L) :=
  ∀ n ∈ y.rows \ x.rows, T n A r

def known (x : History m ok K) := plans (m ∪ x.seen)

theorem upgrade (h : ExtendAll W D T ok K) (x y : History m ok K)
    (l : x ≤ y) (u : A ∈ spans m) (v : B ∈ spans m)
    (a : Lower A) (b : Lower B) (ab : A ⊆ B) (bd : B ⊆ D)
    (g : p ∈ known x) : ∃ q, ∀ r, oversees T x y A r → Le W A r p →
      oversees T x y B (paste A r q) ∧ Le W B (paste A r q) (paste A r p) := by
  by_cases d : (y.rows \ x.rows).Nonempty
  · obtain ⟨J,ord,wf,c,bot,M,z,e⟩ := Stack.difference l d
    have first : M ⊥ ∈ y.rows \ x.rows := e ▸ mem_range_self _
    have k := (z.good ⊥).2
    have f : p ∈ plans (M ⊥) :=
      union_subset k ((show Stack.Before _ _ from l).has _ first.1 first.2) g
    obtain ⟨q,t⟩ := h M ⟨fun j => (z.good j).1,z.count,z.mono,z.prior⟩
      A (k u) B (k v) a b ab bd p f
    refine ⟨q,?_⟩
    intro r t' g'
    obtain ⟨o,k⟩ := t r (fun j => t' _ (e ▸ mem_range_self j)) g'
    exact ⟨fun n a => by obtain ⟨j,rfl⟩ := mem_range.mp (e.symm ▸ a); exact o j,k⟩
  exact ⟨p,fun _ _ _ => ⟨fun _ h => (d ⟨_,h⟩).elim,Le.self _ _ _⟩⟩

def system [Uncountable (Cell L)] (g : Interface W D T ok K) (a : Often ok)
    (k : Suitable K) (t : Start W m) (h : ok m) (b : K ∅ m) :
    Hull.Context t.hull D (History m ok K) where
  knows := known
  base _ := fun _ p => .inl p
  add u p := by
    obtain ⟨v,l,y⟩ := Stack.note u (plan p)
    exact ⟨v,l,.inr y⟩
  larger := by
    intro x y l p q
    exact union_subset_union_right m (show Stack.Before x y from l).info q
  limit := Stack.limit
  master := oversees T
  split := by
    intro x y z l f A p r
    exact ⟨fun _ m => r _ ⟨(show Stack.Before _ _ from f).sub m.1,m.2⟩,
      fun _ m => r _ ⟨m.1,fun e => m.2 ((show Stack.Before _ _ from l).sub e)⟩⟩
  start := fun _ y _ p n u => g.zero n (y.good n u.1).2.1 p
  upgrade := fun x y l _ u _ v A B ab bd _ e => upgrade g.high x y l u v A B ab bd e
  step := by
    intro i e f G d p j x
    have high : Often (contains m ok) := a.and (Often.include_set t.count)
    obtain ⟨y,l,M,c,w,r⟩ := Stack.block x high k t.count ⟨h,Subset.rfl⟩ b
    have u := g.common i f M ⟨fun n => (c.good n).1,c.count,c.mono,c.prior⟩
    have q : i ∈ times (M 0) := by rw [w]; exact e
    have z := u q
    unfold Projects at z
    rw [w] at z
    obtain ⟨J,s,p',a,b⟩ := z G d p j
    exact ⟨y,l,J,s,p',a,fun r' lb ma => b _ lb fun n => ma _ (r n)⟩

open Neutral.ListStep.Prefix (Total)

theorem total_of_often (h : Often fun m : Model L =>
    ∀ p ∈ plans m, ∃ q, Le W D q p ∧
      ∀ E ∈ groups m, Dense W D E → ∃ y ∈ E, y ∈ plans m ∧ Le W D q y)
    (b : Lower D) : @Total (Plan L D) (W.order D) := by
  let _ := W.order D
  intro X f d inj A small F cnt p
  let left : X → X ⊕ Cell L := Sum.inl
  let right : Cell L → X ⊕ Cell L := Sum.inr
  have li : Function.Injective left := fun _ _ e => Sum.inl.inj e
  have ri : Function.Injective right := fun _ _ e => Sum.inr.inj e
  have old : Often fun S : Set X => ∀ s : Finset X, (s : Set X) ⊆ S → F s ⊆ S := by
    refine ⟨fun l => ⟨F l.toFinset,cnt _⟩,?_⟩
    intro S _ g s u
    have e := g s.toList fun _ a => u (Finset.mem_toList.mp a)
    simpa using e
  have rightRule := pull_rule ri h
  have leftRule := pull_rule li ((Often.include_set small).and old)
  have names := visit (ri.comp Cell.pi) fun x => Often.include_one (left (f (restrictPlan D x)))
  have requests := visit (li.comp inj) fun E =>
    Often.include_one (right (many (restrictPlan D ⁻¹' E)))
  have init := Often.include_one (right (plan p.send))
  obtain ⟨m,c,g,⟨a,o⟩,n,r,y⟩ := Stack.find
    (rightRule.and (leftRule.and (names.and (requests.and init))))

  obtain ⟨q,l,t⟩ := g p.send y
  refine ⟨left ⁻¹' m,c.preimage li,a,o,restrictPlan D q,?_,?_⟩
  · simpa only [restrict_send] using (restrict_iff b).mpr l
  intro E e a
  have z : Dense W D (restrictPlan D ⁻¹' E) := by
    intro w
    obtain ⟨u,k,g⟩ := a (restrictPlan D w)
    exact ⟨u.send,by change restrictPlan D u.send ∈ E; rwa [restrict_send],
      (restrict_iff b).mp (by rwa [restrict_send])⟩
  obtain ⟨w,k,i,j⟩ := t _ (r E e) z
  exact ⟨_,k,n _ i,(restrict_iff b).mpr j⟩

theorem total [Uncountable (Cell L)] (v : Valid W D) (d : Lower D)
    (main : Upgrade W D T) (zero : Often fun m => ∀ p, T m ∅ p)
    (steps : ∀ i ∈ D, CommonAt W i T) : @Total (Plan L D) (W.order D) := by
  obtain ⟨ok,K,a,k,g⟩ := collect main zero steps
  apply total_of_often _ d
  have empty := k ∅ countable_empty
  refine ((start W).and (a.and (empty.and (Often.include_one (span (L := L) D))))).mono ?_
  rintro m ⟨t,h,b,r⟩ p y
  exact (system g a k t h b).total v d r y

end
end PaperII.Towers
