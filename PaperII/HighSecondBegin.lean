import PaperII.HighSecondSeal

/-! # The geometry of the first letter

The first letter has no ladder tests. Restrict a condition containing
the master node to the nodes strictly below it and all decorations
anchored below it. This is a side condition in the hull. Any internal
extension can be combined with the external condition once the first
blocks agree.
-/
namespace PaperII.HighSecond
open Moore Moore.Iteration Moore.Iteration.Skolem Moore.Traces Set
open scoped Classical
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z}
  [PartialOrder B] [OrderTop B] {H : Skeleton A L B} {M : O → Signals A L}
  {X Y : Type} [Preorder Y] [OrderTop Y]

/-- A literal countably closed preparation as the block at level 1. -/
structure Begin (H : Skeleton A L B) (M : O → Signals A L) (X Y : Type)
    [Preorder Y] [OrderTop Y] where
  read : Option L → Prep X Y
  write : Prep X Y → Option L
  inverse : ∀ p, read (write p) = p
  nil : read none = ⊤
  allowed : ∀ p w, (H.language M).allowed 1 w (write p)
  order : ∀ a b, H.value 1 a ≤ H.value 1 b ↔ read a ≤ read b
  quiet : ∀ a, ¬(H.language M).named 1 a

namespace Begin

abbrev F (H : Skeleton A L B) (M : O → Signals A L) := H.language M
variable (T : Begin H M X Y)
def atOne (p : Plan A L) := T.read (p.data 1).block

theorem down {p q : Plan A L} (l : Through (F H M) 1 q p) : T.atOne q ≤ T.atOne p :=
  (T.order _ _).mp ((H.step M _ _ _).mp (l _ le_rfl)).2.2

def put (p : Plan A L) (a : Prep X Y) : Plan A L :=
  ⟨p.gens,fun j => if j = 1 then {p.data j with block := T.write a} else p.data j⟩

theorem at_put (p : Plan A L) (a : Prep X Y) : T.atOne (T.put p a) = a := by
  simp [atOne,put,T.inverse]

theorem install {α : O} (pos : 1 ≤ α) {p : Plan A L}
    (hp : Good (F H M) α p) {a : Prep X Y} (l : a ≤ T.atOne p) :
    Good (F H M) α (T.put p a) ∧ Through (F H M) α (T.put p a) p := by
  have le : Through (F H M) α (T.put p a) p := by
    intro j _
    apply (H.step M _ _ _).mpr
    refine ⟨Subset.rfl,?_,?_⟩
    · unfold put
      dsimp
      split <;> exact en_self _
    by_cases e : j = 1
    · subst j
      apply (T.order _ _).mpr
      exact (T.at_put p a).le.trans l
    simp [put,e]
  refine ⟨⟨hp.gen,?_,hp.chain,?_,?_⟩,le⟩
  · obtain ⟨s,hs,k⟩ := hp.data
    refine ⟨insert 1 s,?_,?_⟩
    · intro j m
      rcases Finset.mem_insert.mp m with rfl|h
      · exact ⟨pos,0,by simp⟩
      exact hs j h
    intro j m
    simp only [Finset.mem_insert,not_or] at m
    simp [put,m.1,k j m.2]
  · intro j
    unfold put
    dsimp
    split <;> exact hp.typed _
  intro j hj w adm
  have old := hp.valid j hj w (persist _ (H.persistent M) le hj adm)
  by_cases e : j = 1
  · subst j
    simp only [put]
    have v := old.2
    exact ⟨T.allowed a w,v.chain,v.finite_dec,v.finite_tests,v.anchored,v.decor,v.tested,v.passes⟩
  simpa only [put,ite_eq_right e] using old

def sheet (e : Finset (Gen A)) (d : Set (Option (Set A) × A)) (fin : d.Finite)
    (b : Option L) : Plan A L :=
  ⟨e,fun j => if j = 1 then ⟨d,∅,b,fin,finite_empty⟩ else blank⟩

theorem at_sheet (e : Finset (Gen A)) (d : Set (Option (Set A) × A)) (fin : d.Finite)
    (b : Option L) : (sheet e d fin b).data 1 = ⟨d,∅,b,fin,finite_empty⟩ := by
  simp [sheet]

omit [OrderTop Y] [Preorder Y] in
theorem first_good {e : Finset (Gen A)} {d : Set (Option (Set A) × A)} {fin : d.Finite}
    {b : Option L} (gen : ∀ g ∈ e, Legal (F H M) 1 g)
    (chain : H.Chain 1 (H.nodes e 1))
    (typ : ∀ x a, (x,a) ∈ d → a ∈ H.H 1)
    (anch : ∀ x a, (some x,a) ∈ d → x ∈ H.nodes e 1)
    (decor : ∀ x a, (x,a) ∈ d → ∀ z ∈ H.nodes e 1, H.earlier 1 x z → a ∈ z)
    (allow : ∀ w, (F H M).allowed 1 w b) :
    Good (F H M) 1 (sheet e d fin b) := by
  have chains : ∀ j ≤ 1, H.Chain j (H.nodes e j) := by
    intro j h
    rcases h.eq_or_lt with rfl|l
    · exact chain
    intro x hx
    obtain ⟨g,_,hg,_⟩ := hx
    exact ((show (1 : O) ≤ j by simpa using Order.succ_le_of_lt hg.2.1).not_gt l).elim
  refine ⟨gen,⟨{1},?_,?_⟩,chains,?_,?_⟩
  · simp
    exact ⟨0,by simp⟩
  · intro j m
    simp only [Finset.mem_singleton] at m
    simp [sheet,m]
  · intro j
    by_cases h : j = 1
    · subst j
      rw [at_sheet]
      exact ⟨typ,by simp⟩
    simpa [sheet,h] using typed_blank (F H M) j
  intro j hj w _
  by_cases h : j = 1
  · subst j
    rw [at_sheet]
    exact ⟨allow _,chain,fin,by simp [evalAt],fun {_ _} a => anch _ _ a,
      fun {_ _} m {_} z k => decor _ _ m _ z k,by simp [evalAt],by simp [evalAt]⟩
  simp only [sheet,ite_eq_right h]
  exact check_blank (F H M) (chains _ hj) w

open Skolem.Tag

variable {U : Type} [Preorder U] {G : Geometry (F H M)} {C : AntichainChoice U}
  {S : Set (Tag A L U)}

def add (p : Plan A L) (x : Option (Set A)) (a : A) : Plan A L :=
  sheet p.gens (insert (x,a) (p.data 1).dec) ((p.data 1).finiteDec.insert _) none

def knowDecor (A : Type u) (L : Type v) (U : Type) : Rule (Tag A L U)
  | [plan p,raw a] => ⟨{plan (add p none a)},countable_singleton _⟩
  | [plan p,node x,raw a] => ⟨{plan (add p (some x.val) a)},countable_singleton _⟩
  | _ => ⟨∅,countable_empty⟩

theorem known_sheet (std : Standard G C S) (cl : Closed (knowDecor A L U) S)
    (e : Finset (Gen A)) (he : H.Internal (objects S) e)
    (d : Set (Option (Set A) × A)) (fin : d.Finite)
    (anch : ∀ x a, (some x,a) ∈ d → x ∈ H.nodes e 1)
    (dec : ∀ x a, (x,a) ∈ d → a ∈ objects S) :
    plan (sheet e d fin (none : Option L)) ∈ S := by
  induction d,fin using Set.Finite.induction_on with
  | empty =>
    have a : (sheet e ∅ finite_empty (none : Option L)) = bare e := by
      unfold sheet bare
      congr 1
      funext j
      split <;> rfl
    rw [a]
    exact std.bare_mem _ he
  | @insert y d _ fin ih =>
    obtain ⟨x,a⟩ := y
    have old := ih (fun x a m => anch x a (Or.inr m)) (fun x a m => dec x a (Or.inr m))
    let p := sheet e d fin (none : Option L)
    have na : raw a ∈ S := dec x a (Or.inl rfl)
    have k : plan (add p x a) ∈ S := by
      cases x with
      | none => exact cl [plan p,raw a] (by simp [p,old,na]) rfl
      | some x =>
        have m := anch x a (Or.inl rfl)
        have below := (H.internal_node std.model he m).2
        obtain ⟨g,hg,_,rfl⟩ := m
        have n := std.knows_node ((he g hg).1.mono inter_subset_left) below.2.1.1
        exact cl [plan p,node ⟨g.body ∩ H.H 1,(he g hg).1.mono inter_subset_left⟩,raw a]
          (by simp [p,old,na,n]) rfl
    simp only [add,p,at_sheet] at k
    exact k

theorem restriction (std : Standard G C S) (cl : Closed (knowDecor A L U) S)
    {q : Plan A L} (h : Good (F H M) 1 q)
    (mq : H.proj (objects S) 1 ∈ H.nodes q.gens 1) :
    ∃ p, plan p ∈ S ∧ Good (F H M) 1 p ∧ (p.data 1).block = none ∧
      (∀ x ∈ H.nodes q.gens 1, H.Below 1 x (H.proj (objects S) 1) → x ∈ H.nodes p.gens 1) ∧
      ∀ x a, (x,a) ∈ (q.data 1).dec → H.earlier 1 x (H.proj (objects S) 1) →
        (x,a) ∈ (p.data 1).dec := by
  let m := H.proj (objects S) 1
  let e := q.gens.filter (fun g => H.onTrace g 1 ∧ H.Below 1 (H.proj g.body 1) m)
  have sub : H.nodes e 1 ⊆ H.nodes q.gens 1 := by
    rintro _ ⟨g,n,z,rfl⟩
    exact ⟨g,(Finset.mem_filter.mp n).1,z,rfl⟩
  have capture (x) (a : x ∈ H.nodes q.gens 1) (b : H.Below 1 x m) : x ∈ H.nodes e 1 := by
    obtain ⟨g,n,z,rfl⟩ := a
    exact ⟨g,Finset.mem_filter.mpr ⟨n,z,b⟩,z,rfl⟩
  have ie : H.Internal (objects S) e := by
    intro g hg
    obtain ⟨n,v,w⟩ := Finset.mem_filter.mp hg
    obtain ⟨c,l,_,k,_⟩ := h.gen g n
    have gt : g.top = 1 := l.antisymm v.1
    rw [gt] at k
    have y : H.proj g.body 1 = g.body := inter_eq_self_of_subset_left k
    rw [y] at w
    exact ⟨c,w.2.1.1,by rw [gt]; change (F H M).obj 1 ∈ objects S; simpa using std.succ std.zero⟩
  let d := {v ∈ (q.data 1).dec | H.earlier 1 v.1 m}
  have fin : d.Finite := (q.data 1).finiteDec.subset fun _ z => z.1
  have valid := (h.valid 1 le_rfl _ (H.sat_self 1 q)).2
  have anch : ∀ x a, (some x,a) ∈ d → x ∈ H.nodes e 1 :=
    fun _ _ n => capture _ (valid.anchored n.1) n.2
  have typed : ∀ x a, (x,a) ∈ d → a ∈ H.H 1 := fun _ _ n => (h.typed 1).1 _ _ n.1
  have dec : ∀ x a, (x,a) ∈ d → a ∈ objects S :=
    fun _ _ n => (valid.decor n.1 mq n.2).1
  refine ⟨sheet e d fin none,known_sheet std cl e ie d fin anch dec,
    first_good (fun g a => h.gen g (Finset.mem_filter.mp a).1)
      (fun {_} x {_} y => h.chain _ le_rfl (sub x) (sub y)) typed anch
      (fun _ _ n _ z => valid.decor n.1 (sub z)) (fun _ => (F H M).blankOk _ _),
    by rw [at_sheet],capture,?_⟩
  intro x a z k
  rw [at_sheet]
  exact ⟨z,k⟩

theorem dominates {p q : Plan A L} (hp : Good (F H M) 1 p) (hq : Good (F H M) 1 q)
    (inc : H.nodes p.gens 1 ⊆ H.nodes q.gens 1)
    (more : (p.data 1).dec ⊆ (q.data 1).dec)
    (l : T.atOne q ≤ T.atOne p) : Through (F H M) 1 q p := by
  intro i h
  apply (H.step M _ _ _).mpr
  rcases h.eq_or_lt with eq|lt
  · subst i
    refine ⟨inc,⟨more,?_⟩,(T.order _ _).mpr l⟩
    rintro ⟨x,t,a⟩ m
    exact (T.quiet a ((hp.typed 1).2 x t a m)).elim
  have zero (e : Plan A L) (g : Good (F H M) 1 e) : H.nodes e.gens i = ∅ ∧ e.data i = blank := by
    constructor
    · apply eq_empty_of_forall_notMem
      rintro _ ⟨_,_,m,_⟩
      exact (show (1 : O) ≤ i by simpa using Order.succ_le_of_lt m.2.1).not_gt lt
    obtain ⟨f,k,x⟩ := g.data
    apply x
    intro m
    obtain ⟨j,v⟩ := (k i m).2
    have a : 0 < i := v.symm ▸ (zero_le.trans_lt (Order.lt_succ j))
    exact (show (1 : O) ≤ i by simpa using Order.succ_le_of_lt a).not_gt lt
  rw [Skeleton.le,(zero p hp).1,(zero p hp).2,(zero q hq).2]
  exact ⟨empty_subset _,en_self _,le_rfl⟩

theorem attach (std : Standard G C S) {q r : Plan A L}
    (hq : Good (F H M) 1 q) (hr : Good (F H M) 1 r)
    (mq : H.proj (objects S) 1 ∈ H.nodes q.gens 1)
    (nr : plan r ∈ S) (l : T.atOne q ≤ T.atOne r)
    (cap : ∀ x ∈ H.nodes q.gens 1, H.Below 1 x (H.proj (objects S) 1) → x ∈ H.nodes r.gens 1)
    (dec : ∀ x a, (x,a) ∈ (q.data 1).dec → H.earlier 1 x (H.proj (objects S) 1) →
      (x,a) ∈ (r.data 1).dec) : Compatible (F H M) 1 q r := by
  let m := H.proj (objects S) 1
  have i := std.internal hr nr
  have h (x) (hx : x ∈ H.nodes r.gens 1) := (H.internal_node std.model i.gens hx).2
  have vr := (hr.valid 1 le_rfl _ (H.sat_self 1 r)).2
  have vq := (hq.valid 1 le_rfl _ (H.sat_self 1 q)).2
  have v := H.append_above vr (hq.chain 1 le_rfl) mq h cap (i.dec 1)
  let d := (q.data 1).dec ∪ (r.data 1).dec
  have fin : d.Finite := (q.data 1).finiteDec.union (r.data 1).finiteDec
  let e := q.gens ∪ r.gens
  have eq : H.nodes e 1 = H.nodes q.gens 1 ∪ H.nodes r.gens 1 := H.nodes_union _ _ _
  let w := sheet e d fin (T.write (T.atOne q))
  have good : Good (F H M) 1 w := by
    refine first_good ?_ (by rw [eq]; exact v.chain) ?_ ?_ ?_ (T.allowed _)
    · exact fun g a => (Finset.mem_union.mp a).elim (hq.gen g) (hr.gen g)
    · exact fun x a k => k.elim ((hq.typed 1).1 x a) ((hr.typed 1).1 x a)
    · intro x a k
      rw [eq]
      exact k.imp (fun n => vq.anchored n) (fun n => vr.anchored n)
    intro x a k z m' low
    rw [eq] at m'
    rcases k with k|k
    · rcases m' with u|u
      · exact vq.decor k u low
      have early : H.earlier 1 x m := by
        cases x with
        | none => trivial
        | some x => exact H.below_trans low (h _ u)
      exact vr.decor (dec _ _ k early) u low
    exact v.decor k m' low
  have same : T.atOne w = T.atOne q := by
    unfold atOne w
    rw [at_sheet]
    exact T.inverse _
  have dw : (w.data 1).dec = d := by unfold w; rw [at_sheet]
  refine ⟨w,good,T.dominates hq good ?_ ?_ same.le,T.dominates hr good ?_ ?_ (same.le.trans l)⟩
  · change H.nodes q.gens 1 ⊆ H.nodes e 1
    rw [eq]
    exact subset_union_left
  · rw [dw];exact subset_union_left
  · change H.nodes r.gens 1 ⊆ H.nodes e 1
    rw [eq]
    exact subset_union_right
  rw [dw]
  exact subset_union_right

end Begin
end
end PaperII.HighSecond
