import Moore.Powers

/-!
# The two-point test for names of finite specializing posets

All hypotheses refer to the original prefix. A predecessor can be
assigned a natural number in the countable predecessor set, on a
stronger condition. A chain name is presented by positive membership
decisions; the no-uncountable-chain premise bounds its possible members.
Actual pair grants may just be positive terms from deciding antichains.
-/

namespace Moore.FS

open Set
open Moore.Fiber
open Continuum (CCC Compatible)

variable {P N X I : Type} [Preorder P]

structure NamedTree (P N : Type) [Preorder P] where
  active : P → N → Prop
  below : P → N → N → Prop
  active_down : ∀ {p q x}, q ≤ p → active p x → active q x
  below_down : ∀ {p q x y}, q ≤ p → below p x y → below q x y
  linear : ∀ {p x y z}, below p x z → below p y z →
    ∃ q ≤ p, below q x y ∨ below q y x
  number : P → N → N → ℕ → Prop
  decide : ∀ {p x z}, below p x z → ∃ q ≤ p, ∃ n, number q x z n
  unique : ∀ {p q x y z n}, number p x z n → number q y z n → Compatible p q → x = y

namespace NamedTree

variable (T : NamedTree P N)

def ChainName (C : P → N → Prop) :=
  (∀ p x, C p x → T.active p x) ∧
  (∀ p q x, q ≤ p → C p x → C q x) ∧
  ∀ p x y, C p x → C p y → x ≠ y → ∃ q ≤ p, T.below q x y ∨ T.below q y x

def SmallChains := ∀ C, T.ChainName C → {x | ∃ p, C p x}.Countable

def preds (x : N) := {y | ∃ p, T.below p y x}

theorem countable_preds (cc : CCC P) (x : N) : (T.preds x).Countable := by
  let V (n : ℕ) := {y | ∃ p, T.number p y x n}
  have small (n : ℕ) : (V n).Countable := by
    by_contra h
    have := subtype_uncountable h
    choose p hp using fun y : V n => y.property
    obtain ⟨i,j,ne,hij⟩ := ccc_pair cc p
    exact ne (Subtype.ext (T.unique (hp i) (hp j) hij))
  apply (countable_iUnion small).mono
  rintro y ⟨p,hp⟩
  obtain ⟨q,_,n,hn⟩ := T.decide hp
  exact mem_iUnion.mpr ⟨n,q,hn⟩

def Clash (p : P) (x y : N × ℕ) :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
  (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ (T.below p x.1 y.1 ∨ T.below p y.1 x.1))

def Legal (p : P) (x y : N × ℕ) :=
  T.active p x.1 ∧ T.active p y.1 ∧ ∀ q ≤ p, ¬T.Clash q x y

structure GrantsFor (Y : P → (N × ℕ) → (N × ℕ) → Prop) : Prop where
  down : ∀ {p q x y}, q ≤ p → Y p x y → Y q x y
  symm : ∀ {p x y}, Y p x y → Y p y x
  sound : ∀ {p x y}, Y p x y → T.Legal p x y
  dense : ∀ {p x y}, T.Legal p x y → ∃ q ≤ p, Y q x y

variable {T} {Y : P → (N × ℕ) → (N × ℕ) → Prop}

theorem GrantsFor.conflict (g : T.GrantsFor Y) {p : P} {x y : N × ℕ}
    (u : T.active p x.1) (v : T.active p y.1) (a : Apart Y p x y) :
    ∃ q ≤ p, T.Clash q x y := by
  by_contra! h
  obtain ⟨q,hq,hy⟩ := g.dense (x := x) (y := y) ⟨u,v,h⟩
  exact a q hq hy

def lower (T : NamedTree P N) (x : N × ℕ) :=
  (insert x.1 (T.preds x.1)) ×ˢ (univ : Set ℕ)

theorem GrantsFor.above (g : T.GrantsFor Y) {p : P} {x z : N × ℕ}
    (u : T.active p x.1) (v : T.active p z.1) (a : Apart Y p x z)
    (out : z ∉ T.lower x) : ∃ q ≤ p, x.2 = z.2 ∧ T.below q x.1 z.1 := by
  obtain ⟨q,hq,h⟩ := g.conflict u v a
  rcases h with ⟨e,_⟩ | ⟨_,e,h|h⟩
  · exact (out ⟨Or.inl e.symm,mem_univ _⟩).elim
  · exact ⟨q,hq,e,h⟩
  · exact (out ⟨Or.inr ⟨q,h⟩,mem_univ _⟩).elim

def GrantsFor.fork (g : T.GrantsFor Y) (cc : CCC P) : Fork Y where
  down := g.down
  symm := g.symm
  low := T.lower
  small x := ((T.countable_preds cc x.1).insert _).prod countable_univ
  law := by
    intro p x y z u v w t diff h k a b
    have ax := (g.sound u).1
    have ay := (g.sound v).1
    have az := (g.sound w).1
    obtain ⟨q,hq,xz,ux⟩ := g.above ax az a h
    obtain ⟨r,hr,yz,uy⟩ := g.above (T.active_down hq ay) (T.active_down hq az) (b.down hq) k
    have e := xz.trans yz.symm
    have same : x.1 ≠ y.1 := fun h => diff (Prod.ext h e)
    obtain ⟨s,hs,hxy⟩ := T.linear (T.below_down hr ux) uy
    exact (g.sound t).2.2 s (hs.trans (hr.trans hq)) (Or.inr ⟨same,e,hxy⟩)

theorem GrantsFor.singles (g : T.GrantsFor Y) (cc : CCC P) (small : T.SmallChains) :
    Singles Y := by
  classical
  intro J un p x good
  by_contra! bad
  obtain ⟨S,hs,eq⟩ := thin_countable (fun i => (x i).2)
  have := subtype_uncountable hs
  let C (q : P) (u : N) := ∃ i : S, q ≤ p i ∧ (x i).1 = u
  have chain : T.ChainName C := by
    refine ⟨?_,?_,?_⟩
    · rintro q _ ⟨i,h,rfl⟩
      exact T.active_down h (g.sound (good i)).1
    · rintro q r _ h ⟨i,u,rfl⟩
      exact ⟨i,h.trans u,rfl⟩
    · rintro q _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ne
      have diff : i.val ≠ j.val := fun he => ne (congrArg (fun k => (x k).1) he)
      have a : Apart Y q (x i) (x j) :=
        fun r h => bad i j diff r (h.trans hi) (h.trans hj)
      obtain ⟨r,hr,h⟩ := g.conflict (T.active_down hi (g.sound (good i)).1)
        (T.active_down hj (g.sound (good j)).1) a
      exact ⟨r,hr,(h.resolve_left (fun m => ne m.1)).2.2⟩
  let U := {u | ∃ q, C q u}
  have count : U.Countable := small C chain
  have fibers (u : N) : {i : S | (x i).1 = u}.Countable := by
    by_contra h
    have := subtype_uncountable h
    obtain ⟨i,j,ne,r,l,m⟩ := ccc_pair cc (fun i : {i : S | (x i).1 = u} => p i.val)
    have same := Prod.ext (i.property.trans j.property.symm)
      (eq _ i.val.property _ j.val.property)
    apply bad i.val j.val (fun e => ne (Subtype.ext (Subtype.ext e))) r l m
    rw [← same]
    exact g.down l (good _)
  apply not_countable_univ (α := S)
  apply (count.biUnion fun u _ => fibers u).mono
  intro i _
  exact mem_iUnion₂.mpr ⟨(x i).1,⟨p i,i,le_rfl,rfl⟩,rfl⟩

end NamedTree

variable [LinearOrder I] {D : Plan I X} {A B : Set I} {i : I}

theorem countable_stage (cc : CCC (Cond D B))
    (small : {x | ∃ p, Allow D B i p x x}.Countable) : Stage D B i := by
  let S := {x | ∃ p, Allow D B i p x x}
  have down {p q : Cond D B} {x y} (l : q ≤ p) (h : Allow D B i p x y) :
      Allow D B i q x y := ⟨h.1.mono l,h.2.mono l⟩
  refine ⟨⟨⟨down,fun h => h.symm,fun _ => S,fun _ => small,
    fun _ _ h _ _ out _ _ _ => out ⟨_,h⟩⟩⟩,?_⟩
  intro J un p x ok
  have : Countable S := small.to_subtype
  obtain ⟨T,ht,all⟩ := thin_countable (fun j : J => (⟨x j,p j,ok j⟩ : S))
  have := subtype_uncountable ht
  obtain ⟨j,k,ne,s,u,v⟩ := ccc_pair cc (fun j : T => p j)
  have eq : x k = x j := congrArg Subtype.val (all k k.property j j.property)
  exact ⟨j,k,fun h => ne (Subtype.ext h),s,u,v,by rw [eq]; exact down u (ok j)⟩

theorem coloring_stage {D : Plan I (N × ℕ)} (cc : CCC (Cond D B))
    (T : NamedTree (Cond D B) N) (g : T.GrantsFor (Allow D B i)) (small : T.SmallChains) :
    Stage D B i := ⟨⟨g.fork cc⟩,g.singles cc small⟩

/-- A local test whose only ccc input is that of the strict prefix. -/
def LocalStep (D : Plan I (N × ℕ)) (B : Set I) (i : I) :=
  {x | ∃ p, Allow D B i p x x}.Countable ∨
    ∃ T : NamedTree (Cond D B) N, T.GrantsFor (Allow D B i) ∧ T.SmallChains

theorem local_stage {D : Plan I (N × ℕ)} (cc : CCC (Cond D B))
    (h : LocalStep D B i) : Stage D B i := by
  rcases h with h|⟨T,g,small⟩
  · exact countable_stage cc h
  · exact coloring_stage cc T g small

theorem all_stages [WellFoundedLT I] {D : Plan I (N × ℕ)} (b : Closed D B)
    (h : ∀ i ∈ B, LocalStep D (B ∩ Iio i) i) : ∀ i ∈ B, Stage D (B ∩ Iio i) i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    apply local_stage _ (h i hi)
    apply Powers.ccc (A := ∅)
    apply finite_powers (b.inter (closed_below D i))
    intro j hj
    have eq : B ∩ Iio i ∩ Iio j = B ∩ Iio j :=
      Subset.antisymm (fun _ m => ⟨m.1.1,m.2⟩)
        (fun _ m => ⟨⟨m.1,lt_trans m.2 hj.2⟩,m.2⟩)
    rw [eq]
    exact ih j hj.2 hj.1

/-- No chain preservation hypotheses over products or rearrangements
occur in the assumptions. -/
theorem local_quotient_powers [WellFoundedLT I] {D : Plan I (N × ℕ)}
    (a : Closed D A) (b : Closed D B) (ab : A ⊆ B)
    (h : ∀ i ∈ B, LocalStep D (B ∩ Iio i) i) : Powers D A B :=
  quotient_powers a b ab (all_stages b h)

end Moore.FS
