import PaperII.HighPathClosed

/-!
# A collapse order over a proper prefix

Labels are names for partial functions with locally countable domain.
The definition uses dense local covers by old countable sets. Countable
traces on the prefix provide one such cover for a union of countably
many labels. This is essential when the prefix adds reals.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

open Cardinal
namespace Drop
variable {I : Type}
abbrev Bits (P I X : Type) [Preorder P] := I → X → Value P

def Covers (f : Bits P I X) (p : P) (s : Set I) :=
  ∀ q ≤ p, ∀ i x, (f i x).atCond q → i ∈ s

structure Label (P I X : Type) [Preorder P] where
  bit : Bits P I X
  single : ∀ p i x y, (bit i x).atCond p → (bit i y).atCond p → x = y
  small : ∀ p, ∃ q ≤ p, ∃ s : Set I, s.Countable ∧ Covers bit q s

theorem size {ρ : K} (r : Weak.Room ρ) (a : #P < ρ) (b : #I < ρ) (c : #X < ρ) :
    #(Label P I X) < ρ := by
  apply lt_of_le_of_lt _ (r.arrow b ((r.stays a).few X c))
  apply mk_le_of_injective (f := Label.bit)
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
  cases e
  rfl

def Below (p : P) (f g : Label P I X) :=
  ∀ q ≤ p, ∀ i x, (g.bit i x).atCond q → (f.bit i x).atCond q

abbrev order (P I X : Type) [Preorder P] : Preorder (P × Label P I X) where
  le a b := a.1 ≤ b.1 ∧ Below a.1 a.2 b.2
  le_refl _ := ⟨le_rfl,fun _ _ _ _ h => h⟩
  le_trans _ _ _ l k := ⟨l.1.trans k.1,fun q j i x h =>
    l.2 _ j i x (k.2 q (j.trans l.1) i x h)⟩

def blank (P I X : Type) [Preorder P] : Label P I X where
  bit _ _ := Value.const P False
  single _ _ _ _ h := False.elim h
  small p := ⟨p,le_rfl,∅,countable_empty,fun _ _ _ _ h => False.elim h⟩

def Supported {J : Type} (u : J → P) (f : J → Label P I X) :=
  ∀ p, ∃ q ≤ p, ∃ s : Set I, s.Countable ∧
    ∀ j r, r ≤ q → r ≤ u j → ∀ i x, ((f j).bit i x).atCond r → i ∈ s

def Consistent {J : Type} (u : J → P) (f : J → Label P I X) :=
  ∀ j k r, r ≤ u j → r ≤ u k → ∀ i x y, ((f j).bit i x).atCond r →
    ((f k).bit i y).atCond r → x = y

variable {J : Type} {u : J → P} {f : J → Label P I X}

def joined (u : J → P) (f : J → Label P I X) (i : I) (x : X) : Value P :=
  Value.close fun p => ∃ j, p ≤ u j ∧ ((f j).bit i x).atCond p

def merge (c : Consistent u f) (s : Supported u f) : Label P I X where
  bit := joined u f
  single := by
    intro p i x y a b
    obtain ⟨q,l,j,r,h⟩ := a p le_rfl
    obtain ⟨t,k,w,d,g⟩ := b q l
    exact c j w t (k.trans r) d i x y (Value.down _ k h) g
  small := by
    intro p
    obtain ⟨q,l,S,n,h⟩ := s p
    refine ⟨q,l,S,n,?_⟩
    intro t k i x g
    obtain ⟨r,o,j,e,v⟩ := g t le_rfl
    exact h j r (o.trans k) e i x v

theorem merge_extends (c : Consistent u f) (s : Supported u f) (j : J) :
    Below (u j) (merge c s) (f j) := by
  intro q k i x g t l
  exact ⟨t,le_rfl,j,l.trans k,Value.down _ l g⟩

theorem mix (u : J → P) (h : ∀ i j, Compatible (u i) (u j) → i = j)
    (f : J → Label P I X) :
    ∃ b, ∀ j, Below (u j) b (f j) ∧ Below (u j) (f j) b := by
  have c : Consistent u f := by
    intro j k r l m i x y z w
    cases h j k ⟨r,l,m⟩
    exact (f _).single _ _ _ _ z w
  have s : Supported u f := by
    intro p
    by_cases e : ∃ j, Compatible p (u j)
    · obtain ⟨j,r,l,k⟩ := e
      obtain ⟨t,b,w,d,o⟩ := (f j).small r
      refine ⟨t,b.trans l,w,d,?_⟩
      intro i a v g
      cases h j i ⟨a,v.trans (b.trans k),g⟩
      exact o a v
    exact ⟨p,le_rfl,∅,countable_empty,fun j q l k => (e ⟨j,q,l,k⟩).elim⟩
  refine ⟨_,fun j => ⟨merge_extends c s j,?_⟩⟩
  intro q k i x g
  apply Value.regular
  intro t l
  obtain ⟨r,a,b,z,v⟩ := g t l
  cases h j b ⟨r,a.trans (l.trans k),z⟩
  exact ⟨r,a,v⟩

def block (P I X : Type) [Preorder P] : Block P (Label P I X) where
  order := order P I X
  top := blank P I X
  high _ _ := ⟨le_rfl,fun _ _ _ _ h => False.elim h⟩
  base l := l.1
  same h _ := ⟨h,fun _ _ _ _ g => g⟩
  restrict h := ⟨le_rfl,h.2⟩
  regular := by
    intro p f g d
    refine ⟨le_rfl,?_⟩
    intro q l i x a
    apply Value.regular
    intro t k
    obtain ⟨r,j,b⟩ := d t (k.trans l)
    exact ⟨r,j,b.2 _ le_rfl i x (Value.down _ (j.trans k) a)⟩
  choose := by
    intro T v h g
    obtain ⟨b,k⟩ := mix v h g
    exact ⟨b,fun t => ⟨⟨le_rfl,(k t).1⟩,⟨le_rfl,(k t).2⟩⟩⟩

theorem support (tr : Neutral.Local.Traces P) (f : ℕ → Label P I X) (p : P) :
    Supported (fun _ => p) f := by
  let D (n) := {q | ∃ s : Set I, s.Countable ∧ Covers (f n).bit q s}
  have ds (n q) : ∃ r ≤ q, r ∈ D n := (f n).small q
  have key (n q) : ∃ s : Set I, s.Countable ∧ (q ∈ D n → Covers (f n).bit q s) := by
    by_cases h : q ∈ D n
    · obtain ⟨s,c,v⟩ := h
      exact ⟨s,c,fun _ => v⟩
    exact ⟨∅,countable_empty,fun z => (h z).elim⟩
  choose s c h using key
  intro t
  obtain ⟨q,l,U,b,w⟩ := tr ℕ inferInstance D ds t
  refine ⟨q,l,⋃ n, ⋃ d ∈ U, s n d,countable_iUnion fun n => b.biUnion (fun d _ => c n d),?_⟩
  intro n r k _ i x e
  obtain ⟨d,o,g,v,j,y⟩ := w n r k
  exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨d,o,h n d g v y i x (Value.down _ j e)⟩⟩

theorem closed (tr : Neutral.Local.Traces P) : (block P I X).Closed := by
  intro p g h
  let _ := order P I X
  have dec : Antitone (fun n => (p,g n)) := antitone_nat_of_succ_le h
  have c : Consistent (fun _ => p) g := by
    intro j k r l _ i x y a b
    rcases le_total j k with d|d
    · exact (g k).single r i x y ((dec d).2 r l i x a) b
    exact (g j).single r i x y a ((dec d).2 r l i y b)
  exact ⟨_,fun n => ⟨le_rfl,merge_extends c (support tr g p) n⟩⟩

theorem good (tr : Neutral.Local.Traces P) : (block P I X).Good := (closed tr).good

def put (g : Label P I X) (i : I) (x : X) : Label P I X where
  bit j y := if j = i then Value.const P (x = y) else g.bit j y
  single := by
    intro p j y z a b
    by_cases h : j = i
    · rw [ite_eq_left h] at a b
      exact (show x = y from a).symm.trans b
    rw [ite_eq_right h] at a b
    exact g.single _ _ _ _ a b
  small := by
    intro p
    obtain ⟨q,l,s,c,d⟩ := g.small p
    refine ⟨q,l,insert i s,c.insert _,?_⟩
    intro r h j z k
    by_cases u : j = i
    · exact .inl u
    simp only [ite_eq_right u] at k
    exact .inr (d r h j z k)

theorem surjects [Uncountable I] [Nonempty X] :
    @Moore.Iteration.Surjects _ (block P I X).order I X := by
  let _ := (block P I X).order
  refine Moore.Iteration.from_partial (Classical.arbitrary X)
    (fun i x p => (p.2.bit i x).atCond p.1) ?_ ?_ ?_
  · exact fun i x _ _ l k => l.2 _ le_rfl i x (Value.down _ l.1 k)
  · exact fun i x y p => p.2.single p.1 i x y
  intro p x
  obtain ⟨q,l,s,c,d⟩ := p.2.small p.1
  obtain ⟨i,_,u⟩ := not_subset.mp fun e => not_countable_univ (c.mono e)
  refine ⟨(q,put p.2 i x),⟨l,?_⟩,i,?_⟩
  · intro r j a b e
    have m : a ≠ i := fun z => u (z ▸ d r j a b e)
    change ((put p.2 i x).bit a b).atCond r
    simp only [put,ite_eq_right m]
    exact e
  change ((put p.2 i x).bit i x).atCond q
  simp only [put,ite_true]
  exact trivial

end Drop

end
end PaperII.HighPath
