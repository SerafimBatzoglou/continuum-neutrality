import PaperII.HighPathSingle

/-!
# Uncountable named families over proper prefixes

A family is large on a cone if on every subcone its possible
indices escape each ground countable set. Countable traces give
the countable union property for the complementary notion.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Forest
open Moore Moore.Branches Moore.PhiTree
open Neutral.Local (Traces)
variable {p q r : P} {T : Input P} {W : Listing P} {x y z : Node}

abbrev Family (P X : Type) := P → X → Prop

def Down (A : Family P X) := ∀ ⦃p q x⦄, q ≤ p → A p x → A q x
def Large (A : Family P X) (p : P) :=
  ∀ q ≤ p, ∀ s : Set X, s.Countable → ∃ r ≤ q, ∃ x, A r x ∧ x ∉ s

def Rare (A : Family P X) (p : P) (f : X → Y) :=
  ∀ q ≤ p, ∀ y, ¬ Large (fun r x => A r x ∧ f x = y) q

variable {A B : Family P X} {f : X → Y}

theorem Large.lower (h : Large A p) (l : q ≤ p) : Large A q :=
  fun _ k => h _ (k.trans l)

theorem Large.mono (h : Large A p) (e : ∀ q ≤ p, ∀ x, A q x → B q x) : Large B p := by
  intro q l s t
  obtain ⟨r,k,x,d,n⟩ := h q l s t
  exact ⟨r,k,x,e _ (k.trans l) _ d,n⟩

theorem Rare.mono (h : Rare A p f) (l : q ≤ p) (e : ∀ r x, B r x → A r x) : Rare B q f :=
  fun r k y u => h r (k.trans l) y (u.mono fun t _ x a => ⟨e t x a.1,a.2⟩)

theorem bounded (h : ¬Large A p) :
    ∃ q ≤ p, ∃ s : Set X, s.Countable ∧ ∀ r ≤ q, ∀ x, A r x → x ∈ s := by
  unfold Large at h
  push Not at h
  exact h

theorem combine {J : Type} [Countable J] (t : Traces P) {B : J → Family P X}
    (d : ∀ i, Down (B i)) (h : ∀ i, ∀ q ≤ p, ¬ Large (B i) q) :
    ∃ q ≤ p, ∃ s : Set X, s.Countable ∧ ∀ r ≤ q, ∀ i x, B i r x → x ∈ s := by
  let D (i : J) := {q | ¬Compatible q p ∨ ∃ s : Set X, s.Countable ∧
    ∀ r ≤ q, ∀ x, B i r x → x ∈ s}
  have dense (i) (q) : ∃ r ≤ q, r ∈ D i := by
    by_cases m : Compatible q p
    · obtain ⟨k,a,b⟩ := m
      obtain ⟨r,l,e⟩ := bounded (h i k b)
      exact ⟨r,l.trans a,.inr e⟩
    exact ⟨q,le_rfl,.inl m⟩
  obtain ⟨q,l,u,c,e⟩ := t J inferInstance D dense p
  have get (i : J) (a : u) : ∃ s : Set X, s.Countable ∧ (a.val ∈ D i →
      Compatible a.val p → ∀ r ≤ a.val, ∀ x, B i r x → x ∈ s) := by
    by_cases k : a.val ∈ D i ∧ Compatible a.val p
    · obtain ⟨s,h,g⟩ := k.1.resolve_left (not_not.mpr k.2)
      exact ⟨s,h,fun _ _ => g⟩
    exact ⟨∅,countable_empty,fun m n => (k ⟨m,n⟩).elim⟩
  choose s g using get
  have : Countable u := c.to_subtype
  refine ⟨q,l,⋃ i, ⋃ a, s i a,countable_iUnion fun i => countable_iUnion (fun a =>
    (g i a).1),?_⟩
  intro r k i x a
  obtain ⟨v,m,n,w,j,o⟩ := e i r k
  exact mem_iUnion₂.mpr ⟨i,⟨v,m⟩,(g i ⟨v,m⟩).2 n ⟨w,o,j.trans (k.trans l)⟩ w o x (d i j a)⟩

theorem Large.part {J : Type} [Countable J] (h : Large A p) (t : Traces P)
    {B : J → Family P X} (d : ∀ i, Down (B i))
    (covers : ∀ q ≤ p, ∀ x, A q x → ∃ r ≤ q, ∃ i, B i r x) :
    ∃ q ≤ p, ∃ i, Large (B i) q := by
  by_contra! bad
  obtain ⟨q,l,s,c,g⟩ := combine t d (fun i q k => bad q k i)
  obtain ⟨r,k,x,a,n⟩ := h q l s c
  obtain ⟨w,j,i,e⟩ := covers r (k.trans l) x a
  exact n (g w (j.trans k) i x e)

theorem Large.image (h : Large A p) (t : Traces P) (d : Down A) (r : Rare A p f) :
    Large (fun q y => ∃ x, A q x ∧ f x = y) p := by
  intro q l s c
  have : Countable s := c.to_subtype
  let B (y : s) : Family P X := fun p x => A p x ∧ f x = y.val
  have m (y) : Down (B y) := fun _ _ _ e u => ⟨d e u.1,u.2⟩
  obtain ⟨v,j,z,w,g⟩ := combine t m (fun i p k => r p (k.trans l) i) (p := q)
  obtain ⟨a,k,x,e,n⟩ := h v (j.trans l) z w
  exact ⟨a,k.trans j,_,⟨x,e,rfl⟩,fun b => n (g a k ⟨_,b⟩ x ⟨e,rfl⟩)⟩


theorem Large.no_small {J : Type} [Countable J] (h : Large A p) (t : Traces P)
    (d : Down A) (g : X → J) (m : ∀ q ≤ p, ∀ x y, A q x → A q y → g x = g y → x = y) :
    False := by
  let B (i : J) : Family P X := fun p x => A p x ∧ g x = i
  have k (i) : Down (B i) := fun _ _ _ l b => ⟨d l b.1,b.2⟩
  obtain ⟨q,l,i,u⟩ := h.part t k (fun q _ x a => ⟨q,le_rfl,_,a,rfl⟩)
  obtain ⟨r,j,x,e,_⟩ := u q le_rfl ∅ countable_empty
  obtain ⟨s,v,y,a,n⟩ := u r j {x} (countable_singleton _)
  exact n (m s (v.trans (j.trans l)) y x a.1 (d v e.1) (a.2.trans e.2.symm))

theorem Large.no_height {A : Family P Node} (h : Large A p) (t : Traces P)
    (d : Down A) (i : Level) (z : ∀ q ≤ p, ∀ x, A q x → x.1 ≤ i)
    (m : ∀ q ≤ p, ∀ x y, A q x → A q y → x.1 = y.1 → x = y) : False := by
  have : Countable (Iic i) := (segment_countable i).to_subtype
  let g (x : Node) : Iic i := if a : x.1 ≤ i then ⟨x.1,a⟩ else ⟨i,le_refl i⟩
  apply h.no_small t d g
  intro q l x y a b k
  simp only [g,dite_eq_left (z q l x a),dite_eq_left (z q l y b)] at k
  exact m q l x y a b (congrArg Subtype.val k)

theorem Large.cut (h : Large A p) (d : Down A)
    (z : ¬ Large (fun q x => A q x ∧ B q x) p) :
    ∃ q ≤ p, Large (fun r x => A r x ∧ ∀ t ≤ r, ¬ B t x) q := by
  obtain ⟨q,l,s,c,g⟩ := bounded z
  refine ⟨q,l,?_⟩
  intro r k u m
  obtain ⟨a,j,x,e,n⟩ := h r (k.trans l) (s ∪ u) (c.union m)
  exact ⟨a,j,x,⟨e,fun y v b => n (.inl (g y (v.trans (j.trans k)) x ⟨d v e,b⟩))⟩,
    fun j => n (.inr j)⟩

theorem Large.no_chain {A : Family P Node} (h : Large A p) (t : Traces P)
    (d : Down A) (tree : TreeLaw T) (list : Complete T W)
    (active : ∀ q ≤ p, ∀ x, A q x → Survives T W q x)
    (line : ∀ q ≤ p, ∀ x y, A q x → A q y → x.1 ≤ y.1 → Rel T q x y) : False := by
  have high (q : P) (l : q ≤ p) (i : Level) : ∃ r ≤ q, ∃ x, A r x ∧ i < x.1 := by
    by_contra! bad
    apply (h.lower l).no_height t d i bad
    intro r b x y a c e
    exact tree.unique (line r (b.trans l) _ _ a c e.le)
      (tree.refl (active _ (b.trans l) y c).1) e
  let D : Decision P := fun q x => ∃ z, A q z ∧ Rel T q x z
  have path : Path T p D := by
    constructor
    · rintro q r x _ l ⟨z,m,hz⟩
      exact ⟨z,d l m,hz.down l⟩
    · intro q l i
      obtain ⟨r,u,z,k,m⟩ := high q l i
      obtain ⟨s,v,x,ex,hx⟩ := tree.pred (active _ (u.trans l) _ k).1 i m.le
      exact ⟨s,v.trans u,x,ex,z,d v k,hx⟩
    · rintro q x _ ⟨z,_,hz⟩
      exact (tree.dom hz).1
    · rintro q x y l ⟨z,m,hz⟩ ⟨w,n,hw⟩ le
      rcases le_total z.1 w.1 with a|a
      · exact tree.compare (tree.trans hz (line q l _ _ m n a)) hw le
      exact tree.compare hz (tree.trans hw (line q l _ _ n m a)) le
  obtain ⟨q,l,i,e⟩ := list.cover p D path
  obtain ⟨r,u,x,m,hi⟩ := high q l i
  have survive := active r (u.trans l) x m
  exact survive.2 i hi r le_rfl (e r u x ⟨x,m,tree.refl survive.1⟩)

end Forest

end
end PaperII.HighPath
