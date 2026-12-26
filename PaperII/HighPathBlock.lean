import PaperII.HighPathRelative

/-!
# Finite products with prefix-dependent comparisons

A block keeps all labels available at every prefix. Its order records
the dependence of the comparison on the prefix. Unlike a dense list of
ordinal labels, the alphabet here contains full names. It is closed
under mixtures, including those supported on large antichains.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

structure Block (P X : Type) [Preorder P] where
  order : Preorder (P × X)
  top : X
  high : ∀ p x, order.le (p,x) (p,top)
  base : ∀ {u v}, order.le u v → u.1 ≤ v.1
  same : ∀ {p q}, p ≤ q → ∀ x, order.le (p,x) (q,x)
  restrict : ∀ {p q x y}, order.le (p,x) (q,y) → order.le (p,x) (p,y)
  regular : ∀ p x y, (∀ q ≤ p, ∃ r ≤ q, order.le (r,x) (r,y)) → order.le (p,x) (p,y)
  choose : ∀ (I : Type) (u : I → P), (∀ i j, Compatible (u i) (u j) → i = j) →
    ∀ f : I → X, ∃ x, ∀ i, order.le (u i,x) (u i,f i) ∧ order.le (u i,f i) (u i,x)

namespace Block
variable (A : Block P X)

theorem lower {p q s : P} {x y : X} (l : s ≤ p) (k : A.order.le (p,x) (q,y)) :
    A.order.le (s,x) (s,y) :=
  A.restrict (A.order.le_trans _ _ _ (A.same l _) k)

def projection : @Projection (P × X) P A.order inferInstance := by
  let _ := A.order
  exact ⟨Prod.fst,fun _ _ l => A.base l,fun x q l => ⟨(q,x.2),A.same l _,le_rfl⟩⟩

def comp (B : @Block (P × X) Y A.order) : Block P (X × Y) := by
  let _ := A.order
  let _ := B.order
  let h : P × X × Y → (P × X) × Y := fun p => ((p.1,p.2.1),p.2.2)
  exact {
    order := Preorder.lift h
    top := (A.top,B.top)
    high p x := B.order.le_trans _ _ _ (B.high (p,x.1) x.2) (B.same (A.high p x.1) _)
    base l := A.base (B.base l)
    same l x := B.same (A.same l x.1) x.2
    restrict := by
      intro p q x y l
      exact B.order.le_trans _ _ _ (B.restrict (show ((p,x.1),x.2) ≤ ((q,y.1),y.2) from l))
        (B.same (A.restrict (B.base l)) _)
    regular := by
      intro p x y d
      have u : (p,x.1) ≤ (p,y.1) := by
        apply A.regular
        intro q l
        obtain ⟨r,k,e⟩ := d _ l
        exact ⟨r,k,B.base e⟩
      suffices ((p,x.1),x.2) ≤ ((p,x.1),y.2) from B.order.le_trans _ _ _ this (B.same u y.2)
      apply B.regular
      intro q l
      obtain ⟨r,k,e⟩ := d _ (A.base l)
      have g := A.same k q.2
      exact ⟨(r,q.2),g,B.lower (A.restrict (le_trans g l)) e⟩
    choose := by
      intro I u j f
      obtain ⟨x,a⟩ := A.choose _ u j (fun i => (f i).1)
      have anti : ∀ i j, Compatible (u i,x) (u j,x) → i = j := by
        rintro i k ⟨r,l,b⟩
        exact j i k ⟨r.1,A.base l,A.base b⟩
      obtain ⟨y,b⟩ := B.choose _ _ anti (fun i => (f i).2)
      exact ⟨(x,y),fun i => ⟨B.order.le_trans _ _ _ (b i).1 (B.same (a i).1 _),
        B.order.le_trans _ _ _ (B.same (a i).2 _) (b i).2⟩⟩ }

def Good := Relative (inferInstance : Preorder P) A.order Prod.fst

theorem Good.comp {A : Block P X} {B : @Block (P × X) Y A.order}
    (a : A.Good) (b : @Good _ _ A.order B) : (A.comp B).Good := by
  let _ := A.order
  let _ := B.order
  apply (Relative.comp a b).transfer (η := fun p : P × X × Y => ((p.1,p.2.1),p.2.2))
  exact ⟨fun _ => rfl,fun _ _ => Iff.rfl,fun p => ⟨(p.1.1,p.1.2,p.2),rfl,le_rfl⟩⟩

theorem Good.proper {A : Block P X} (a : A.Good) (h : Moore.PhiTree.Proper P) :
    @Moore.PhiTree.Proper (P × X) A.order := Relative.proper a h

open Moore.Iteration (Surjects)
variable {I J : Type}

theorem across (B : @Block (P × X) Y A.order) :
    @Surjects _ A.order I J → @Surjects _ (A.comp B).order I J := by
  let _ := A.order
  let _ := (A.comp B).order
  apply carry_surj
  exact {
    proj p := (p.1,p.2.1)
    mono _ _ l := B.base l
    lift p q l := ⟨(q.1,q.2,p.2.2),B.same l _,le_rfl⟩ }

variable (s : Z → X) (b : Z) (h : s b = A.top)

def system (h : s b = A.top) : Mix.System P Z where
  le x y := {
    atCond p := A.order.le (p,s x) (p,s y)
    down l g := A.lower l g
    regular {_} g := A.regular _ _ _ g }
  top := b
  high _ _ := h.symm ▸ A.high _ _
  refl _ _ := A.order.le_refl _
  trans _ _ _ _ := A.order.le_trans _ _ _

def Reads (n : Mix.Name P Z) (x : X) :=
  ∀ p y, (n.val y).atCond p → A.order.le (p,x) (p,s y) ∧ A.order.le (p,s y) (p,x)

theorem read (n : Mix.Name P Z) : ∃ x, A.Reads s n x := by
  obtain ⟨T,sub,anti,maxi⟩ := antichain {p | ∃ y, (n.val y).atCond p}
  choose f hf using (show ∀ t : T, ∃ y, (n.val y).atCond t.val from fun t => sub t.property)
  have u (i j : T) (g : Compatible i.val j.val) : i = j :=
    Subtype.ext (Classical.byContradiction fun ne => anti i.property j.property ne g)
  obtain ⟨x,v⟩ := A.choose T Subtype.val u (s ∘ f)
  refine ⟨x,?_⟩
  intro p y e
  have both (q) (l : q ≤ p) : ∃ r ≤ q, A.order.le (r,x) (r,s y) ∧ A.order.le (r,s y) (r,x) := by
    obtain ⟨w,j,r,k,a⟩ := maxi q ⟨y,(n.val y).down l e⟩
    let t : T := ⟨w,j⟩
    have z := n.single r y (f t) ((n.val y).down (k.trans l) e) (Value.down _ a (hf t))
    rw [z]
    exact ⟨r,k,A.lower a (v t).1,A.lower a (v t).2⟩
  exact ⟨A.regular _ _ _ (fun q l => by
    obtain ⟨r,k,d,_⟩ := both q l; exact ⟨r,k,d⟩),A.regular _ _ _ (fun q l => by
    obtain ⟨r,k,_,d⟩ := both q l; exact ⟨r,k,d⟩)⟩

theorem presentation {E : Type} (onto : Function.Surjective s)
    (c : Mix.Coding (A.system s b h) E) :
    ∃ f : Option E → X,
      Reindex A.order Prod.fst c.order Prod.fst (fun p => (p.1,f p.2)) ∧
      ∀ a, A.Reads s (c.name a) (f a) := by
  choose f hf using fun a => A.read s (c.name a)
  refine ⟨f,⟨fun _ => rfl,?_,?_⟩,hf⟩
  · rintro ⟨p,a⟩ ⟨q,d⟩
    change c.order.le (p,a) (q,d) ↔ A.order.le (p,f a) (q,f d)
    constructor
    · intro l
      refine A.order.le_trans _ _ _ (A.regular p (f a) (f d) ?_) (A.same l.1 _)
      intro t k
      obtain ⟨u,w,x,g⟩ := (c.name a).total t
      obtain ⟨r,j,y,e⟩ := (c.name d).total u
      have g' := Value.down _ j g
      exact ⟨r,j.trans w,A.order.le_trans _ _ _ (hf a r x g').1
        (A.order.le_trans _ _ _ (l.2 r (j.trans (w.trans k)) x y g' e) (hf d r y e).2)⟩
    intro l
    refine ⟨A.base l,?_⟩
    intro t k x y g e
    exact A.order.le_trans _ _ _ (hf a t x g).2
      (A.order.le_trans _ _ _ (A.lower k l) (hf d t y e).1)
  rintro ⟨p,x⟩
  obtain ⟨y,rfl⟩ := onto x
  obtain ⟨a,e⟩ := c.full (.pure y)
  exact ⟨(p,a),rfl,(hf a p y (by rw [e]; exact rfl)).1⟩

theorem properLetter {θ : K} {i : Stage θ} {O : Preorder (Weak.P i)}
    {F : @Block _ X O} (g : @Good _ _ O F) (s : Index (Weak.cap i) → X) (b)
    (h : s b = F.top) (onto : Function.Surjective s) :
    HighPath.properLetter i O (@system _ _ _ O F s b h) := by
  let _ := O
  intro c
  obtain ⟨_,k,_⟩ := F.presentation s b h onto c
  exact lift_iff.mpr (Relative.transfer g k)

def bit (v : @Value (P × X) A.order) (x : X) : Value P := by
  let _ := A.order
  exact {
    atCond p := v.atCond (p,x)
    down l m := v.down (A.same l _) m
    regular := by
      intro p d
      apply v.regular
      rintro ⟨q,y⟩ l
      obtain ⟨r,k,g⟩ := d _ (A.base l)
      exact ⟨(r,y),A.same k _,v.down (A.lower k l) g⟩ }

theorem assignment (onto : Function.Surjective s) (u : @Surjects _ A.order I J) :
    Nonempty (Mix.Assignment (A.system s b h) I J) := by
  let _ := A.order
  obtain ⟨f,g⟩ := u
  refine ⟨⟨fun x i y => A.bit (f i y) (s x),?_,?_,?_⟩⟩
  · exact fun _ i y z _ l k => (g _).2.1 i y z l k
  · exact fun _ _ i y _ l k => (f i y).down l k
  intro x y p
  obtain ⟨⟨q,v⟩,l,i,k⟩ := (Value.some_at ..).mp ((g (p,s x)).2.2 y) _ le_rfl
  obtain ⟨z,rfl⟩ := onto v
  exact ⟨q,A.base l,z,i,A.restrict l,k⟩

end Block

end
end PaperII.HighPath
