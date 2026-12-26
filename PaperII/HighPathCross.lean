import PaperII.HighPathWidth

/-!
# A finite cross-pair argument without an internal ultrafilter

For a pair of slots, call a left node popular if uncountably many
right nodes extend it. Either very few left nodes are popular,
or there are two incompatible popular nodes. In the second case
thin on both sides to avoid this pair altogether. In the first,
choose a left tuple via induction and then discard its few extensions.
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

variable {A : Family P X} {B : Family P Y} {f : X → Node} {g : Y → Node}

def Far (T : Input P) (p : P) (x y : Node) :=
  ∀ q ≤ p, ¬Rel T q x y

theorem Far.lower (h : Far T p x y) (l : q ≤ p) : Far T q x y :=
  fun _ j => h _ (j.trans l)

theorem avoid_lower (t : Traces P) (v : TreeLaw T) (b : Large B p) (d : Down B)
    (r : Rare B p g) (x : Node) :
    ∃ q ≤ p, Large (fun t y => B t y ∧ Far T t (g y) x) q := by
  apply b.cut (B := fun q y => Rel T q (g y) x) d
  intro a
  have e := a.image t (by
    intro q u y l z
    exact ⟨d l z.1,z.2.down l⟩)
      (r.mono le_rfl (fun _ _ z => z.1))
  exact e.no_height t
    (fun _ _ _ l ⟨y,z,u⟩ => ⟨y,⟨d l z.1,z.2.down l⟩,u⟩) x.1
    (by rintro q _ _ ⟨y,z,rfl⟩; exact v.mono z.2)
    (by rintro q _ _ _ ⟨y,z,rfl⟩ ⟨w,u,rfl⟩ k; exact v.unique z.2 u.2 k)

theorem split (t : Traces P) (v : TreeLaw T) (l : Complete T W)
    (a : Large A p) (d : Down A) (r : Rare A p f)
    (s : ∀ q ≤ p, ∀ x, A q x → Survives T W q (f x)) :
    ∃ q ≤ p, ∃ x y, A q x ∧ A q y ∧ Far T q (f x) (f y) ∧ Far T q (f y) (f x) := by
  by_contra! bad
  apply (a.image t d r).no_chain t
    (fun _ _ _ l ⟨x,e,u⟩ => ⟨x,d l e,u⟩) v l
    (by rintro q k _ ⟨x,e,rfl⟩; exact s q k x e)
  rintro q k _ _ ⟨x,e,rfl⟩ ⟨y,w,rfl⟩ m
  by_contra no
  have h : ¬∀ u ≤ q, ∃ j ≤ u, Rel T j (f x) (f y) :=
    fun b => no ((T _).regular b)
  push Not at h
  obtain ⟨u,j,z⟩ := h
  apply bad u (j.trans k) x y (d j e) (d j w) z
  intro t b g
  exact z t b (v.compare (v.refl (v.dom g).2) g m)

def Popular (T : Input P) (B : Family P Y) (g : Y → Node) (p : P) (z : Node) :=
  Large (fun q y => B q y ∧ Rel T q z (g y)) p

theorem Popular.lower (u : Popular T B g p x) (l : q ≤ p) : Popular T B g q x :=
  Large.lower u l

theorem separate (t : Traces P) (v : TreeLaw T)
    (a : Large A p) (d : Down A) (r : Rare A p f) (e : Down B)
    (u : Popular T B g p x) (w : Popular T B g p y)
    (i : Far T p x y) (j : Far T p y x) :
    ∃ q ≤ p, ∃ A' : Family P X, ∃ B' : Family P Y, Large A' q ∧ Large B' q ∧
      Down A' ∧ Down B' ∧ (∀ s x, A' s x → A s x) ∧ (∀ s y, B' s y → B s y) ∧
      ∀ s ≤ q, ∀ x y, A' s x → B' s y → Far T s (f x) (g y) := by
  have pick : ∃ q ≤ p, ∃ z, Popular T B g q z ∧
      Large (fun q u => A q u ∧ Far T q z (f u)) q := by
    by_cases k : Large (fun q u => A q u ∧ Rel T q x (f u)) p
    · refine ⟨p,le_rfl,y,w,k.mono ?_⟩
      intro q l b h
      refine ⟨h.1,?_⟩
      intro s m o
      rcases le_total x.1 y.1 with n|n
      · exact i s (m.trans l) (v.compare (h.2.down m) o n)
      exact j s (m.trans l) (v.compare o (h.2.down m) n)
    obtain ⟨q,k,h⟩ := a.cut (B := fun q u => Rel T q x (f u)) d k
    exact ⟨q,k,x,u.lower k,h⟩
  obtain ⟨q,k,z,b,o⟩ := pick
  let D : Family P X := fun q u => A q u ∧ Far T q z (f u)
  have hd : Down D := fun _ _ _ l h => ⟨d l h.1,h.2.lower l⟩
  obtain ⟨s,n,c⟩ := avoid_lower t v o hd (r.mono k (fun _ _ z => z.1)) z
  refine ⟨s,n.trans k,_,_,c,b.lower n,
    fun _ _ _ l h => ⟨hd l h.1,h.2.lower l⟩,fun _ _ _ l h => ⟨e l h.1,h.2.down l⟩,
    fun _ _ h => h.1.1, fun _ _ h => h.1,?_⟩
  intro r _ x y a b w l e
  rcases le_total (f x).1 z.1 with g|g
  · exact a.2 w l (v.compare e (b.2.down l) g)
  exact a.1.2 w l (v.compare (b.2.down l) e g)

def Forbids (T : Input P) (J : Finset ((X → Node) × (Y → Node))) (p : P) (x : X) (y : Y) :=
  ∀ j ∈ J, Far T p (j.1 x) (j.2 y)

theorem Forbids.lower {J : Finset ((X → Node) × (Y → Node))} {u : X} {z : Y}
    (h : Forbids T J p u z) (l : q ≤ p) : Forbids T J q u z :=
  fun j a => (h j a).lower l

theorem avoid (t : Traces P) (v : TreeLaw T) (l : Complete T W)
    (J : Finset ((X → Node) × (Y → Node)))
    (a : Large A p) (d : Down A) (b : Large B p) (e : Down B)
    (r : ∀ j ∈ J, Rare A p j.1)
    (s : ∀ j ∈ J, ∀ q ≤ p, ∀ x, A q x → Survives T W q (j.1 x)) :
    ∃ q ≤ p, ∃ x, A q x ∧ Large (fun r y => B r y ∧ Forbids T J r x y) q := by
  induction J using Finset.induction_on generalizing A B p with
  | empty =>
    obtain ⟨q,k,x,h,_⟩ := a p le_rfl ∅ countable_empty
    exact ⟨q,k,x,h,(b.lower k).mono fun _ _ _ h => ⟨h,by simp [Forbids]⟩⟩
  | @insert j J _ ih =>
    let C : Family P X := fun q u => A q u ∧ Popular T B j.2 q (j.1 u)
    have c : Down C := fun _ _ _ l h => ⟨d l h.1,h.2.lower l⟩
    have one := r j (Finset.mem_insert_self j J)
    have ac := s j (Finset.mem_insert_self j J)
    by_cases h : Large C p
    · obtain ⟨q,k,x,y,m,n,u,o⟩ := split t v l h c
        (one.mono le_rfl fun _ _ z => z.1) (fun _ l _ z => ac _ l _ z.1)
      obtain ⟨w,g,A',B',a',b',d',e',i,j',k'⟩ := separate t v (a.lower k) d
        (one.mono k (fun _ _ z => z)) e m.2 n.2 u o
      obtain ⟨z,zz,x,u,f⟩ := ih a' d' b' e'
        (fun y yy => (r y (Finset.mem_insert_of_mem yy)).mono (g.trans k) i)
        (fun y yy _ l x h => s y (Finset.mem_insert_of_mem yy) _ (l.trans (g.trans k)) x (i _ _ h))
      refine ⟨z,zz.trans (g.trans k),x,i _ _ u,f.mono ?_⟩
      intro w b y h
      refine ⟨j' _ _ h.1,?_⟩
      intro m l
      rcases Finset.mem_insert.mp l with eq|n
      · rw [eq]
        exact k' _ (b.trans zz) _ _ (d' b u) h.1
      exact h.2 _ n
    obtain ⟨q,k,w⟩ := a.cut (B := fun q u => Popular T B j.2 q (j.1 u)) d h
    have down : Down (fun q u => A q u ∧ ∀ z ≤ q, ¬ Popular T B j.2 z (j.1 u)) :=
      fun _ _ _ l h => ⟨d l h.1,fun _ k => h.2 _ (k.trans l)⟩
    obtain ⟨z,o,x,m,f⟩ := ih w down (b.lower k) e
      (fun y yy => (r y (Finset.mem_insert_of_mem yy)).mono k (fun _ _ h => h.1))
      (fun y yy _ l x h => s y (Finset.mem_insert_of_mem yy) _ (l.trans k) x h.1)
    have dn : Down (fun r y => B r y ∧ Forbids T J r x y) :=
      fun _ _ _ l h => ⟨e l h.1,h.2.lower l⟩
    obtain ⟨u,b',g⟩ := f.cut (B := fun q y => Rel T q (j.1 x) (j.2 y)) dn
      (fun h => m.2 z le_rfl (h.mono fun _ _ _ w => ⟨w.1.1,w.2⟩))
    refine ⟨u,b'.trans (o.trans k),x,d b' m.1,g.mono ?_⟩
    intro v _ y h
    refine ⟨h.1.1,?_⟩
    intro m l
    rcases Finset.mem_insert.mp l with eq|n
    · rw [eq]
      exact h.2
    exact h.1.2 _ n

end Forest

end
end PaperII.HighPath
