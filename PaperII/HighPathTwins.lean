import PaperII.HighPathCross

/-!
# Two compatible members of any uncountable name for a coloring family

Fix repeated slots by induction. For all remaining slots use the
cross-pair argument in the forward direction. It leaves a large
choice of right tuples, so we can avoid the finitely many countable
sets of predecessors in the reverse direction.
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

variable {A : Family P X} {n : ℕ}

theorem avoid_many (t : Traces P) (v : TreeLaw T)
    (J : Finset ((X → Node) × Node)) (a : Large A p) (d : Down A)
    (r : ∀ j ∈ J, Rare A p j.1) :
    ∃ q ≤ p, Large (fun r x => A r x ∧ ∀ j ∈ J, Far T r (j.1 x) j.2) q := by
  induction J using Finset.induction_on generalizing p with
  | empty => exact ⟨p,le_rfl,a.mono fun _ _ _ h => ⟨h,by simp⟩⟩
  | @insert j J _ ih =>
    obtain ⟨q,k,h⟩ := ih a (fun i e => r i (Finset.mem_insert_of_mem e))
    obtain ⟨u,l,b⟩ := avoid_lower t v h
      (fun _ _ _ z m => ⟨d z m.1,fun i e => (m.2 i e).lower z⟩)
      ((r j (Finset.mem_insert_self _ _)).mono k (fun _ _ h => h.1)) j.2
    refine ⟨u,l.trans k,b.mono ?_⟩
    intro r _ x h
    refine ⟨h.1.1,?_⟩
    intro i e
    rcases Finset.mem_insert.mp e with g|g
    · rw [g]
      exact h.2
    exact h.1.2 i g

def Legal (v : TreeLaw T) (W : Listing P) (p : P) (f g : Fin n → Label) :=
  ∀ i j, (residual v W).Legal p (f i) (g j)

theorem twins_rare (t : Traces P) (v : TreeLaw T) (l : Complete T W)
    (a : Large A p) (d : Down A) (f : X → Fin n → Label)
    (m : ∀ q ≤ p, ∀ x, A q x → Legal v W q (f x) (f x))
    (r : ∀ i, Rare A p (fun x => (f x i).1)) :
    ∃ q ≤ p, ∃ x y, x ≠ y ∧ A q x ∧ A q y ∧ Legal v W q (f x) (f y) := by
  let g (i : Fin n) (x : X) := (f x i).1
  let J := Finset.univ.image fun i : Fin n × Fin n => (g i.1,g i.2)
  have k (u) (j : u ∈ J) : Rare A p u.1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp j
    exact r i.1
  have z (u) (j : u ∈ J) (q) (l : q ≤ p) (x) (e : A q x) : Survives T W q (u.1 x) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp j
    exact (m q l x e i.1 i.1).1
  obtain ⟨q,b,x,c,h⟩ := avoid t v l J a d a d k z
  let E := Finset.univ.image fun i : Fin n × Fin n => (g i.2,g i.1 x)
  have j (u) (iu : u ∈ E) : Rare (fun r y => A r y ∧ Forbids T J r x y) q u.1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp iu
    exact (r i.2).mono b (fun _ _ w => w.1)
  obtain ⟨r,jr,w⟩ := avoid_many t v E h
    (fun _ _ _ z m => ⟨d z m.1,m.2.lower z⟩) j
  obtain ⟨s,o,y,⟨⟨u,k⟩,z⟩,ne⟩ := w r le_rfl {x} (countable_singleton _)
  have sp := o.trans (jr.trans b)
  have ex := d (o.trans jr) c
  refine ⟨s,sp,x,y,fun e => ne e.symm,ex,u,?_⟩
  intro i j
  have ij : Far T s (g i x) (g j y) :=
    k _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
  have ji : Far T s (g j y) (g i x) :=
    z _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
  have ax : Survives T W s (g i x) := (m s sp x ex i i).1
  refine ⟨ax,(m s sp y u j j).1,?_⟩
  rintro q l (⟨e,_⟩|⟨_,_,a|a⟩)
  · apply ij q l
    change g i x = g j y at e
    rw [← e]
    exact v.refl (ax.1.down l)
  · exact ij q l a
  exact ji q l a

theorem twins (t : Traces P) (v : TreeLaw T) (l : Complete T W)
    (a : Large A p) (d : Down A) (f : X → Fin n → Label)
    (m : ∀ q ≤ p, ∀ x, A q x → Legal v W q (f x) (f x)) :
    ∃ q ≤ p, ∃ x y, x ≠ y ∧ A q x ∧ A q y ∧ Legal v W q (f x) (f y) := by
  induction n generalizing A p with
  | zero => exact twins_rare t v l a d f m (fun i => Fin.elim0 i)
  | succ n ih =>
    by_cases e : ∀ i, Rare A p (fun x => (f x i).1)
    · exact twins_rare t v l a d f m e
    unfold Rare at e
    push Not at e
    obtain ⟨i,q,k,z,b⟩ := e
    let B (c : ℕ) : Family P X := fun r x => A r x ∧ f x i = (z,c)
    have db (c) : Down (B c) := fun _ _ _ l e => ⟨d l e.1,e.2⟩
    obtain ⟨r,j,c,w⟩ := b.part t db fun u _ x h =>
      ⟨u,le_rfl,(f x i).2,h.1,Prod.ext h.2 rfl⟩
    obtain ⟨s,o,x,y,ne,u,g,h⟩ := ih w (db c) (fun x j => f x (i.succAbove j))
      (fun q l x e a b => m q (l.trans (j.trans k)) _ e.1 _ _)
    have sp := o.trans (j.trans k)
    have eq := u.2.trans g.2.symm
    refine ⟨s,sp,x,y,ne,u.1,g.1,?_⟩
    intro j k
    by_cases a : j = i
    · rw [a,eq]
      exact m s sp _ g.1 _ _
    by_cases b : k = i
    · rw [b,← eq]
      exact m s sp _ u.1 _ _
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq a
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b
    exact h j k

end Forest

end
end PaperII.HighPath
