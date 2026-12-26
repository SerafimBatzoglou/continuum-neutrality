import PaperII.HighPathTwins
import PaperII.HighPathConditional

/-!
# The finite coloring block over a proper prefix

Labels are finite graphs. A graph which is invalid at a particular
generic is read there as the weakest condition. This convention lets
the alphabet consist entirely of ground labels.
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

open Mix (Name)
abbrev Piece := Finset Label
variable {F E D : Piece}

def Sound (v : TreeLaw T) (W : Listing P) (p : P) (F : Piece) :=
  ∀ x ∈ F, ∀ y ∈ F, (residual v W).Legal p x y

variable {v : TreeLaw T}

theorem Sound.down (a : Sound v W p F) (l : q ≤ p) : Sound v W q F :=
  fun _ i _ j => legal_down l (a _ i _ j)

theorem Sound.merge (a : Sound v W p F) (b : Sound v W p E)
    (k : ∀ x ∈ F, ∀ y ∈ E, (residual v W).Legal p x y) : Sound v W p (F ∪ E) := by
  intro x i y j
  rcases Finset.mem_union.mp i with i|i <;> rcases Finset.mem_union.mp j with j|j
  · exact a x i y j
  · exact k x i y j
  · exact legal_symm (k y j x i)
  exact b x i y j

def Strong (v : TreeLaw T) (W : Listing P) (p : P) (F E : Piece) :=
  ∀ q ≤ p, Sound v W q E → E.Nonempty → E ⊆ F ∧ Sound v W q F

theorem live (a : Sound v W p F) {x} (i : x ∈ F) : Survives T W p x.1 := (a x i x i).1

theorem survives_regular (list : Complete T W) (u : ∀ q ≤ p, ∃ r ≤ q, Survives T W r x) :
    Survives T W p x := by
  refine ⟨Value.regular _ ?_,?_⟩
  · intro q l
    obtain ⟨r,k,z⟩ := u q l
    exact ⟨r,k,z.1⟩
  intro i j q l a
  obtain ⟨r,k,z⟩ := u q l
  exact z.2 i j r le_rfl ((list.entry i q x a).down le_rfl k a)

theorem regular {v : TreeLaw T} (list : Complete T W)
    (u : ∀ q ≤ p, ∃ r ≤ q, Sound v W r F) : Sound v W p F := by
  have a (x) (i : x ∈ F) : Survives T W p x.1 := by
    apply survives_regular list
    intro q l
    obtain ⟨r,k,h⟩ := u q l
    exact ⟨r,k,live h i⟩
  intro x i y j
  refine ⟨a x i,a y j,?_⟩
  rintro q l (⟨e,n⟩|⟨d,m,b|b⟩)
  · obtain ⟨r,k,h⟩ := u q l
    exact (h x i y j).2.2 r le_rfl (.inl ⟨e,n⟩)
  · obtain ⟨r,k,h⟩ := u q l
    exact (h x i y j).2.2 r le_rfl (.inr ⟨d,m,.inl (Rel.down b k)⟩)
  obtain ⟨r,k,h⟩ := u q l
  exact (h x i y j).2.2 r le_rfl (.inr ⟨d,m,.inr (Rel.down b k)⟩)

def palette (v : TreeLaw T) (l : Complete T W) : Mix.System P Piece where
  le F E := {
    atCond p := Strong v W p F E
    down k a q j := a q (j.trans k)
    regular := by
      intro p d q k s e
      obtain ⟨r,b,h⟩ := d q k
      refine ⟨(h _ le_rfl (s.down b) e).1,regular l ?_⟩
      intro r m
      obtain ⟨u,b,h⟩ := d r (m.trans k)
      exact ⟨u,b,(h _ le_rfl (s.down (b.trans m)) e).2⟩ }
  top := ∅
  high _ _ _ _ _ e := (Finset.not_nonempty_empty e).elim
  refl _ _ _ _ h _ := ⟨Finset.Subset.refl _,h⟩
  trans _ _ _ _ a b q k s e := by
    obtain ⟨i,t⟩ := b q k s e
    obtain ⟨j,h⟩ := a q k t (e.mono i)
    exact ⟨i.trans j,h⟩

variable {list : Complete T W}

theorem subset (l : Complete T W) (a : Sound v W p F) (h : E ⊆ F) :
    ((palette v l).le F E).atCond p :=
  fun _ k _ _ => ⟨h,a.down k⟩

theorem cc (t : Traces P) (v : TreeLaw T) (list : Complete T W) :
    CC (palette v list) := by
  intro A d ant p h
  let B (n : ℕ) : Family P Piece := fun p x => A p x ∧ Sound v W p x ∧ x.card = n
  have b (n) : Down (B n) := fun _ _ _ l a => ⟨d l a.1,a.2.1.down l,a.2.2⟩
  have z (q) (l : q ≤ p) (x) (a : A q x) : ∃ r ≤ q, ∃ i, B i r x := by
    by_cases c : ∃ r ≤ q, Sound v W r x
    · obtain ⟨r,k,s⟩ := c
      exact ⟨r,k,_,d k a,s,rfl⟩
    push Not at c
    obtain ⟨u,k,y,e,n⟩ := h q l {x} (countable_singleton _)
    exact (n (ant u y x e (d k a) y ((palette v list).refl y _) fun r j m _ =>
      (c r (j.trans k) m).elim)).elim
  obtain ⟨q,_,n,u⟩ := h.part t b z
  let g := fun (x : Piece) (e : x.card = n) => (Finset.equivFinOfCardEq e).symm
  let f (x : Piece) (i : Fin n) :=
    if e : x.card = n then (g x e i).val else ((Syntax.firstLimit,Syntax.firstLimit),0)
  have ok (r) (_ : r ≤ q) (x) (a : B n r x) : Legal v W r (f x) (f x) := by
    intro i j
    simp only [f,dite_eq_left a.2.2]
    exact a.2.1 _ (g x a.2.2 i).property _ (g x a.2.2 j).property
  obtain ⟨r,_,x,y,ne,a,m,c⟩ := twins t v list u (b n) f ok
  have e := a.2.1.merge m.2.1 (by
    intro i h j k
    obtain ⟨u,b⟩ := (g x a.2.2).surjective ⟨i,h⟩
    obtain ⟨w,d⟩ := (g y m.2.2).surjective ⟨j,k⟩
    have z := c u w
    simp only [f,dite_eq_left a.2.2,dite_eq_left m.2.2,b,d] at z
    exact z)
  exact ne (ant r x y a.1 m.1 _ (subset list e Finset.subset_union_left)
    (subset list e Finset.subset_union_right))

theorem sound_single (u : Survives T W p x) (n : ℕ) : Sound v W p {(x,n)} := by
  intro a i b j
  obtain rfl := Finset.mem_singleton.mp i
  obtain rfl := Finset.mem_singleton.mp j
  refine ⟨u,u,?_⟩
  rintro _ _ (⟨_,n⟩|⟨n,_⟩) <;> exact n rfl

theorem extend (s : Sound v W p F) (a : Survives T W p x) :
    ∃ E n, Sound v W p E ∧ F ⊆ E ∧ (x,n) ∈ E := by
  by_cases h : ∃ n, (x,n) ∈ F
  · exact ⟨F,h.choose,s,Finset.Subset.refl _,h.choose_spec⟩
  obtain ⟨n,no⟩ := (F.finite_toSet.image Prod.snd).exists_notMem
  refine ⟨F ∪ {(x,n)},n,s.merge (sound_single a n) ?_,Finset.subset_union_left,
    Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  intro y i z k
  obtain rfl := Finset.mem_singleton.mp k
  refine ⟨live s i,a,?_⟩
  rintro _ _ (⟨b,_⟩|⟨_,e,_⟩)
  · exact h ⟨y.2,by change y.1 = x at b; rw [← b]; exact i⟩
  exact no ⟨y,i,e⟩

end Forest

end
end PaperII.HighPath
