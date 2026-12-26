import Moore.Product

/-!
The negative factors form one finite coloring of the disjoint union.
This also checks extraction of the filters used by the last-universe decoder.
-/
namespace Moore.Mixed
open Set Moore.Branches
open Continuum (CCC Compatible)
variable {P K : Type} [Preorder P] {N : K → Type}
namespace Forest

def rel (T : ∀ i, Tree (N i)) (x y : Σ i, N i) :=
  ∃ e : x.1 = y.1, (T y.1).rel (e ▸ x.2) y.2

@[simp] theorem at_tag (T : ∀ i, Tree (N i)) {i : K} {x y : N i} :
    rel T ⟨i,x⟩ ⟨i,y⟩ ↔ (T i).rel x y := ⟨fun ⟨_,h⟩ => h,fun h => ⟨rfl,h⟩⟩

def sum (T : ∀ i, Tree (N i)) : Tree (Σ i, N i) where
  ht x := (T x.1).ht x.2
  rel := rel T
  refl x := ⟨rfl,(T x.1).refl _⟩
  trans := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨e,h⟩ ⟨f,g⟩
    change i = j at e
    change j = k at f
    subst j k
    exact ⟨rfl,(T i).trans h g⟩
  mono := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨e,h⟩
    change i = j at e
    subst j
    exact (T i).mono h
  pred := by
    rintro ⟨i,x⟩ k l
    obtain ⟨y,h,e⟩ := (T i).pred x k l
    exact ⟨⟨i,y⟩,⟨rfl,h⟩,e⟩
  unique := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨e,h⟩ ⟨f,g⟩ lt
    change i = k at e
    change j = k at f
    subst i j
    exact congrArg (Sigma.mk k) ((T k).unique h g lt)

theorem split {T : ∀ i, Tree (N i)} (sp : ∀ i, Split (T i)) : Split (sum T) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨e,h⟩ ne
  change i = j at e
  subst j
  obtain ⟨z,hz,off⟩ := sp i x y h (fun e => ne (congrArg (Sigma.mk i) e))
  refine ⟨⟨i,z⟩,⟨rfl,hz⟩,?_⟩
  rintro ⟨k,w⟩ ⟨e,c⟩ n
  change i = k at e
  subst k
  simpa only [Comp,sum,at_tag] using off w c (fun e => n (congrArg (Sigma.mk i) e))

def tag (N : K → Type) (i : K) (x : N i × ℕ) : (Σ k, N k) × ℕ := (⟨i,x.1⟩,x.2)

variable {T : ∀ i, Tree (N i)}

theorem restrict_valid {i : K} {p : Finset (N i × ℕ)} {q : Color (sum T)}
    (h : ∀ x ∈ p, tag N i x ∈ q.val) : Wide.Valid (T i) univ p := by
  refine ⟨fun _ _ => mem_univ _,?_⟩
  intro x hx y hy a
  apply q.ok.2 _ (h x hx) _ (h y hy)
  rcases a with ⟨e,ne⟩ | ⟨ne,e,r|r⟩
  · exact Or.inl ⟨congrArg (Sigma.mk i) e,ne⟩
  · exact Or.inr ⟨fun k => ne (eq_of_heq (Sigma.mk.inj k).2), e, Or.inl ⟨rfl,r⟩⟩
  · exact Or.inr ⟨fun k => ne (eq_of_heq (Sigma.mk.inj k).2), e, Or.inr ⟨rfl,r⟩⟩

theorem generic {G : Set (Color (sum T))}
    (dir : ∀ p ∈ G, ∀ q ∈ G, Compatible p q) (i : K)
    (cover : ∀ x : N i, ∃ p ∈ G, ∃ n, (⟨i,x⟩,n) ∈ p.val) : Run.ColorFilter (T i) := by
  classical
  refine ⟨{s | ∃ p ∈ G, ∀ x ∈ s, tag N i x ∈ p.val},?_,?_⟩
  · rintro u ⟨p,hp,up⟩ v ⟨q,hq,vq⟩
    obtain ⟨r,a,b⟩ := dir p hp q hq
    refine ⟨u ∪ v, restrict_valid (q := r) ?_,Finset.subset_union_left,
      Finset.subset_union_right⟩
    intro x hx
    exact (Finset.mem_union.mp hx).elim (fun h => a (up _ h)) (fun h => b (vq _ h))
  · intro x
    obtain ⟨p,hp,n,h⟩ := cover x
    exact ⟨{(x,n)},⟨p,hp,by simpa [tag]⟩,n,Finset.mem_singleton_self _⟩

def part (_T : ∀ i, Tree (N i)) {i : K} (x : {x : Σ k, N k // x.1 = i}) : N i :=
  x.property ▸ x.val.2

theorem proj_comp {i : K} {x y : {x : Σ k, N k // x.1 = i}}
    (h : Comp (T i) (part T x) (part T y)) : Comp (sum T) x.val y.val := by
  rcases x with ⟨⟨k,x⟩,e⟩
  rcases y with ⟨⟨l,y⟩,f⟩
  change k = i at e
  change l = i at f
  subst k l
  simpa [Comp,sum,at_tag,part] using h

variable {J V : Type} {M : J → Type} {R : ∀ j, Tree (M j)}

theorem block_ccc (sp : ∀ i, Split (T i))
    (base : Positive.FiniteJoint R P (fun _ _ : Unit => True))
    (extra : ∀ i, Positive.FiniteJoint R P (Comp (T i))) :
    CCC (((P × Positive R) × Color (sum T)) × Continuum.Cohen V Bool) := by
  apply with_cohen
  apply Positive.product_ccc (tag := Sigma.fst) (fun h => Exists.choose h) (split sp) base
  intro i r hr I inst p x f
  obtain ⟨a,b,ne,cp,c,d⟩ := extra i r hr p (fun l => part T (x l)) f
  exact ⟨a,b,ne,cp,proj_comp c,d⟩

end Forest
end Moore.Mixed
