import PaperII.HighPathBlock

/-!
# Closed named factors

For each dense request, a prefix master gives a dense set of decisions
for a stronger letter represented in the parameter hull. Mix these
decisions before proceeding to the next request. Thus countable closure
is only needed for descending sequences of letters over a fixed prefix.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

open Moore.Iteration.Skolem (Often)
namespace Block
variable (A : Block P X)

def Closed : Prop :=
  ∀ p (x : ℕ → X), (∀ n, A.order.le (p,x (n+1)) (p,x n)) →
    ∃ y, ∀ n, A.order.le (p,y) (p,x n)

def cutDense (y : P × X) (D : Set (P × X)) : Set P :=
  {t | Incompatible t y.1 ∨ ∃ z ∈ D, z.1 = t ∧ A.order.le z y}

def Shows (m : Set (Tag P (P × X))) (D : Set (P × X)) (p : P) (x : X) :=
  ∀ t ≤ p, ∃ u ≤ t, ∃ y, Tag.next y ∈ m ∧ y ∈ D ∧
    A.order.le (u,x) y ∧ A.order.le (u,y.2) (u,x)

structure Model (m : Set (Tag P (P × X))) : Prop where
  count : m.Countable
  top : Tag.after univ ∈ m
  cut : ∀ y, Tag.next y ∈ m → ∀ D, Tag.after D ∈ m → Tag.before (A.cutDense y D) ∈ m
  hit : ∀ y, Tag.next y ∈ m → ∀ D, Tag.after D ∈ m → ∀ t, Tag.past t ∈ m →
    (∃ z ∈ D, z.1 = t ∧ A.order.le z y) →
    ∃ z, Tag.next z ∈ m ∧ z ∈ D ∧ z.1 = t ∧ A.order.le z y

theorem model : Often A.Model := by
  have c := Often.all (P := fun m : Set (Tag P (P × X)) => m.Countable) fun _ h => h
  have a := Often.include_one (Tag.after (P := P) (Q := P × X) univ)
  have b := visit (show Function.Injective Tag.next from fun _ _ => Tag.next.inj) fun y =>
    visit (show Function.Injective Tag.after from fun _ _ => Tag.after.inj) fun D =>
    Often.include_one (Tag.before (A.cutDense y D))
  have d := visit (show Function.Injective Tag.next from fun _ _ => Tag.next.inj) fun y =>
    visit (show Function.Injective Tag.after from fun _ _ => Tag.after.inj) fun D =>
    visit (show Function.Injective Tag.past from fun _ _ => Tag.past.inj) fun t =>
    select Tag.next fun z => z ∈ D ∧ z.1 = t ∧ A.order.le z y
  exact (c.and (a.and (b.and d))).mono fun _ ⟨r,s,u,v⟩ => ⟨r,s,u,v⟩

variable {A} {m : Set (Tag P (P × X))} {D E : Set (P × X)} {p : P} {x : X}

theorem dense_cut (A : Block P X) (d : ∀ y, ∃ z ∈ D, A.order.le z y) (y : P × X) :
    ∀ t, ∃ u ∈ A.cutDense y D, u ≤ t := by
  intro t
  by_cases h : Compatible t y.1
  · obtain ⟨r,l,k⟩ := h
    obtain ⟨z,u,g⟩ := d (r,y.2)
    exact ⟨z.1,.inr ⟨z,u,rfl,A.order.le_trans _ _ _ g (A.same k _)⟩,(A.base g).trans l⟩
  exact ⟨t,.inl h,le_rfl⟩

theorem choose_dense (A : Block P X) (p : P) (R : P → X → Prop)
    (down : ∀ t u a b, u ≤ t → A.order.le (u,a) (u,b) → A.order.le (u,b) (u,a) →
      R t a → R u b)
    (d : ∀ t ≤ p, ∃ u ≤ t, ∃ a, R u a) :
    ∃ b, ∀ t ≤ p, ∃ u ≤ t, R u b := by
  obtain ⟨T,s,h,v⟩ := antichain {u | ∃ a, R u a}
  choose f hf using (show ∀ t : T, ∃ a, R t.val a from fun t => s t.property)
  have anti (i j : T) (l : Compatible i.val j.val) : i = j :=
    Subtype.ext (Classical.byContradiction fun ne => h i.property j.property ne l)
  obtain ⟨b,k⟩ := A.choose T Subtype.val anti f
  refine ⟨b,?_⟩
  intro t g
  obtain ⟨u,j,a,r⟩ := d t g
  obtain ⟨w,o,z,l,e⟩ := v u ⟨a,r⟩
  exact ⟨z,l.trans j,down w z (f ⟨w,o⟩) b e (A.lower e (k ⟨w,o⟩).2)
    (A.lower e (k ⟨w,o⟩).1) (hf ⟨w,o⟩)⟩

theorem reply (a : A.Model m) (g : Generic (inferInstance : Preorder P)
    (Tag.past ⁻¹' m) (Tag.before ⁻¹' m) p) (s : A.Shows m E p x)
    (k : Tag.after D ∈ m) (d : ∀ y, ∃ z ∈ D, A.order.le z y) :
    ∃ b, A.order.le (p,b) (p,x) ∧ A.Shows m D p b := by
  let R (t : P) (b : X) := A.order.le (t,b) (t,x) ∧ ∃ y, Tag.next y ∈ m ∧ y ∈ D ∧
    A.order.le (t,b) y ∧ A.order.le (t,y.2) (t,b)
  have down (t u b c) (l : u ≤ t) (e : A.order.le (u,b) (u,c))
      (f : A.order.le (u,c) (u,b)) (r : R t b) : R u c := by
    obtain ⟨j,y,v,o,h,w⟩ := r
    exact ⟨A.order.le_trans _ _ _ f (A.lower l j),y,v,o,
      A.order.le_trans _ _ _ f (A.order.le_trans _ _ _ (A.same l _) h),
      A.order.le_trans _ _ _ (A.lower l w) e⟩
  have all (t) (l : t ≤ p) : ∃ u ≤ t, ∃ b, R u b := by
    obtain ⟨v,j,y,z,_,e,h⟩ := s t l
    obtain ⟨w,r,b,u,f,o⟩ := g _ (a.cut y z D k) (A.dense_cut d y) v (j.trans l)
    obtain ⟨q,n,m',i',g'⟩ := a.hit y z D k w r
      (b.resolve_left (fun bad => bad ⟨u,o,f.trans (A.base e)⟩))
    have uq : u ≤ q.1 := i'.symm ▸ o
    have comp := A.order.le_trans _ _ _ (A.lower uq g') (A.lower f h)
    exact ⟨u,f.trans j,q.2,comp,q,n,m',A.same uq _,A.order.le_refl _⟩
  obtain ⟨b,u⟩ := A.choose_dense p R down all
  exact ⟨b,A.regular _ _ _ (fun t l => by
    obtain ⟨w,r,j,_⟩ := u t l; exact ⟨w,r,j⟩),fun t l => by
      obtain ⟨w,r,_,j⟩ := u t l; exact ⟨w,r,j⟩⟩

theorem Closed.good (c : A.Closed) : A.Good := by
  apply A.model.mono
  intro m a p g y h l
  have first : A.Shows m univ p y.2 :=
    fun t j => ⟨t,le_rfl,y,h,trivial,A.same (j.trans l) _,A.order.le_refl _⟩
  let S := {D : Set (P × X) | Tag.after D ∈ m ∧ ∀ y, ∃ z ∈ D, A.order.le z y}
  have small : S.Countable :=
    (a.count.preimage (show Function.Injective Tag.after from fun _ _ => Tag.after.inj)).mono
      (fun _ k => k.1)
  obtain ⟨D,e⟩ := small.exists_eq_range ⟨univ,a.top,fun z => ⟨z,trivial,A.order.le_refl _⟩⟩
  have yes (n) : D n ∈ S := by rw [e]; exact mem_range_self _
  let E : ℕ → Set (P × X) := fun n => Nat.casesOn n univ D
  let U (n) := {x // A.Shows m (E n) p x}
  have step (n) (x : U n) : ∃ b : U (n+1), A.order.le (p,b.val) (p,x.val) := by
    obtain ⟨b,v,t⟩ := reply a g x.property (yes n).1 (yes n).2
    exact ⟨⟨b,t⟩,v⟩
  choose f hf using step
  let Xs : ∀ n, U n := Nat.rec ⟨y.2,first⟩ f
  obtain ⟨b,u⟩ := c p (fun n => (Xs n).val) (fun n => hf n (Xs n))
  refine ⟨(p,b),rfl,A.order.le_trans _ _ _ (u 0) (A.same l _),?_⟩
  intro T z d r i
  obtain ⟨n,rfl⟩ := mem_range.mp (show T ∈ range D by rw [← e]; exact ⟨z,d⟩)
  obtain ⟨v,j,w,k,o,a',_⟩ := (Xs (n+1)).property _ (A.base i)
  have t := A.same j r.2
  have w' := A.order.le_trans _ _ _ t (A.order.le_trans _ _ _ i (u (n+1)))
  exact ⟨w,k,o,_,t,A.order.le_trans _ _ _ (A.restrict w') a'⟩

end Block

end
end PaperII.HighPath
