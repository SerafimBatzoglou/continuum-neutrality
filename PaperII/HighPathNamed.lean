import PaperII.HighPathBlock

/-!
# The full name order over one prefix

Starting with Boolean comparisons on ground labels, take all names
for those labels. This provides a block with exact mixtures, which
can itself be followed by another named factor.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Named
open Neutral.Long.Mix
variable {I : Type}

theorem together (top : X) (u : I → P)
    (h : ∀ i j, Compatible (u i) (u j) → i = j) (f : I → Name P X) :
    ∃ n : Name P X, ∀ i p, p ≤ u i → ∀ x,
      (n.val x).atCond p ↔ ((f i).val x).atCond p := by
  let picks (x : X) (p : P) :=
    (∃ i, p ≤ u i ∧ ((f i).val x).atCond p) ∨
    ((∀ q ≤ p, ∀ i, ¬q ≤ u i) ∧ x = top)
  have down (x) {p q} (l : q ≤ p) (k : picks x p) : picks x q := by
    rcases k with ⟨i,m,e⟩|⟨d,g⟩
    · exact .inl ⟨i,l.trans m,Value.down _ l e⟩
    exact .inr ⟨fun _ m => d _ (m.trans l),g⟩
  have one (p x y) (e : picks x p) (k : picks y p) : x = y := by
    rcases e with ⟨i,l,g⟩|⟨w,rfl⟩ <;> rcases k with ⟨j,m,v⟩|⟨b,rfl⟩
    · cases h i j ⟨p,l,m⟩
      exact (f _).single p x y g v
    · exact (b p le_rfl i l).elim
    · exact (w p le_rfl j m).elim
    exact rfl
  let val (x) := Value.close (picks x)
  have yes (x p) (g : picks x p) : (val x).atCond p :=
    fun q l => ⟨q,le_rfl,down x l g⟩
  have unique (p x y) (g : (val x).atCond p) (e : (val y).atCond p) : x = y := by
    obtain ⟨q,k,a⟩ := g p le_rfl
    obtain ⟨r,s,b⟩ := e q k
    exact one r x y (down x s a) b
  have all (p) : ∃ q ≤ p, ∃ x, (val x).atCond q := by
    by_cases h : ∃ t ≤ p, ∃ i, t ≤ u i
    · obtain ⟨t,l,i,g⟩ := h
      obtain ⟨q,w,x,b⟩ := (f i).total t
      exact ⟨q,w.trans l,x,yes _ _ (.inl ⟨i,w.trans g,b⟩)⟩
    push Not at h
    exact ⟨p,le_rfl,_,yes _ _ (.inr ⟨h,rfl⟩)⟩
  refine ⟨⟨val,unique,all⟩,fun i p l x => ⟨?_,fun b => yes _ _ (.inl ⟨i,l,b⟩)⟩⟩
  intro g
  apply Value.regular
  intro q k
  obtain ⟨r,s,y,a⟩ := (f i).total q
  cases unique r x y (Value.down _ (s.trans k) g) (yes y r (.inl ⟨i,s.trans (k.trans l),a⟩))
  exact ⟨r,s,a⟩

variable (H : Mix.System P X)

def code : Coding H (Name P X) where
  name a := a.getD (.pure H.top)
  empty := rfl
  full n := ⟨some n,rfl⟩

abbrev order : Preorder (P × Name P X) :=
  let _ := (code H).order
  Preorder.lift (fun p => (p.1,some p.2))

def block : Block P (Name P X) where
  order := order H
  top := .pure H.top
  high p _ := (code H).law.empty (le_refl p)
  base l := l.1
  same l n := (code H).law.same l (some n)
  restrict l := ⟨le_rfl,l.2⟩
  regular := by
    intro p f g d
    refine ⟨le_rfl,?_⟩
    intro q l x y a b
    apply Value.regular
    intro r k
    obtain ⟨t,j,w⟩ := d r (k.trans l)
    exact ⟨t,j,w.2 t le_rfl x y (Value.down _ (j.trans k) a) (Value.down _ (j.trans k) b)⟩
  choose := by
    intro I u h f
    obtain ⟨n,z⟩ := together H.top u h f
    refine ⟨n,fun i => ⟨⟨le_rfl,?_⟩,⟨le_rfl,?_⟩⟩⟩
    · intro t l x y a b
      cases (f i).single t x y ((z i t l x).mp a) b
      exact H.refl _ _
    intro t l x y a b
    cases (f i).single t x y a ((z i t l y).mp b)
    exact H.refl _ _

def check (P X : Type) [Preorder P] [Preorder X] [OrderTop X] : Mix.System P X where
  le x y := Value.const P (x ≤ y)
  top := ⊤
  high _ _ := le_top
  refl _ _ := le_rfl
  trans _ _ _ _ := le_trans

variable [Preorder X] [OrderTop X]
abbrev ground (P X : Type) [Preorder P] [Preorder X] [OrderTop X] := block (check P X)

theorem pure_le {p q : P} {x : X} {n : Name P X} (l : p ≤ q)
    {y} (k : (n.val y).atCond p) (g : x ≤ y) :
    (ground P X).order.le (p,Name.pure x) (q,n) := by
  refine ⟨l,?_⟩
  intro r o a b u v
  cases (show x = a from u)
  cases n.single _ y b (Value.down _ o k) v
  exact g

theorem le_read {p q : P × Name P X} (l : (ground P X).order.le p q)
    {x y} (a : (p.2.val x).atCond p.1) (b : (q.2.val y).atCond p.1) : x ≤ y :=
  l.2 _ le_rfl _ _ a b

open Cardinal

omit [Preorder X] [OrderTop X] in
theorem size {ρ : K} (r : Weak.Room ρ) (a : #P < ρ) (b : #X < ρ) :
    #(Name P X) < ρ := Name.count.trans_lt (r.sets (r.prod a b))

def pull (v : Value X) : @Value _ (ground P X).order :=
  let _ := (ground P X).order
  Value.close fun p => ∃ x, (p.2.val x).atCond p.1 ∧ v.atCond x

theorem read_bit (p : P) (x : X) (v : Value X) (h : v.atCond x) :
    let _ := (ground P X).order
    (pull (P := P) v).atCond (p,Name.pure x) := by
  intro _ q l
  obtain ⟨t,k,y,g⟩ := q.2.total q.1
  have e : y ≤ x := l.2 t k y x g rfl
  have d := pure_le (X := X) k g le_rfl
  exact ⟨(t,Name.pure y),d,y,rfl,v.down e h⟩

theorem no_bit (p : P) (x : X) (v : Value X) (h : v.no.atCond x) :
    let _ := (ground P X).order
    (pull (P := P) v).no.atCond (p,Name.pure x) := by
  intro _ q l g
  obtain ⟨t,k,y,e,a⟩ := g q le_rfl
  exact h y (le_read (le_trans k l) e rfl) a

theorem separate {τ : K} (d : Moore.Iteration.SeparateReals X τ) :
    @Moore.Iteration.SeparateReals _ (ground P X).order τ := by
  let _ := (ground P X).order
  obtain ⟨f,h⟩ := d
  refine ⟨fun i n => pull (f i n),?_⟩
  intro p i j ne
  obtain ⟨t,k,x,a⟩ := p.2.total p.1
  obtain ⟨y,o,n,r,s⟩ := h x i j ne
  exact ⟨(t,Name.pure y),pure_le k a o,n,read_bit t _ _ r,no_bit t _ _ s⟩

end Named

end
end PaperII.HighPath
