import PaperII.HighPathFork

/-!
# Following new real names through the splitting tree

A finite segment is interpreted densely by mixing its possible
values over the lower order. Closure is applied to this sequence
of mixtures, and thus handles reals added by the lower order.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Divide
open Moore Moore.Branches Cardinal
variable {A : Block P X} {p q : P} {u v : P × X} {a b : X} {κ : K}

variable {D : End P X} {f g : ℕ → Value P} {n : ℕ} {s t : Bit}

def part (f : ℕ → Value P) : ℕ → P → Bit → Prop
  | 0,_,s => s = []
  | n+1,p,false :: s => part f n p s ∧ (f n).no.atCond p
  | n+1,p,true :: s => part f n p s ∧ (f n).atCond p
  | _+1,_,[] => False

theorem part.down (u : part f n p s) (l : q ≤ p) : part f n q s := by
  induction n generalizing s with
  | zero => exact u
  | succ n ih =>
    cases s with
    | nil => exact u
    | cons b s =>
      cases b <;> exact ⟨ih u.1,Value.down _ l u.2⟩

theorem part.same (u : part f n p s) (v : part f n p t) : s = t := by
  induction n generalizing s t with
  | zero => exact (show s = [] from u).trans (Eq.symm v)
  | succ n ih =>
    cases s with
    | nil => exact False.elim u
    | cons b s =>
      cases t with
      | nil => exact False.elim v
      | cons a t =>
        cases b <;> cases a
        · exact congrArg _ (ih u.1 v.1)
        · exact (u.2 _ le_rfl v.2).elim
        · exact (v.2 _ le_rfl u.2).elim
        exact congrArg _ (ih u.1 v.1)

theorem part.full (f : ℕ → Value P) (p : P) (n : ℕ) : ∃ q ≤ p, ∃ s, part f n q s := by
  induction n with
  | zero => exact ⟨p,le_rfl,[],rfl⟩
  | succ n ih =>
    obtain ⟨q,l,s,m⟩ := ih
    by_cases h : ∃ r ≤ q, (f n).atCond r
    · obtain ⟨r,k,e⟩ := h
      exact ⟨r,k.trans l,true::s,m.down k,e⟩
    push Not at h
    exact ⟨q,l,false::s,m,h⟩

variable (c : Crown A u D)

theorem Crown.level (f : ℕ → Value P) (p : P) (n : ℕ) :
    ∃ x, ∀ q ≤ p, ∀ s, part f n q s →
      A.order.le (q,x) (q,c.atNode s) ∧ A.order.le (q,c.atNode s) (q,x) := by
  let _ := A.order
  let R (q : P) (x : X) := ∃ s, part f n q s ∧
    (q,x) ≤ (q,c.atNode s) ∧ (q,c.atNode s) ≤ (q,x)
  have d (t r : P) (a b : X) (l : r ≤ t) (e : (r,a) ≤ (r,b)) (g : (r,b) ≤ (r,a))
      (h : R t a) : R r b := by
    obtain ⟨s,k,y,z⟩ := h
    exact ⟨s,k.down l,g.trans (A.lower l y),(A.lower l z).trans e⟩
  obtain ⟨x,w⟩ := A.choose_dense p R d (by
    intro t _
    obtain ⟨q,l,s,k⟩ := part.full f t n
    exact ⟨q,l,c.atNode s,s,k,le_rfl,le_rfl⟩)
  refine ⟨x,?_⟩
  intro q l s a
  constructor <;> apply A.regular <;> intro t k <;>
    obtain ⟨r,o,v,h,y,z⟩ := w t (k.trans l) <;>
    cases (a.down (o.trans k)).same h
  · exact ⟨r,o,y⟩
  exact ⟨r,o,z⟩

def Crown.follows (f : ℕ → Value P) (p : P) (x : X) :=
  ∀ n, ∀ q ≤ p, ∀ s, part f n q s → A.order.le (q,x) (q,c.atNode s)

theorem Crown.branch (l : p ≤ u.1) (a : A.Closed) (f : ℕ → Value P) :
    ∃ x, A.order.le (p,x) u ∧ c.follows f p x := by
  let _ := A.order
  choose y h using c.level f p
  have k (n) : (p,y (n+1)) ≤ (p,y n) := by
    apply A.regular
    intro q m
    obtain ⟨r,j,s,e⟩ := part.full f q (n+1)
    have o := (h _ r (j.trans m) _ e).1
    cases s with
    | nil => exact False.elim e
    | cons i s =>
      have z : part f n r s := by cases i <;> exact e.1
      exact ⟨r,j,o.trans ((A.lower (j.trans (m.trans l)) (c.step s i)).trans
        (h n r (j.trans m) _ z).2)⟩
  obtain ⟨x,b⟩ := a p y k
  refine ⟨x,(b 0).trans ((h 0 p le_rfl [] rfl).1.trans ((A.same l _).trans (c.below _))),?_⟩
  intro n q m s e
  exact (A.lower m (b n)).trans (h n _ m _ e).1

theorem Crown.distinct (l : p ≤ u.1) {δ : Level}
    (e : ∀ s, Apart A D p (c.atNode (false::s)) (c.atNode (true::s)) δ)
    (k : q ≤ p) (f' : part f n q s) (g' : part g n q t) {x y : X} {z : Level}
    (i : A.order.le (q,x) (q,c.atNode s)) (j : A.order.le (q,y) (q,c.atNode t))
    (a : D δ (q,x) z) (b : D δ (q,y) z) : s = t := by
  let _ := A.order
  induction n generalizing s t with
  | zero => exact (show s = [] from f').trans (Eq.symm g')
  | succ n ih =>
    cases s with
    | nil => exact False.elim f'
    | cons d s =>
      cases t with
      | nil => exact False.elim g'
      | cons w t =>
        have sf : part f n q s := by cases d <;> exact f'.1
        have tg : part g n q t := by cases w <;> exact g'.1
        have h := ih sf tg (i.trans (A.lower (k.trans l) (c.step _ _)))
          (j.trans (A.lower (k.trans l) (c.step _ _)))
        subst t
        have m := i.trans (A.same k _)
        have o := j.trans (A.same k _)
        cases d <;> cases w
        · rfl
        · exact (e s _ le_rfl q k x y z m o a b).elim
        · exact (e s _ le_rfl q k y x z o m b a).elim
        rfl

theorem impossible (h : Many A u D) (a : A.Closed) (t : Neutral.Local.Traces P)
    (r : SplitReady P κ) : False := by
  let _ := A.order
  obtain ⟨c⟩ := tree h
  obtain ⟨p,l,δ,e⟩ := c.bound h t
  obtain ⟨m⟩ := Cardinal.eq.mp ((mk_ord_toType ℵ₀).trans mk_nat.symm)
  obtain ⟨F,b⟩ := r.many
  let f (i : Index κ) (n : ℕ) := F i (m.symm n)
  choose y base w using fun i => c.branch l a (f i)
  let hit (j : Level) (i : Index κ) (q : P) :=
    ∃ x : X, (q,x) ≤ (p,y i) ∧ D δ (q,x) j
  have mono {j i v u} (k : v ≤ u) (z : hit j i u) : hit j i v := by
    obtain ⟨x,d,z⟩ := z
    exact ⟨x,(A.same k x).trans d,h.down _ _ _ _ (d.trans (base i)) (A.same k _) z⟩
  obtain ⟨n⟩ := Cardinal.eq.mp ((mk_ord_toType ℵ₁).trans level_card.symm)
  refine SmallName.Internal.no_partial (p := p) r.kept r.big
    (fun j i => Value.close (hit (n j) i)) ?_ ?_
  · intro q _ j i k h' g'
    by_contra ne
    obtain ⟨q₁,l₁,u₁⟩ := h' q le_rfl
    obtain ⟨q₂,l₂,u₂⟩ := g' q₁ l₁
    obtain ⟨q₃,l₃,z,pos,neg⟩ := b q₂ i k ne
    obtain ⟨q₄,l₄,s,hs⟩ := part.full (f i) q₃ (m z+1)
    obtain ⟨q₅,l₅,u,hu⟩ := part.full (f k) q₄ (m z+1)
    have low := l₅.trans (l₄.trans l₃)
    obtain ⟨x,lx,ex⟩ := mono (low.trans l₂) u₁
    obtain ⟨y,ly,ey⟩ := mono low u₂
    have g := A.base lx
    have same := c.distinct l e g (hs.down l₅) hu
      ((A.restrict lx).trans (w i _ _ g _ (hs.down l₅)))
      ((A.restrict ly).trans (w k _ _ g _ hu)) ex ey
    subst u
    cases s with
    | nil => exact False.elim hu
    | cons d s =>
      cases d
      · have no := hs.2
        simp only [f,Equiv.symm_apply_apply] at no
        exact no _ le_rfl (Value.down _ l₄ pos)
      have yes := hu.2
      simp only [f,Equiv.symm_apply_apply] at yes
      exact neg _ (l₅.trans l₄) yes
  intro i
  apply (Value.some_at ..).mpr
  intro q k
  obtain ⟨v,l,j,o⟩ := h.total δ _ ((A.same k _).trans (base i))
  refine ⟨v.1,A.base l,n.symm j,?_⟩
  intro r w
  refine ⟨r,le_rfl,mono w ?_⟩
  rw [n.apply_symm_apply]
  exact ⟨v.2,l.trans (A.same k _),o⟩

end Divide

end
end PaperII.HighPath
