import Neutral.ScatterPair
/-! A putatively new branch on the product gives uniform splits
on a dense set below the fixed condition of the ccc factor. -/
namespace Neutral.Split
open Moore Moore.Branches Moore.Fiber Moore.PhiTree Set
open Continuum (CCC Compatible Incompatible)
open scoped Classical
noncomputable section
variable {P D : Type} [Preorder P] [Preorder D]
variable {T : Input P} {p : P} {d : D} {B : D → Decision P}

structure Name (T : Input P) (d : D) (p : P) (B : D → Decision P) : Prop where
  down : ∀ {a b q r x}, a ≤ d → q ≤ p → b ≤ a → r ≤ q → B a q x → B b r x
  dense : ∀ a ≤ d, ∀ q ≤ p, ∀ i, ∃ b ≤ a, ∃ r ≤ q, ∃ x : Node, x.1 = i ∧ B b r x
  live : ∀ {a q x}, a ≤ d → q ≤ p → B a q x → Live T q x
  chain : ∀ {a q x y}, a ≤ d → q ≤ p → B a q x → B a q y → x.1 ≤ y.1 → Rel T q x y

def Old (T : Input P) (d : D) (p : P) (B : D → Decision P) :=
  ∃ a ≤ d, ∃ q ≤ p, ∃ W, Path T q W ∧ ∀ b ≤ a, ∀ r ≤ q, ∀ x, B b r x → W r x

def Fork (B : D → Decision P) (u : D × D) (q : P) :=
  ∃ x y : Node, B u.1 q x ∧ B u.2 q y ∧ x.1 = y.1 ∧ x ≠ y

theorem Name.split (N : Name T d p B) (new : ¬Old T d p B)
    (u : D × D) (l : u ≤ (d,d)) (q) (k : q ≤ p) :
    ∃ v ≤ u, ∃ r ≤ q, Fork B v r := by
  by_contra! no
  have same {a b r x y} (la : a ≤ u.1) (lb : b ≤ u.2) (lr : r ≤ q)
      (s : B a r x) (t : B b r y) (e : x.1 = y.1) : x = y :=
    Classical.byContradiction fun n => no (a,b) ⟨la,lb⟩ r lr ⟨x,y,s,t,e,n⟩
  let W (r : P) (x : Node) := ∃ a ≤ u.1, B a r x
  refine new ⟨u.1,l.1,q,k,W,?_,fun a ha _ _ _ v => ⟨a,ha,v⟩⟩
  constructor
  · rintro r s x j m ⟨a,i,h⟩
    exact ⟨a,i,N.down (i.trans l.1) (j.trans k) le_rfl m h⟩
  · intro r j i
    obtain ⟨b,g,s,f,x,e,h⟩ := N.dense _ l.1 _ (j.trans k) i
    exact ⟨s,f,x,e,b,g,h⟩
  · rintro r x j ⟨a,i,h⟩
    exact N.live (i.trans l.1) (j.trans k) h
  rintro r x y j ⟨a,i,s⟩ ⟨b,h,t⟩ e
  apply (T (.inr (x,y))).regular
  intro w v
  have m := v.trans j
  obtain ⟨c,g,z,f,y',hy,cy⟩ := N.dense _ l.2 _ (m.trans k) y.1
  have ey := same h g (f.trans m) (N.down (h.trans l.1) (j.trans k) le_rfl (f.trans v) t) cy hy.symm
  subst y'
  obtain ⟨a',i',z',o,y',hy',ay⟩ := N.dense _ (i.trans l.1) _ ((f.trans m).trans k) y.1
  have ev := same (i'.trans i) g (o.trans (f.trans m)) ay
    (N.down (g.trans l.2) ((f.trans m).trans k) le_rfl o cy) hy'
  subst y'
  exact ⟨z',o.trans f,N.chain (i'.trans (i.trans l.1)) ((o.trans (f.trans m)).trans k)
    (N.down (i.trans l.1) (j.trans k) i' (o.trans (f.trans v)) s) ay e⟩

def Apart (p : P) (B : D → Decision P) (a b : D) (i : Level) :=
  ∀ c ≤ a, ∀ e ≤ b, ∀ q ≤ p, ∀ x : Node, i ≤ x.1 → B c q x → ¬B e q x

theorem Name.apart (N : Name T d p B) (law : TreeLaw T)
    (cl : Closed D) (cc : CCC P) (new : ¬Old T d p B) (a) (k : a ≤ d) :
    ∃ b ≤ a, ∃ c ≤ a, ∃ i, Apart p B b c i := by
  obtain ⟨v,l,s,m,h,r⟩ := uniform cl.prod cc (a,a) p
    (fun b q => b ≤ (d,d) ∧ q ≤ p ∧ Fork B b q) (by
      intro u j q g
      have uu := j.trans (show (a,a) ≤ (d,d) from ⟨k,k⟩)
      obtain ⟨b,t,z,e,f⟩ := N.split new u uu q g
      exact ⟨b,t,z,e,t.trans uu,e.trans g,f⟩)
  choose x y dx dy eq ne using fun w : s => (h w.val w.property).2.2.2
  have := m.to_subtype
  obtain ⟨i,bd⟩ := common (countable_range fun w => (x w).1)
  refine ⟨v.1,l.1,v.2,l.2,i,?_⟩
  intro b u c j q g z f t o
  obtain ⟨w,hw,z',e,e'⟩ := r q g
  let w' : s := ⟨w,hw⟩
  have le := (bd _ ⟨w',rfl⟩).trans f
  have bg := u.trans (l.1.trans k)
  have cg := j.trans (l.2.trans k)
  have bx := u.trans (h w hw).1.1
  have cy := j.trans (h w hw).1.2
  have below := e.trans g
  obtain ⟨up,uq,_⟩ := (h w hw).2
  exact ne w' (law.unique
    (N.chain bg below (N.down up.1 uq bx e' (dx w'))
      (N.down bg g le_rfl e t) le)
    (N.chain cg below (N.down up.2 uq cy e' (dy w'))
      (N.down cg g le_rfl e o) ((eq w').symm.le.trans le))
    (eq w'))

end
end Neutral.Split
