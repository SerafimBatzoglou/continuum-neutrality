import PaperII.HighPathSingle

/-!
# Binary splitting through a closed block of full names

The end decisions have ω₁ many possible labels at each height.
The setup also permits a linked-cover index packed in that label,
as will be useful for nontrivial auxiliary orders.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Divide
open Moore Moore.Branches Cardinal
variable {A : Block P X} {p q : P} {u v : P × X} {a b : X} {κ : K}

abbrev End (P X : Type) := Level → P × X → Level → Prop

def Apart (A : Block P X) (D : End P X) (p : P) (a b : X) (h : Level) :=
  ∀ i ≥ h, ∀ q ≤ p, ∀ x y z, A.order.le (q,x) (p,a) → A.order.le (q,y) (p,b) →
    D i (q,x) z → ¬ D i (q,y) z

def Diverge (A : Block P X) (D : End P X) (p : P) (a b : X) :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ h, Apart A D r a b h

structure Many (A : Block P X) (u : P × X) (D : End P X) : Prop where
  down : ∀ i w t z, A.order.le w u → A.order.le t w → D i w z → D i t z
  total : ∀ i w, A.order.le w u → ∃ t, A.order.le t w ∧ ∃ z, D i t z
  split : ∀ v, A.order.le v u → ∃ a b, A.order.le (v.1,a) v ∧ A.order.le (v.1,b) v ∧
    Diverge A D v.1 a b

variable {D : End P X}

theorem Apart.down {h : Level} (m : Apart A D p a b h) (l : q ≤ p)
    {x y} (i : A.order.le (q,x) (q,a)) (j : A.order.le (q,y) (q,b)) :
    Apart A D q x y h := by
  let _ := A.order
  intro k h r t x y z u v
  exact m _ h r (t.trans l) x y z (u.trans (i.trans (A.same l _)))
    (v.trans (j.trans (A.same l _)))

theorem mixed (A : Block P X) {D : End P X} (p : P) (x : X)
    (h : ∀ q ≤ p, ∃ r ≤ q, ∃ a b i, A.order.le (r,a) (r,x) ∧ A.order.le (r,b) (r,x) ∧
      Apart A D r a b i) :
    ∃ a b, A.order.le (p,a) (p,x) ∧ A.order.le (p,b) (p,x) ∧ Diverge A D p a b := by
  let _ := A.order
  let S := {r | ∃ a b i, (r,a) ≤ (r,x) ∧ (r,b) ≤ (r,x) ∧ Apart A D r a b i}
  obtain ⟨T,s,k,l⟩ := antichain S
  choose y z ord hy hz w using fun t : T => s t.property
  have ac (t u : T) (c : Compatible t.val u.val) : t = u :=
    Subtype.ext (Classical.byContradiction fun n => k t.property u.property n c)
  obtain ⟨a,u⟩ := A.choose _ _ ac y
  obtain ⟨b,v⟩ := A.choose _ _ ac z
  have pick (q) (d : q ≤ p) : ∃ r ≤ q, ∃ i, (r,a) ≤ (r,x) ∧ (r,b) ≤ (r,x) ∧
      Apart A D r a b i := by
    obtain ⟨r,j,e⟩ := h q d
    obtain ⟨t,m,q',o,g⟩ := l r e
    let i : T := ⟨t,m⟩
    exact ⟨q',o.trans j,ord i,A.lower g ((u i).1.trans (hy i)),A.lower g ((v i).1.trans (hz i)),
      (w i).down g (A.lower g (u i).1) (A.lower g (v i).1)⟩
  refine ⟨a,b,A.regular _ _ _ ?_,A.regular _ _ _ ?_,?_⟩
  · intro q d
    obtain ⟨r,o,i,g⟩ := pick q d
    exact ⟨r,o,g.1⟩
  · intro q d
    obtain ⟨r,o,i,g⟩ := pick q d
    exact ⟨r,o,g.2.1⟩
  intro q d
  obtain ⟨r,o,i,g⟩ := pick q d
  exact ⟨r,o,i,g.2.2⟩

abbrev Bit := List Bool

structure Crown (A : Block P X) (u : P × X) (D : End P X) where
  atNode : Bit → X
  root : atNode [] = u.2
  step : ∀ s x, A.order.le (u.1,atNode (x::s)) (u.1,atNode s)
  pair : ∀ s, Diverge A D u.1 (atNode (false::s)) (atNode (true::s))

theorem tree (h : Many A u D) : Nonempty (Crown A u D) := by
  let _ := A.order
  let S := {x : X // (u.1,x) ≤ u}
  have get (x : S) : ∃ y z : S, (u.1,y.val) ≤ (u.1,x.val) ∧ (u.1,z.val) ≤ (u.1,x.val) ∧
      Diverge A D u.1 y.val z.val := by
    obtain ⟨y,z,l,k,s⟩ := h.split _ x.property
    exact ⟨⟨y,l.trans x.property⟩,⟨z,k.trans x.property⟩,l,k,s⟩
  choose a b l k s using get
  let f : Bit → S := List.rec ⟨u.2,le_rfl⟩ (fun i _ x => if i then b x else a x)
  refine ⟨fun t => (f t).val,rfl,?_,fun t => s (f t)⟩
  intro t i
  cases i
  · exact l (f t)
  exact k (f t)

theorem Crown.below (c : Crown A u D) (s : Bit) : A.order.le (u.1,c.atNode s) u := by
  induction s with
  | nil => rw [c.root]; exact A.order.le_refl _
  | cons x s h => exact A.order.le_trans _ _ _ (c.step s x) h

theorem Crown.bound (c : Crown A u D) (hD : Many A u D) (t : Neutral.Local.Traces P) :
    ∃ p ≤ u.1, ∃ i, ∀ s, Apart A D p (c.atNode (false::s)) (c.atNode (true::s)) i := by
  let gap (s : Bit) (q : P) (h : Level) :=
    Apart A D q (c.atNode (false::s)) (c.atNode (true::s)) h
  let E (s : Bit) := {q | ¬ Compatible q u.1 ∨ ∃ h, gap s q h}
  have dense (s) (q) : ∃ r ≤ q, r ∈ E s := by
    by_cases d : Compatible q u.1
    · obtain ⟨v,m,n⟩ := d
      obtain ⟨r,o,w⟩ := c.pair s v n
      exact ⟨r,o.trans m,.inr w⟩
    exact ⟨q,le_rfl,.inl d⟩
  obtain ⟨p,k,S,b,v⟩ := t Bit inferInstance E dense u.1
  have get (s : Bit) (q : S) : ∃ i, q.val ∈ E s → Compatible q.val u.1 → gap s q.val i := by
    by_cases z : q.val ∈ E s ∧ Compatible q.val u.1
    · obtain ⟨i,m⟩ := z.1.resolve_left (not_not.mpr z.2)
      exact ⟨i,fun _ _ => m⟩
    exact ⟨Syntax.firstLimit,fun d l => (z ⟨d,l⟩).elim⟩
  choose g w using get
  have : Countable S := b.to_subtype
  obtain ⟨i,m⟩ := Reading.bound (countable_range (fun x : Bit × S => g x.1 x.2))
  refine ⟨p,k,i,?_⟩
  intro s j l q o x y z a b e f
  obtain ⟨r,n,d,t,h,hr⟩ := v s q o
  have lt := m _ (mem_range_self (f := fun x : Bit × S => g x.1 x.2) (s,⟨r,n⟩))
  have k' := w s ⟨r,n⟩ d ⟨t,hr,h.trans (o.trans k)⟩
  let _ := A.order
  have xu : (q,x) ≤ u := a.trans ((A.same k _).trans (c.below _))
  have yu : (q,y) ≤ u := b.trans ((A.same k _).trans (c.below _))
  exact k' _ (lt.le.trans l) t hr x y z
    ((A.lower h a).trans (A.same hr _)) ((A.lower h b).trans (A.same hr _))
    (hD.down _ _ _ _ xu (A.same h _) e) (hD.down _ _ _ _ yu (A.same h _) f)

end Divide

end
end PaperII.HighPath
