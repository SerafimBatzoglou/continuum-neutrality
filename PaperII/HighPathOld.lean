import PaperII.HighPathFront
import PaperII.HighPathCertificate

/-!
# No new branches through a prefix tree

A cone without a split projects to a prefix path name. Otherwise
binary splitting over mixtures contradicts the number of reals.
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

variable {A : Block P X} {u v : P × X} {D : Decision (P × X)} {κ : K}

def hits (D : Decision (P × X)) : Divide.End P X := fun i a j => D a (i,j)
def routed (A : Block P X) (D : Decision (P × X)) (v : P × X) : Decision P :=
  fun q x => ∃ y, A.order.le (q,y) v ∧ D (q,y) x

def Old (A : Block P X) (T : Input P) (u : P × X) (D : Decision (P × X)) :=
  ∃ v, A.order.le v u ∧ ∃ E, Path T v.1 E ∧
    ∀ w, A.order.le w v → ∀ x, D w x → E w.1 x

abbrev Follows (A : Block P X) (T : Input P) (u : P × X) (D : Decision (P × X)) :=
  let _ := A.order
  Path (pull A.projection T) u D

theorem projection (a : Follows A T u D) (l : A.order.le v u)
    (k : ∀ q x y, routed A D v q x → routed A D v q y → x.1 = y.1 → x = y) :
    Path T v.1 (routed A D v) := by
  let _ := A.order
  constructor
  · rintro p q x _ b ⟨y,j,e⟩
    exact ⟨y,(A.same b y).trans j,a.down (j.trans l) (A.same b y) e⟩
  · intro p b i
    have w : (p,v.2) ≤ v := A.same b _
    obtain ⟨q,z,y,m,e⟩ := a.dense _ (w.trans l) i
    exact ⟨q.1,A.base z,y,m,q.2,z.trans w,e⟩
  · rintro p x _ ⟨y,j,e⟩
    exact a.live (j.trans l) e
  rintro p x y _ ⟨z,j,e⟩ ⟨w,o,g⟩ m
  apply Value.regular
  intro q b
  have d := (A.same b z).trans j
  obtain ⟨r,n,t,f,i⟩ := a.dense _ (d.trans l) y.1
  have rp := (A.base n).trans b
  have eq := k r.1 t y ⟨r.2,n.trans d,i⟩
    ⟨w,(A.same rp _).trans o,a.down (o.trans l) (A.same rp _) g⟩ f
  subst t
  exact ⟨r.1,A.base n,a.chain ((n.trans d).trans l)
    (a.down (j.trans l) (n.trans (A.same b _)) e) i m⟩

theorem divides (h : TreeLaw T) (a : Follows A T u D) (l : A.order.le v u) {q : P}
    {x y : Node} {r s : X} (i : A.order.le (q,r) v) (j : A.order.le (q,s) v)
    (e : D (q,r) x) (g : D (q,s) y) (m : x.1 = y.1) (d : x ≠ y) :
    Divide.Apart A (hits D) q r s x.1 := by
  let _ := A.order
  intro n k p _ z w b c f r t
  have xz := i.trans l
  have yw := j.trans l
  have x' : Rel T p x (n,b) := a.chain (c.trans xz) (a.down xz c e) r k
  have y' : Rel T p y (n,b) := a.chain (f.trans yw) (a.down yw f g) t (m.symm.trans_le k)
  exact d (h.unique x' y' m)

theorem old (h : TreeLaw T) (c : A.Closed) (t : Traces P) (r : SplitReady P κ)
    (a : Follows A T u D) : Old A T u D := by
  let _ := A.order
  by_contra no
  refine Divide.impossible (D := hits D) (u := u) ⟨?_,?_,?_⟩ c t r
  · exact fun _ _ _ _ w k m => a.down w k m
  · intro i w k
    obtain ⟨u,l,⟨j,z⟩,e,m⟩ := a.dense w k i
    change j = i at e
    subst j
    exact ⟨u,l,z,m⟩
  intro v k
  apply Divide.mixed
  intro q b
  have m := (show (q,v.2) ≤ v from A.same b _).trans k
  have z : ¬ Path T q (routed A D (q,v.2)) :=
    fun e => no ⟨_,m,_,e,fun w l _ a => ⟨w.2,l,a⟩⟩
  have n := mt (projection a m) z
  push Not at n
  obtain ⟨r,x,y,⟨s,i,l⟩,⟨w,j,d⟩,g,f⟩ := n
  exact ⟨r,A.base i,s,w,x.1,A.restrict i,A.restrict j,divides h a m i j l d g f⟩


open Cardinal
abbrev Shelf (T : Input P) := {x : P × Decision P // Path T x.1 x.2}

theorem lists (h : TreeLaw T) (c : A.Closed) (t : Traces P) (r : SplitReady P κ)
    (s : @Iteration.Surjects _ A.order (Index ℵ₁) (Option (Shelf T))) :
    let _ := A.order
    ∃ W, Complete (pull A.projection T) W := by
  let _ := A.order
  intro _
  obtain ⟨s,e⟩ := s
  obtain ⟨b⟩ := Cardinal.eq.mp (level_card.trans (Cardinal.mk_ord_toType _).symm)
  let W : Listing (P × X) := fun i w x => ∃ y : Shelf T,
    (s (b i) (some y)).atCond w ∧ w.1 ≤ y.val.1 ∧ y.val.2 w.1 x
  have one (i) (p : P × X) (y : Shelf T) (d : (s (b i) (some y)).atCond p)
      (q : P × X) (l : q ≤ p) (x) (z : W i q x) :
      y.val.2 q.1 x := by
    obtain ⟨w,v,_,u⟩ := z
    have k := Option.some.inj ((e q).2.1 _ _ _ (Value.down _ l d) v)
    subst w
    exact u
  refine ⟨W,?_,?_⟩
  · rintro i p x ⟨y,d,k,g⟩
    have m := one i p y d
    have z := y.property
    refine ⟨?_,?_,fun l u => z.live ((A.base l).trans k) (m _ l _ u),
      fun l u v => z.chain ((A.base l).trans k) (m _ l _ u) (m _ l _ v)⟩
    · intro q r x l v u
      have o := (A.base l).trans k
      exact ⟨y,Value.down _ (v.trans l) d,(A.base v).trans o,z.down o (A.base v) (m _ l _ u)⟩
    intro q l j
    obtain ⟨r,b,x,t,w⟩ := z.dense q.1 ((A.base l).trans k) j
    exact ⟨(r,q.2),A.same b _,x,t,y,Value.down _ ((A.same b _).trans l) d,
      b.trans ((A.base l).trans k),w⟩
  intro p D a
  obtain ⟨v,l,F,j,w⟩ := old h c t r a
  let y : Shelf T := ⟨(v.1,F),j⟩
  obtain ⟨q,k,i,m⟩ := (Value.some_at ..).mp ((e v).2.2 (some y)) v le_rfl
  refine ⟨q,k.trans l,b.symm i,?_⟩
  intro r n x u
  exact ⟨y,by rw [b.apply_symm_apply]; exact Value.down _ n m,A.base (n.trans k),
    w r (n.trans k) x u⟩

end Forest

end
end PaperII.HighPath
