import Moore.PhiTree
import Moore.Square

/-!
# Descending branch names through a complete projection

Two larger conditions with the same reduction form a condition of the
pullback square. Splits over a common reduction would yield an uncountable
antichain there. A condition without such a split gives a path name in
the smaller order by taking images of decisions. This is the relative
square-ccc lemma for arbitrary Boolean names of trees on ω₁ × ω₁.
-/

namespace Moore.PhiTree

open Moore.Branches Moore.FS Moore.Fiber
open Set Cardinal
open Continuum (Value CCC)

variable {P Q : Type} [Preorder P] [Preorder Q]
  {T : Input P} {U : Input Q} {π : P → Q}

structure Factors (T : Input P) (U : Input Q) (π : P → Q) : Prop where
  project : Project π
  values : ∀ l p, (T l).atCond p ↔ (U l).atCond (π p)

namespace Factors

variable (f : Factors T U π)

theorem live (f : Factors T U π) {p x} : Live T p x ↔ Live U (π p) x :=
  f.values (.inl x) p

theorem rel (f : Factors T U π) {p x y} : Rel T p x y ↔ Rel U (π p) x y :=
  f.values (.inr (x,y)) p

theorem tree (f : Factors T U π) (onto : Function.Surjective π) (h : TreeLaw T) : TreeLaw U := by
  constructor
  · intro q x m
    obtain ⟨p,rfl⟩ := onto q
    exact f.rel.mp (h.refl (f.live.mpr m))
  · intro q x y m
    obtain ⟨p,rfl⟩ := onto q
    exact (h.dom (f.rel.mpr m)).imp f.live.mp f.live.mp
  · intro q x y m
    obtain ⟨p,rfl⟩ := onto q
    exact h.mono (f.rel.mpr m)
  · intro q x y z u v
    obtain ⟨p,rfl⟩ := onto q
    exact f.rel.mp (h.trans (f.rel.mpr u) (f.rel.mpr v))
  · intro q x y z u v e
    obtain ⟨p,rfl⟩ := onto q
    exact h.unique (f.rel.mpr u) (f.rel.mpr v) e
  · intro q x m i le
    obtain ⟨p,rfl⟩ := onto q
    obtain ⟨r,l,y,he,hy⟩ := h.pred (f.live.mpr m) i le
    exact ⟨π r,f.project.mono l,y,he,f.rel.mp hy⟩

theorem lift_path (f : Factors T U π) {L : Decision Q} {b : P}
    (d : Path U (π b) L) : Path T b (L ∘ π) where
  down u v h := d.down (f.project.mono u) (f.project.mono v) h
  dense p l i := by
    obtain ⟨r,u,x,e,hx⟩ := d.dense _ (f.project.mono l) i
    obtain ⟨q,v,hq⟩ := f.project.lift _ _ u
    exact ⟨q,v,x,e,show L (π q) x by rw [hq]; exact hx⟩
  live l hx := f.live.mpr (d.live (f.project.mono l) hx)
  chain l hx hy e := f.rel.mpr (d.chain (f.project.mono l) hx hy e)

def Fixed (π : P → Q) (D : Decision P) (p : P) : Prop :=
  ∀ r ≤ p, ∀ s ≤ p, π r = π s → ∀ x y, D r x → D s y → x.1 = y.1 → x = y

theorem fixed (f : Factors T U π) (h : TreeLaw U) (sq : CCC (Double π))
    {b : P} {D : Decision P} (d : Path T b D) :
    ∃ p ≤ b, Fixed π D p := by
  classical
  by_contra hn
  have split (q) (l : q ≤ b) : ∃ w : Double π, w.val.1 ≤ q ∧ w.val.2 ≤ q ∧
      ∃ x y, D w.val.1 x ∧ D w.val.2 y ∧ x.1 = y.1 ∧ x ≠ y := by
    have no : ¬Fixed π D q := fun e => hn ⟨q,l,e⟩
    unfold Fixed at no
    push Not at no
    obtain ⟨r,u,s,v,e,m⟩ := no
    exact ⟨⟨(r,s),e⟩,u,v,m⟩
  choose q l z hz dz using d.dense b le_rfl
  choose w u v x y dx dy he ne using fun i => split (q i) (l i)
  obtain ⟨i,j,out,t,a,c⟩ := compatible_outside sq w (fun i => Iic (x i).1)
    (fun i => segment_countable _)
  have lt : (x i).1 < j := lt_of_not_ge out
  have left := (a.1.trans (u i)).trans (l i)
  have right := (a.2.trans (v i)).trans (l i)
  have xz := d.chain left (d.down ((u i).trans (l i)) a.1 (dx i))
    (d.down (l j) (c.1.trans (u j)) (dz j)) (by rw [hz]; exact lt.le)
  have yz := d.chain right (d.down ((v i).trans (l i)) a.2 (dy i))
    (d.down (l j) (c.2.trans (v j)) (dz j)) (by rw [hz,← he]; exact lt.le)
  have yz' := f.rel.mp yz
  rw [← t.property] at yz'
  exact ne i (h.unique (f.rel.mp xz) yz' (he i))

theorem descend (f : Factors T U π) (h : TreeLaw U) (sq : CCC (Double π))
    {b : P} {D : Decision P} (d : Path T b D) :
    ∃ p ≤ b, ∃ W : Decision Q, Path U (π p) W ∧ ∀ q ≤ p, ∀ x, D q x → W (π q) x := by
  obtain ⟨p,hp,fix⟩ := f.fixed h sq d
  let W (t : Q) (x : Node) := ∃ q ≤ p, π q = t ∧ D q x
  refine ⟨p,hp,W,?_,fun q l x m => ⟨q,l,rfl,m⟩⟩
  constructor
  · rintro _ s x _ l ⟨q,u,rfl,hx⟩
    obtain ⟨r,v,he⟩ := f.project.lift _ _ l
    exact ⟨r,v.trans u,he,d.down (u.trans hp) v hx⟩
  · intro t l i
    obtain ⟨q,u,rfl⟩ := f.project.lift _ _ l
    obtain ⟨r,v,x,e,m⟩ := d.dense q (u.trans hp) i
    exact ⟨π r,f.project.mono v,x,e,r,v.trans u,rfl,m⟩
  · rintro _ x _ ⟨q,u,rfl,m⟩
    exact f.live.mp (d.live (u.trans hp) m)
  · rintro _ x y _ ⟨q,u,rfl,m⟩ ⟨r,v,e,n⟩ le
    apply (U (.inr (x,y))).regular
    intro t lt
    obtain ⟨s,ls,es⟩ := f.project.lift q _ lt
    obtain ⟨w,lw,z,ez,dz⟩ := d.dense s (ls.trans (u.trans hp)) y.1
    have ge : π w ≤ π r := by rw [e]; exact (f.project.mono (lw.trans ls))
    obtain ⟨a,la,ea⟩ := f.project.lift r _ ge
    have eq := fix w ((lw.trans ls).trans u) a (la.trans v) ea.symm z y dz
      (d.down (v.trans hp) la n) ez
    subst z
    refine ⟨π w,es ▸ f.project.mono lw,f.rel.mp ?_⟩
    exact d.chain ((lw.trans ls).trans (u.trans hp))
      (d.down (u.trans hp) (lw.trans ls) m) dz le

theorem lift_complete (f : Factors T U π) (h : TreeLaw U) (sq : CCC (Double π))
    {L : Listing Q} (good : Complete U L) :
    Complete T (fun i => L i ∘ π) where
  entry i p x e := f.lift_path (good.entry i (π p) x e)
  cover b D d := by
    obtain ⟨p,hp,W,path,down⟩ := f.descend h sq d
    obtain ⟨s,l,i,listed⟩ := good.cover (π p) W path
    obtain ⟨r,v,e⟩ := f.project.lift p _ l
    refine ⟨r,v.trans hp,i,?_⟩
    intro q u x m
    exact listed _ (e ▸ f.project.mono u) x (down _ (u.trans v) _ m)

end Factors

/-- The external small-forcing hypothesis, in terms of names for trees
and local exhaustion by a list. -/
def SmallForcingBound :=
  ∀ (P : Type) [Preorder P], #P ≤ ℵ₁ → CCC P →
    ∀ T : Input P, TreeLaw T → ∃ L, Complete T L

/-- Application to an arbitrary prefix. No branch-preservation property
of the rearranged iteration is assumed. -/
theorem prefix_bound (small : SmallForcingBound)
    {I : Type} [LinearOrder I] [WellFoundedLT I] {D : Plan I Label} {B : Set I}
    (nice : Nice D) (b : Closed D B) (steps : ∀ i ∈ B, LocalStep D (B ∩ Iio i) i)
    (T : Input (Cond D B)) (h : TreeLaw T) :
    ∃ L, Complete T L ∧ (residual h L).SmallChains := by
  have cc := (local_quotient_powers (closed_empty D) b (empty_subset _) steps).ccc
  obtain ⟨A,ab,a,size,cca,U,eq⟩ := capture nice labels_small b cc fields_small T
  have sq := (local_quotient_powers a b ab steps).square a
  have f : Factors T U (restrictTo a) := ⟨project a ab,eq⟩
  have onto : Function.Surjective (restrictTo (B := B) a) :=
    fun p => ⟨incl ab p,restrict_incl a ab p⟩
  have hu := f.tree onto h
  obtain ⟨L,good⟩ := small _ size cca U hu
  have done := f.lift_complete hu sq good
  exact ⟨_,done,done.residual_small h cc⟩

end Moore.PhiTree
