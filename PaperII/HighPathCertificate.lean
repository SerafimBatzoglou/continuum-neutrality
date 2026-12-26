import PaperII.HighPathPartial

/-!
# Transporting a list and its coloring

A complete list is needed only during specialization. Thereafter,
the literal bounded matrix uses the entry property alone. Both
entries and total coloring decisions pull through any projection.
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

def Solved (T : Input P) :=
  ∃ W A, Entries T W ∧ Coloring T W A

open Mix (Name)
variable {R : Type} [Preorder R] {U : Input R}

def Agrees (π : Projection R P) (U : Input R) (T : Input P) :=
  ∀ f r, (U f).atCond r ↔ (T f).atCond (π.proj r)

namespace Agrees
variable {π : Projection R P} (a : Agrees π U T)
include a

theorem entries (e : Entries T W) :
    Entries U (fun i => W i ∘ π.proj) := by
  constructor
  intro i p x s
  have d := e.entry _ _ _ s
  refine ⟨fun l k u => d.down (π.mono l) (π.mono k) u,?_,
    fun l u => (a ..).mpr (d.live (π.mono l) u),
    fun l u v h => (a ..).mpr (d.chain (π.mono l) u v h)⟩
  intro q l j
  obtain ⟨r,k,y,t,z⟩ := d.dense _ (π.mono l) j
  obtain ⟨w,b,c⟩ := π.lift _ _ k
  exact ⟨w,b,y,t,d.down (k.trans (π.mono l)) c z⟩

theorem survives (e : Entries T W) {u : R}
    (h : Survives U (fun i => W i ∘ π.proj) u x) :
    Survives T W (π.proj u) x := by
  refine ⟨(a ..).mp h.1,?_⟩
  intro j m q l v
  obtain ⟨r,k,d⟩ := π.lift u _ l
  exact h.2 j m r k ((e.entry _ _ _ v).down le_rfl d v)

theorem solved (z : Solved T) : Solved U := by
  obtain ⟨W,C,e,l⟩ := z
  refine ⟨_,fun q => C (π.proj q),a.entries e,?_,
    fun h => l.down (π.mono h),l.unique,
    fun r s k => l.separates (a.survives e r) (a.survives e s) ((a ..).mp k)⟩
  intro p x
  obtain ⟨q,b,n,g⟩ := l.dense (π.proj p) x
  obtain ⟨r,c,d⟩ := π.lift p _ b
  exact ⟨r,c,n,l.down d g⟩

theorem tree (v : TreeLaw T) : TreeLaw U := by
  refine ⟨fun l => (a ..).mpr (v.refl ((a ..).mp l)),
    fun l => (v.dom ((a ..).mp l)).imp (a ..).mpr (a ..).mpr,
    fun l => v.mono ((a ..).mp l),
    fun l k => (a ..).mpr (v.trans ((a ..).mp l) ((a ..).mp k)),
    fun l k => v.unique ((a ..).mp l) ((a ..).mp k),?_⟩
  intro p x l i b
  obtain ⟨q,k,y,d,g⟩ := v.pred ((a ..).mp l) i b
  obtain ⟨r,c,h⟩ := π.lift p _ k
  exact ⟨r,c,y,d,(a ..).mpr (g.down h)⟩

theorem reflects (v : TreeLaw U) (s : Function.Surjective π.proj) : TreeLaw T := by
  constructor
  · intro p x h
    obtain ⟨q,rfl⟩ := s p
    exact (a ..).mp (v.refl ((a ..).mpr h))
  · intro p x y h
    obtain ⟨q,rfl⟩ := s p
    exact (v.dom ((a ..).mpr h)).imp (a ..).mp (a ..).mp
  · intro p x y h
    obtain ⟨q,rfl⟩ := s p
    exact v.mono ((a ..).mpr h)
  · intro p x y z h k
    obtain ⟨q,rfl⟩ := s p
    exact (a ..).mp (v.trans ((a ..).mpr h) ((a ..).mpr k))
  · intro p x y z h k
    obtain ⟨q,rfl⟩ := s p
    exact v.unique ((a ..).mpr h) ((a ..).mpr k)
  · intro p x g i b
    obtain ⟨w,rfl⟩ := s p
    obtain ⟨q,k,y,t,d⟩ := v.pred ((a ..).mpr g) i b
    exact ⟨_,π.mono k,y,t,(a ..).mp d⟩

end Agrees

def pull (π : Projection R P) (T : Input P) : Input R := fun f => BooleanTest.pull π (T f)

theorem pulled (π : Projection R P) (T : Input P) : Agrees π (pull π T) T := fun _ _ => Iff.rfl

variable (v : TreeLaw T) (l : Complete T W)
abbrev action := Named.block (palette v l)

def Casts (u : Duo P Piece) (x : Node) (n : ℕ) :=
  let _ := (action v l).order
  ∃ F, Sound v W u.1 F ∧ (x,n) ∈ F ∧ u ≤ (u.1,Name.pure F)

theorem casts_down {u w : Duo P Piece} {n : ℕ}
    (b : (action v l).order.le w u) (e : Casts v l u x n) : Casts v l w x n := by
  let _ := (action v l).order
  obtain ⟨F,s,i,h⟩ := e
  exact ⟨F,s.down b.1,i,(action v l).restrict (le_trans b h)⟩

theorem casts_sound {u : Duo P Piece} {n m : ℕ} (e : Casts v l u x n) (h : Casts v l u y m) :
    (residual v W).Legal u.1 (x,n) (y,m) := by
  let _ := (action v l).order
  obtain ⟨F,s,i,j⟩ := e
  obtain ⟨E,t,k,b⟩ := h
  have all (p) (o : p ≤ u.1) :
      ∃ q ≤ p, (residual v W).Legal q (x,n) (y,m) := by
    obtain ⟨q,r,D,a⟩ := u.2.total p
    have d := r.trans o
    obtain ⟨f,z⟩ := j.2 q d D F a rfl q le_rfl (s.down d) ⟨_,i⟩
    obtain ⟨g,_⟩ := b.2 q d D E a rfl q le_rfl (t.down d) ⟨_,k⟩
    exact ⟨q,r,z _ (f i) _ (g k)⟩
  refine ⟨live s i,live t k,?_⟩
  intro p a z
  obtain ⟨q,d,g⟩ := all p a
  apply g.2.2 q le_rfl
  rcases z with h|⟨j,m,h|h⟩
  · exact .inl h
  · exact .inr ⟨j,m,.inl (Rel.down h d)⟩
  exact .inr ⟨j,m,.inr (Rel.down h d)⟩

theorem casts_dense (u : Duo P Piece) (a : Survives T W u.1 x) :
    let _ := (action v l).order
    ∃ w ≤ u, ∃ n, Casts v l w x n := by
  let _ := (action v l).order
  intro _
  obtain ⟨q,k,E,e⟩ := u.2.total u.1
  have ok : ∃ r ≤ q, ∃ F, Sound v W r F ∧ ((palette v l).le F E).atCond r := by
    by_cases h : ∃ r ≤ q, Sound v W r E
    · obtain ⟨r,d,s⟩ := h
      exact ⟨r,d,E,s,(palette v l).refl E r⟩
    exact ⟨q,le_rfl,∅,by simp [Sound],fun r d s _ => (h ⟨r,d,s⟩).elim⟩
  obtain ⟨r,d,F,s,z⟩ := ok
  obtain ⟨D,n,t,j,b⟩ := extend s (a.down (d.trans k))
  exact ⟨(r,Name.pure D),
    pure (d.trans k) (Value.down _ d e) ((palette v l).trans _ _ _ _ (subset l t j) z),
    n,D,t,b,le_rfl⟩

theorem serves : let _ := (action v l).order
    Solved (pull (action v l).projection T) := by
  let _ := (action v l).order
  intro _
  let π := (action v l).projection
  have a := pulled π T
  have h : Entries T W := ⟨l.entry⟩
  let A (u : Duo P Piece) (x : Node) (n : ℕ) :=
    Casts v l u x n ∨ n = 0 ∧ ∀ w ≤ u, ¬Survives T W w.1 x
  refine ⟨_,A,a.entries h,?_⟩
  constructor
  · intro u x
    by_cases b : ∃ w ≤ u, Survives T W w.1 x
    · obtain ⟨w,k,s⟩ := b
      obtain ⟨z,d,n,m⟩ := casts_dense v l w s
      exact ⟨z,d.trans k,n,.inl m⟩
    exact ⟨u,le_rfl,0,.inr ⟨rfl,fun w l i => b ⟨w,l,i⟩⟩⟩
  · intro u w x n k z
    exact z.imp (casts_down v l k) fun m => ⟨m.1,fun _ t => m.2 _ (t.trans k)⟩
  · rintro u x n m (b|b) (c|c)
    · by_contra ne
      exact (casts_sound v l b c).2.2 _ le_rfl (.inl ⟨rfl,ne⟩)
    · exact (c.2 u le_rfl (casts_sound v l b b).1).elim
    · exact (b.2 u le_rfl (casts_sound v l c c).1).elim
    exact b.1.trans c.1.symm
  intro u x y n i j k b c
  have X := b.resolve_right fun g => g.2 _ le_rfl (a.survives h i)
  have Y := c.resolve_right fun g => g.2 _ le_rfl (a.survives h j)
  by_contra ne
  exact (casts_sound v l X Y).2.2 _ le_rfl (.inr ⟨ne,rfl,.inl ((a ..).mp k)⟩)

end Forest

end
end PaperII.HighPath
