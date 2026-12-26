import PaperII.HighPathCoarse

/-!
# Listing over a rectangle
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rectangle
open Moore Moore.Branches Moore.PhiTree Cardinal
variable {R : Type} [Preorder R] {I : Type} {p q : P}
  {T : Input R} {r s : R} {κ : K}

namespace Gate
variable {g : Gate P R}
  {D : Decision (R × Label P I X)} {u v : R × Label P I X} {a b : Label P I X}

open Forest (Shelf)

theorem lists (g : Gate P R) (h : TreeLaw T) (t : Neutral.Local.Traces P) (r : SplitReady P κ)
    (s : @Iteration.Surjects _ (g.order I X) (Index ℵ₁) (Option (Shelf T))) :
    let _ := (g.order I X)
    ∃ W, Complete (Forest.pull (g.fst I X) T) W := by
  let _ := (g.order I X)
  intro _
  obtain ⟨s,e⟩ := s
  obtain ⟨b⟩ := Cardinal.eq.mp (level_card.trans (Cardinal.mk_ord_toType _).symm)
  let W : Listing (R × Label P I X) := fun i w x => ∃ y : Shelf T,
    (s (b i) (some y)).atCond w ∧ w.1 ≤ y.val.1 ∧ y.val.2 w.1 x
  have one (i) (p : R × Label P I X) (y : Shelf T) (d : (s (b i) (some y)).atCond p)
      (q : R × Label P I X) (l : q ≤ p) (x) (z : W i q x) :
      y.val.2 q.1 x := by
    obtain ⟨w,v,_,u⟩ := z
    have k := Option.some.inj ((e q).2.1 _ _ _ (Value.down _ l d) v)
    subst w
    exact u
  refine ⟨W,?_,?_⟩
  · rintro i p x ⟨y,d,k,_⟩
    have m := one i p y d
    have z := y.property
    refine ⟨?_,?_,fun l u => z.live (l.1.trans k) (m _ l _ u),
      fun l u v => z.chain (l.1.trans k) (m _ l _ u) (m _ l _ v)⟩
    · intro q r x l v u
      have o := l.1.trans k
      exact ⟨y,Value.down _ (v.trans l) d,v.1.trans o,z.down o v.1 (m _ l _ u)⟩
    intro q l j
    obtain ⟨r,b,x,t,w⟩ := z.dense q.1 (l.1.trans k) j
    exact ⟨(r,q.2),(show (r,q.2) ≤ q from ⟨b,fun _ _ _ _ m => m⟩),x,t,y,Value.down _ (((show (r,q.2) ≤ q from ⟨b,fun _ _ _ _ m => m⟩)).trans l) d,
      b.trans (l.1.trans k),w⟩
  intro p D a
  obtain ⟨v,l,F,j,w⟩ := old h a t r
  let y : Shelf T := ⟨(v.1,F),j⟩
  obtain ⟨q,k,i,m⟩ := (Value.some_at ..).mp ((e v).2.2 (some y)) v le_rfl
  refine ⟨q,k.trans l,b.symm i,?_⟩
  intro r n x u
  exact ⟨y,by rw [b.apply_symm_apply]; exact Value.down _ n m,(n.trans k).1,
    w r (n.trans k) x u⟩



end Gate

structure Dense (P R : Type) [Preorder P] [Preorder R] where
  map : P → R
  iff : ∀ p q, map p ≤ map q ↔ p ≤ q
  dense : ∀ r, ∃ p, map p ≤ r

namespace Dense
variable {e : Dense P R} {U : Input P} {x : Node} {W : Listing P}

theorem mono (e : Dense P R) : Monotone e.map := fun _ _ => (e.iff ..).mpr

def listed (e : Dense P R) (W : Listing P) : Listing R := fun i r x =>
  ∀ s ≤ r, ∃ p, e.map p ≤ s ∧ W i p x

def Links (e : Dense P R) (U : Input P) (T : Input R) :=
  ∀ f p, (U f).atCond p ↔ (T f).atCond (e.map p)

theorem first (a : e.Links U T) (h : TreeLaw U) : TreeLaw T := by
  have rel {r x y} (k : Rel T r x y) {p} (l : e.map p ≤ r) :
      Rel U p x y := (a ..).mpr (k.down l)
  constructor
  · intro r x k
    apply Value.regular
    intro s l
    obtain ⟨p,d⟩ := e.dense s
    exact ⟨_,d,(a ..).mp (h.refl ((a ..).mpr (k.down (d.trans l))))⟩
  · intro r x y k
    constructor <;> apply Value.regular <;> intro s l <;>
      obtain ⟨p,d⟩ := e.dense s <;>
      have m := h.dom (rel k (d.trans l))
    · exact ⟨_,d,(a ..).mp m.1⟩
    exact ⟨_,d,(a ..).mp m.2⟩
  · intro r x y k
    obtain ⟨p,d⟩ := e.dense r
    exact h.mono (rel k d)
  · intro r x y z k f
    apply Value.regular
    intro s l
    obtain ⟨p,d⟩ := e.dense s
    exact ⟨_,d,(a ..).mp (h.trans (rel k (d.trans l)) (rel f (d.trans l)))⟩
  · intro r x y z k f
    obtain ⟨p,d⟩ := e.dense r
    exact h.unique (rel k d) (rel f d)
  intro r x k i l
  obtain ⟨p,d⟩ := e.dense r
  obtain ⟨q,b,y,v,z⟩ := h.pred ((a ..).mpr (k.down d)) i l
  exact ⟨_,(e.mono b).trans d,y,v,(a ..).mp z⟩

theorem listed_at (w : Complete U W) {i : Level} (u : W i p x) : e.listed W i (e.map p) x := by
  intro r l
  obtain ⟨q,k⟩ := e.dense r
  exact ⟨q,k,(w.entry _ _ _ u).down le_rfl ((e.iff ..).mp (k.trans l)) u⟩

theorem complete (a : e.Links U T) (w : Complete U W) : Complete T (e.listed W) := by
  constructor
  · intro i r x k
    constructor
    · exact fun _ l d s v => d s (v.trans l)
    · intro s b j
      obtain ⟨p,l,u⟩ := k s b
      obtain ⟨q,d,y,h,m⟩ := (w.entry _ _ _ u).dense p le_rfl j
      exact ⟨_,(e.mono d).trans l,y,h,listed_at w m⟩
    · intro s y _ m
      apply Value.regular
      intro v l
      obtain ⟨p,b,u⟩ := m v l
      exact ⟨_,b,(a ..).mp ((w.entry _ _ _ u).live le_rfl u)⟩
    intro s y z _ h k d
    apply Value.regular
    intro v l
    obtain ⟨p,b,u⟩ := h v l
    obtain ⟨q,t,d'⟩ := k _ (b.trans l)
    have o := (e.iff ..).mp t
    have f := w.entry _ _ _ u
    exact ⟨_,t.trans b,(a ..).mp (f.chain o (f.down le_rfl o u) d' d)⟩
  intro r D h
  obtain ⟨p,l⟩ := e.dense r
  let E : Decision P := fun p x => D (e.map p) x
  have j : Path U p E := by
    refine ⟨fun u v => h.down ((e.mono u).trans l) (e.mono v),?_,
      fun u k => (a ..).mpr (h.live ((e.mono u).trans l) k),
      fun u k m d => (a ..).mpr (h.chain ((e.mono u).trans l) k m d)⟩
    intro q k i
    obtain ⟨s,b,x,m,g⟩ := h.dense _ ((e.mono k).trans l) i
    obtain ⟨t,d⟩ := e.dense s
    exact ⟨t,(e.iff ..).mp (d.trans b),x,m,h.down (b.trans ((e.mono k).trans l)) d g⟩
  obtain ⟨q,k,i,g⟩ := w.cover _ _ j
  refine ⟨_,(e.mono k).trans l,i,?_⟩
  intro s d x m t b
  obtain ⟨z,u⟩ := e.dense t
  exact ⟨z,u,g z ((e.iff ..).mp (u.trans (b.trans d))) x
    (h.down (d.trans ((e.mono k).trans l)) (u.trans b) m)⟩

end Dense

end Rectangle

end
end PaperII.HighPath
