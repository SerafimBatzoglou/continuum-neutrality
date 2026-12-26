import PaperII.HighPathOld

/-!
# A relative ccc order and a closed collapse over one prefix

For a rectangle the two upper orders share a prefix. Decisions
project to the first order by existentially forgetting the closed
coordinate. A linked tag will be used only at the end of a countable
descending sequence of closed labels.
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

structure Gate (P R : Type) [Preorder P] [Preorder R] where
  base : R → P
  mono : Monotone base
  lift : ∀ r p, p ≤ base r → ∃ s ≤ r, base s = p
  mark : R → Level → Prop
  marked : ∀ r, ∃ s ≤ r, ∃ i, mark s i
  lower : ∀ r p i, mark r i → p ≤ base r → ∃ s ≤ r, base s = p ∧ mark s i
  linked : ∀ r s i, base r = base s → mark r i → mark s i → Compatible r s
  thin : ∀ B : Set R, B.Pairwise Incompatible → ∀ p : P,
    ∃ q ≤ p, ∃ C : Set R, C.Countable ∧ ∀ r ∈ B, Compatible q (base r) → r ∈ C

abbrev Label (P I X : Type) [Preorder P] := Drop.Label P I X

namespace Gate
variable (g : Gate P R)

abbrev order (I X : Type) : Preorder (R × Label P I X) where
  le a b := a.1 ≤ b.1 ∧ Drop.Below (g.base a.1) a.2 b.2
  le_refl _ := ⟨le_rfl,fun _ _ _ _ h => h⟩
  le_trans _ _ _ l k := ⟨l.1.trans k.1,fun t h i x a =>
    l.2 t h _ _ (k.2 t (h.trans (g.mono l.1)) i x a)⟩

def fst (I X : Type) : @Projection _ _ (g.order I X) (inferInstance : Preorder R) := by
  let _ := g.order I X
  exact (⟨Prod.fst,fun _ _ l => l.1,fun v s h =>
    ⟨(s,v.2),⟨h,fun _ _ _ _ b => b⟩,le_rfl⟩⟩ : Projection (R × Label P I X) R)

def snd (I X : Type) : @Projection _ _ (g.order I X) (Drop.block P I X).order := by
  let _ := g.order I X
  let _ := (Drop.block P I X).order
  exact (⟨fun v => (g.base v.1,v.2),fun _ _ l => ⟨g.mono l.1,l.2⟩,by
    intro v y h
    obtain ⟨r,k,e⟩ := g.lift v.1 y.1 h.1
    refine ⟨(r,y.2),⟨k,?_⟩,?_⟩
    · change Drop.Below (g.base r) y.2 v.2
      rw [e]
      exact h.2
    change (g.base r,y.2) ≤ y
    rw [e]⟩ : Projection (R × Label P I X) (P × Label P I X))

abbrev Follows (T : Input R) (u : R × Label P I X) (D : Decision (R × Label P I X)) :=
  let _ := g.order I X
  Path (Forest.pull (g.fst I X) T) u D

def Old (T : Input R) (u : R × Label P I X) (D : Decision (R × Label P I X)) :=
  let _ := g.order I X
  ∃ v ≤ u, ∃ E, Path T v.1 E ∧ ∀ w ≤ v, ∀ x, D w x → E w.1 x

def routed (D : Decision (R × Label P I X)) (v : R × Label P I X) : Decision R :=
  let _ := g.order I X
  fun r x => ∃ b, (r,b) ≤ v ∧ D (r,b) x

variable {g} {D : Decision (R × Label P I X)} {u v : R × Label P I X} {a b : Label P I X}

theorem Follows.split (h : g.Follows T u D) (n : ¬ g.Old T u D) :
    let _ := g.order I X
    ∀ r a b, (r,a) ≤ u → (r,b) ≤ u →
      ∃ s ≤ r, ∃ a' b' x y, (s,a') ≤ (r,a) ∧ (s,b') ≤ (r,b) ∧
        D (s,a') x ∧ D (s,b') y ∧ x.1 = y.1 ∧ x ≠ y := by
  let _ := g.order I X
  intro _ r a b i j
  by_contra! bad
  let v := (r,a)
  let E := g.routed D v
  refine n ⟨v,i,E,?_,fun w k _ z => ⟨w.2,k,z⟩⟩
  have below {q t : R} (m : t ≤ q) (y : Label P I X) : (t,y) ≤ (q,y) :=
    ⟨m,fun _ _ _ _ e => e⟩
  constructor
  · rintro p q x _ l ⟨z,k,w⟩
    exact ⟨z,(below l _).trans k,h.down (k.trans i) (below l _) w⟩
  · intro p l x
    have k := below l a
    obtain ⟨w,m,y,e,f⟩ := h.dense _ (k.trans i) x
    exact ⟨w.1,m.1,y,e,w.2,m.trans k,f⟩
  · rintro p x _ ⟨z,k,e⟩
    exact h.live (k.trans i) e
  rintro p x y l ⟨z,k,e⟩ ⟨w,m,f⟩ le
  apply Value.regular
  intro q o
  have qr := o.trans l
  obtain ⟨s,t,d,dt,sd⟩ := h.dense _ ((below qr b).trans j) y.1
  have v' := t.trans (below qr b)
  have sp := t.1.trans o
  have eq := bad s.1 (sp.trans l) w s.2 y d ((below sp w).trans m) v'
    (h.down (m.trans i) (below sp w) f) sd dt.symm
  subst d
  have u' := (below sp z).trans k
  obtain ⟨r',u',d,dt,rd⟩ := h.dense _ (u'.trans i) y.1
  have rp := u'.1.trans sp
  have eq := bad r'.1 (rp.trans l) r'.2 s.2 d y (u'.trans ((below sp z).trans k))
    ((below u'.1 _).trans v') rd (h.down (v'.trans j) (below u'.1 _) sd) dt
  subst d
  exact ⟨r'.1,u'.1.trans t.1,h.chain (u'.trans ((below sp z).trans (k.trans i)))
    (h.down (k.trans i) (u'.trans (below sp _)) e) rd le⟩

end Gate

end Rectangle

end
end PaperII.HighPath
