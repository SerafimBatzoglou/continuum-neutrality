import Neutral.BExhaust
/-! Stable choices of first color occurrences and bounds. Minimizing
over all refinements makes these choices stable below a condition. -/
namespace Neutral.BName
open Moore Moore.Branches Moore.PhiTree Set
open Continuum (Value CCC)
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {T : Input P}
  {f : P → Node → ℕ → Prop} {p q : P} {t x y z : Node} {n : ℕ}

structure First (T : Input P) (f : P → Node → ℕ → Prop) (p : P) (t x : Node) : Prop where
  cone : Cone T f p t x
  least : ∀ q ≤ p, ∀ v, Cone T f q v x → t.1 ≤ v.1

theorem First.down (B : BColor T f) (a : First T f p t x) (l : q ≤ p) : First T f q t x :=
  ⟨a.cone.down B l,fun _ k => a.least _ (k.trans l)⟩

theorem first (u : TreeLaw T) (B : BColor T f) (l : Live T p x) :
    ∃ q ≤ p, ∃ t, First T f q t x := by
  obtain ⟨r,b,n,m⟩ := B.dense p x
  let S : Set Level := {i | ∃ q ≤ r, ∃ v : Node, v.1 = i ∧ Cone T f q v x}
  have ne : S.Nonempty := ⟨_,r,le_rfl,x,rfl,u.refl (l.down b),n,m,m⟩
  obtain ⟨i,⟨q,h,t,rfl,a⟩,c⟩ := wellFounded_lt.has_min S ne
  exact ⟨q,h.trans b,t,a,fun s k v d => not_lt.mp (c _ ⟨s,k.trans h,v,rfl,d⟩)⟩

theorem First.same (u : TreeLaw T) (B : BColor T f) (a : First T f p t x)
    (b : First T f p z y) (r : Rel T p x y) (v : f p x n) (w : f p y n) : t = z := by
  have paint {i j} (d : Cone T f p i j) (h : f p j n) : f p i n := by
    obtain ⟨m,e,g⟩ := d.tint
    exact B.single g h ▸ e
  have d := u.trans a.cone.rel r
  have l := b.least p le_rfl t ⟨d,n,paint a.cone v,w⟩
  have e := u.compare b.cone.rel r (l.trans (u.mono a.cone.rel))
  exact u.unique d b.cone.rel (le_antisymm (a.least p le_rfl z
    ⟨e,n,paint b.cone w,v⟩) l)

def Stops (T : Input P) (f : P → Node → ℕ → Prop) (p : P) (t : Node) (i : Level) :=
  ∀ q ≤ p, ∀ y, Cone T f q t y → y.1 ≤ i

def LimitAt (e : Level ≃ Node) (T : Input P) (f : P → Node → ℕ → Prop)
    (p : P) (t : Node) (i : Level) :=
  (Stops T f p t i ∧ ∀ q ≤ p, ∀ j, Stops T f q t j → i ≤ j) ∨
    (i = e.symm t ∧ ∀ q ≤ p, ∀ j, ¬ Stops T f q t j)

variable {e : Level ≃ Node} {i j : Level}

theorem LimitAt.down (a : LimitAt e T f p t i) (l : q ≤ p) : LimitAt e T f q t i :=
  a.imp (fun h => ⟨fun _ m => h.1 _ (m.trans l),fun _ m => h.2 _ (m.trans l)⟩)
    (fun h => ⟨h.1,fun _ m => h.2 _ (m.trans l)⟩)

theorem LimitAt.single (a : LimitAt e T f p t i) (b : LimitAt e T f p t j) : i = j := by
  rcases a with ⟨s,l⟩|⟨s,l⟩ <;> rcases b with ⟨u,v⟩|⟨u,v⟩
  · exact le_antisymm (l p le_rfl _ u) (v p le_rfl _ s)
  · exact (v p le_rfl _ s).elim
  · exact (l p le_rfl _ u).elim
  exact s.trans u.symm

theorem bound (e : Level ≃ Node) (T : Input P) (f : P → Node → ℕ → Prop) (p : P) (t) :
    ∃ q ≤ p, ∃ i, LimitAt e T f q t i := by
  let S := {i | ∃ q ≤ p, Stops T f q t i}
  by_cases h : S.Nonempty
  · obtain ⟨i,⟨q,l,a⟩,m⟩ := wellFounded_lt.has_min S h
    exact ⟨q,l,i,.inl ⟨a,fun r k j u => not_lt.mp (m j ⟨r,k.trans l,u⟩)⟩⟩
  exact ⟨p,le_rfl,_,.inr ⟨rfl,fun q l j a => h ⟨j,q,l,a⟩⟩⟩

theorem LimitAt.height (B : BColor T f) (d : Cone T f p t x)
    (h : LimitAt e T f p t i) (s : Survives T (entries e T f) p x) : x.1 ≤ i := by
  rcases h with ⟨b,_⟩|⟨rfl,a⟩
  · exact b p le_rfl x d
  by_contra! l
  apply s.2 _ l p le_rfl
  rw [entries,e.apply_symm_apply]
  intro q k j
  have z := a q k (max j x.1)
  unfold Stops at z
  push Not at z
  obtain ⟨r,b,y,v,w⟩ := z
  exact ⟨r,b,y,(le_max_left ..).trans w.le,v,
    Cone.le B (d.down B (b.trans k)) v ((le_max_right ..).trans w.le)⟩
end
end Neutral.BName
