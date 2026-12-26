import Moore.PsiPins

/-!
# Local truth on cones and compatible decisions

Local identifies a Boolean value with a ground proposition on a cone.
A decision can fix an entire ground row of a graph. Different rows
can be decided on unrelated antichains.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
open Set

def Local (p : P) (x : Value P) (A : Prop) : Prop := ∀ q ≤ p, x.atCond q ↔ A

namespace Local
variable {x y : Value P} {A B : Prop} {q : P}

theorem down (h : Local p x A) (l : q ≤ p) : Local q x A := fun r k => h r (k.trans l)
theorem atP (h : Local p x A) : x.atCond p ↔ A := h p le_rfl
theorem of (h : Local p x A) (a : A) : x.atCond p := h.atP.mpr a
theorem get (h : Local p x A) (a : x.atCond p) : A := h.atP.mp a
theorem cast (h : Local p x A) (e : A ↔ B) : Local p x B := fun q l => (h q l).trans e
theorem const (p : P) (A : Prop) : Local p (Value.const P A) A := fun _ _ => Iff.rfl
theorem neg (h : Local p x A) : Local p xᶜ (¬A) :=
  fun q l => ⟨fun a b => a q le_rfl ((h q l).mpr b),fun a r k b => a ((h r (k.trans l)).mp b)⟩
theorem and (h : Local p x A) (e : Local p y B) : Local p (x ⊓ y) (A ∧ B) :=
  fun q l => and_congr (h q l) (e q l)
theorem left (h : Local p x A) (e : A → Local p y B) : Local p (x ⊓ y) (A ∧ B) := by
  by_cases a : A
  · exact h.and (e a)
  exact fun q l => iff_of_false (fun u => a ((h q l).mp u.1)) (fun v => a v.1)
theorem or (h : Local p x A) (e : Local p y B) : Local p (x ⊔ y) (A ∨ B) := by
  intro q l
  constructor
  · intro v
    obtain ⟨r,k,u⟩ := v q le_rfl
    exact (or_congr (h r (k.trans l)) (e r (k.trans l))).mp u
  · intro v r k
    exact ⟨r,le_rfl,(or_congr (h r (k.trans l)) (e r (k.trans l))).mpr v⟩
theorem imp (h : Local p x A) (e : Local p y B) : Local p (implies x y) (A → B) :=
  (h.neg.or e).cast imp_iff_not_or.symm
theorem iff (h : Local p x A) (e : Local p y B) : Local p (agree x y) (A ↔ B) :=
  ((h.imp e).and (e.imp h)).cast iff_iff_implies_and_implies.symm
theorem all {a : O} {f : O → Value P} {F : a.ToType → Prop}
    (h : ∀ i, Local p (f (grd _ i)) (F i)) : Local p (allO a f) (∀ i, F i) := by
  intro q l
  rw [allO_at]
  exact forall_congr' fun i => h i q l
theorem ex {a : O} {f : O → Value P} {F : a.ToType → Prop}
    (h : ∀ i, Local p (f (grd _ i)) (F i)) : Local p (exO a f) (∃ i, F i) := by
  intro q l
  constructor
  · intro a
    obtain ⟨r,k,i,t⟩ := (some_at ..).mp a q le_rfl
    exact ⟨i,(h i _ (k.trans l)).mp t⟩
  · rintro ⟨i,b⟩
    exact exO_at i.toOrd.property ((h i _ l).mpr b)
theorem allN {f : O → Value P} {F : ℕ → Prop} (h : ∀ i : ℕ, Local p (f i) (F i)) :
    Local p (allO ω f) (∀ i, F i) := by
  intro q l
  rw [all_num]
  exact forall_congr' fun i => h i q l
theorem exN {f : O → Value P} {F : ℕ → Prop} (h : ∀ i : ℕ, Local p (f i) (F i)) :
    Local p (exO ω f) (∃ i, F i) := by
  intro q l
  constructor
  · intro a
    obtain ⟨r,k,x,hx,t⟩ := ex_inst a
    obtain ⟨i,rfl⟩ := lt_omega0.mp hx
    exact ⟨i,(h i _ (k.trans l)).mp t⟩
  · rintro ⟨i,b⟩
    exact exO_at (natCast_lt_omega0 i) ((h i _ l).mpr b)

theorem lt (p : P) (x y : Level) : Local p (less (lv x) (lv y)) (x < y) :=
  fun _ _ => lv_ord _ _
theorem ltN (p : P) (x y : ℕ) : Local p (less x y) (x < y) :=
  fun _ _ => Nat.cast_lt
theorem eq (p : P) (x y : Level) : Local p (same (lv x) (lv y)) (x = y) :=
  fun _ _ => lv_inj.eq_iff
theorem eqN (p : P) (x y : ℕ) : Local p (same x y) (x = y) :=
  fun _ _ => Nat.cast_inj

theorem limit (p : P) (i : Level) : Local p (lim (lv i)) (Reading.Limit i) := by
  refine Local.and (Local.ex ?_) (Local.all ?_)
  · exact fun x => lt p x i
  · exact fun x => (lt p x i).imp (Local.ex fun y => (lt p x y).and (lt p y i))

end Local

universe u
structure Choice (P : Type) [Preorder P] (X : Type u) where
  pick : P → X → Prop
  down : ∀ {p q x}, q ≤ p → pick p x → pick q x
  one : ∀ {p x y}, pick p x → pick p y → x = y
  full : ∀ p, ∃ q ≤ p, ∃ x, pick q x

namespace Choice
variable {X : Type u} (D : Choice P X)

def holds (F : X → Prop) := Value.close fun p => ∃ x, D.pick p x ∧ F x

theorem local_at {x} (a : D.pick p x) (F : X → Prop) : Local p (D.holds F) (F x) := by
  intro q l
  constructor
  · intro b
    obtain ⟨r,k,y,g,f⟩ := b q le_rfl
    exact D.one g (D.down (k.trans l) a) ▸ f
  · exact fun f r k => ⟨r,le_rfl,x,D.down (k.trans l) a,f⟩

theorem choose (F : P → X → Prop) (many : ∀ p, ∃ q ≤ p, ∃ x, F q x)
    (down : ∀ ⦃p q x⦄, q ≤ p → F p x → F q x) :
    ∃ D : Choice P X, ∀ p x, D.pick p x → F p x := by
  obtain ⟨S,sub,anti,pred⟩ := Continuum.antichain {p | ∃ x, F p x}
  choose f ok using fun s : S => sub s.property
  let hits (p : P) (x : X) := ∃ s : S, p ≤ s.val ∧ f s = x
  have lower : ∀ {p q x}, q ≤ p → hits p x → hits q x := by
    rintro p q x l ⟨s,k,e⟩
    exact ⟨s,l.trans k,e⟩
  have one : ∀ {p x y}, hits p x → hits p y → x = y := by
    rintro p _ _ ⟨s,k,rfl⟩ ⟨t,l,rfl⟩
    exact congrArg f (Subtype.ext (by
      by_contra e
      exact anti s.property t.property e ⟨p,k,l⟩))
  have all (p : P) : ∃ q ≤ p, ∃ x, hits q x := by
    obtain ⟨q,k,a⟩ := many p
    obtain ⟨s,m,r,l,n⟩ := pred q a
    exact ⟨r,l.trans k,f ⟨s,m⟩,⟨s,m⟩,n,rfl⟩
  refine ⟨⟨hits,lower,one,all⟩,?_⟩
  rintro p _ ⟨s,k,rfl⟩
  exact down k (ok s)

end Choice

namespace Series
open Reading
variable {X : Type u} {a b c : O} {K : Key} {C : Iteration.Table P}
    (R : Series P X a b c K C) {i j : Level} {x y : X}

abbrev Scan := ℕ → ℕ → ℕ

def row (i : Level) : Choice P X :=
  ⟨R.stream.pick i,R.stream.lower,R.stream.same,R.stream.total i⟩

def obligation (δ j : Level) (p : P) (f : Scan) : Prop :=
  ∀ q ≤ p, ∀ x y, R.stream.pick j q x → R.stream.pick δ q y → j < δ →
    ProperPair a b R.hc (R.node x) (R.node y) (R.word y) C q →
    ∃ m, SoundMark C q m ∧ Mark.Ready m a b (R.node x) (R.node y) ∧
      Check.Passes (Check.table (Mark.guess m)) a b (R.node x) (R.chart x) (R.chart y) (R.word y) f

theorem scan_possible (δ j : Level) (p : P) : ∃ q ≤ p, ∃ f, R.obligation δ j q f := by
  by_cases h : ∃ q ≤ p, ∃ x y, R.stream.pick j q x ∧ R.stream.pick δ q y ∧ j < δ ∧
      ProperPair a b R.hc (R.node x) (R.node y) (R.word y) C q
  · obtain ⟨q,l,x,y,m,n,e,t⟩ := h
    obtain ⟨d,s,ready,pass⟩ := t.pins
    obtain ⟨f,g⟩ := (Check.passes_iff (hc := R.hc) (R.mono m n e)
      (R.good x) (R.good y)).mpr pass
    refine ⟨q,l,f,?_⟩
    intro r k u v a b _ _
    obtain rfl := R.stream.same a (R.stream.lower k m)
    obtain rfl := R.stream.same b (R.stream.lower k n)
    refine ⟨d,?_,ready,g⟩
    intro δ lt lim n x j
    obtain ⟨y,eq,a⟩ := s δ lt lim n x j
    exact ⟨y,eq,Value.down _ k a⟩
  exact ⟨p,le_rfl,fun _ _ => 0,fun q k x y a b e t => (h ⟨q,k,x,y,a,b,e,t⟩).elim⟩

theorem scans (δ j : Level) : ∃ D : Choice P Scan, ∀ p f, D.pick p f → R.obligation δ j p f :=
  Choice.choose _ (R.scan_possible δ j) (fun _ _ _ l e q k => e q (k.trans l))

def scanner (δ j : Level) := (R.scans δ j).choose

end Series

end
end Moore.PsiBool
