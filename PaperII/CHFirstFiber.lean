import PaperII.CHFirstInput
/-! # Local ground decisions on the full mixed order

A history below a condition is a stem which every further decision
extends. Any two histories at one condition agree on their common
interval. Coverage is dense even before any preservation argument.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} {e : Mix.Coding T.system E}

def Fiber {T : Task P a b c} (_e : Mix.Coding T.system E) := P × Option E

namespace Fiber

instance : Preorder (Fiber e) := e.order
instance [Nonempty P] : Nonempty (Fiber e) := inferInstanceAs (Nonempty (P × Option E))

def pair (u : Fiber e) : P × Option E := u
def base (u : Fiber e) : P := u.pair.1
def letter (u : Fiber e) : Option E := u.pair.2
def shift (u : Fiber e) (p : P) : Fiber e := (p,u.letter)
def lift (e : Mix.Coding T.system E) (p : P) : Fiber e := (p,none)

variable {u v : Fiber e} {p : P} {s t : Stem a b c} {x : Label a b c}

theorem base_le (h : v ≤ u) : v.base ≤ u.base := h.1

theorem shift_le (h : p ≤ u.base) : u.shift p ≤ u := e.law.same h _

def projection (e : Mix.Coding T.system E) : Projection (Fiber e) P where
  proj := base
  mono _ _ := base_le
  lift u q h := ⟨u.shift q,shift_le h,le_rfl⟩

def selects (u : Fiber e) (p : P) (x : Label a b c) : Prop := ((e.name u.letter).val x).atCond p

theorem choose (u : Fiber e) (p : P) : ∃ q ≤ p, ∃ x, u.selects q x :=
  (e.name u.letter).total p

def History (u : Fiber e) (s : Stem a b c) : Prop :=
  ∀ p ≤ u.base, ∀ x, u.selects p x → (T.active x).atCond p ∧ refines x (some s)

theorem History.down (h : u.History s) (l : v ≤ u) : v.History s := by
  intro p g x k
  have ry (r : P) (m : r ≤ p) : ∃ w ≤ r, (T.active x).atCond w ∧ refines x (some s) := by
    obtain ⟨w,b,y,d⟩ := u.choose r
    have z := b.trans (m.trans g)
    obtain ⟨ay,f⟩ := h w (z.trans (base_le l)) y d
    have xy := l.2 w z x y (Value.down _ (b.trans m) k) d
    obtain ⟨ax,r⟩ := (T.le_at ..).mp xy w le_rfl ay
    obtain ⟨j,a,q⟩ := f s rfl
    obtain ⟨i,bx,lij⟩ := r j a
    exact ⟨w,b,ax,fun j e => ⟨i,bx,Option.some.inj e ▸ lij.trans q⟩⟩
  exact ⟨Value.regular _ (fun r m => (ry r m).imp (fun _ b => ⟨b.1,b.2.1⟩)),
    (ry p le_rfl).choose_spec.2.2⟩

theorem History.decide (h : u.History s) (p : P) (g : p ≤ u.base) :
    ∃ r ≤ p, ∃ t : Stem a b c, u.selects r (some t) ∧ (T.active (some t)).atCond r ∧ t ≤ s := by
  obtain ⟨r,l,x,m⟩ := u.choose p
  obtain ⟨k,z⟩ := h _ (l.trans g) x m
  obtain ⟨t,rfl,d⟩ := z s rfl
  exact ⟨r,l,t,m,k,d⟩

theorem History.agree (h : u.History s) (k : u.History t) (i : I) (l : i ≤ s.top)
    (m : i ≤ t.top) : s.rows i = t.rows i := by
  obtain ⟨r,z,x,d,_,b⟩ := h.decide _ le_rfl
  obtain ⟨y,j,f⟩ := (k _ z _ d).2 t rfl
  cases Option.some.inj j
  exact (b.2 i l).symm.trans (f.2 i m)

theorem History.active (h : u.History s) : (T.active (some s)).atCond u.base := by
  apply Value.regular
  intro p g
  obtain ⟨r,l,t,_,k,b⟩ := h.decide _ g
  refine ⟨r,l,(T.active_at ..).mpr ?_⟩
  intro δ d lim
  rw [T.local_test δ s.rows t.rows (fun i v => (b.2 i (v.trans d)).symm)]
  exact (T.active_at ..).mp k δ (d.trans b.1) lim

theorem extend {X : Set c.ToType} (u : Fiber e) (h : X.Countable) :
    ∃ v ≤ u, ∃ s : Stem a b c, v.History s ∧ X ⊆ s.node s.top := by
  obtain ⟨p,l,x,d⟩ := u.choose u.base
  obtain ⟨q,m,s,k,r,sub⟩ := T.advance x p h
  obtain ⟨z,hz⟩ := e.full (Mix.Name.pure (some s))
  let v : Fiber e := (q,z)
  have fixed (w : P) (y : Label a b c) (a : v.selects w y) : some s = y := by
    change ((e.name z).val y).atCond w at a
    rw [hz] at a
    exact a
  refine ⟨v,⟨m.trans l,?_⟩,s,?_,sub⟩
  · intro w g y t b f
    cases fixed w y b
    cases (e.name u.letter).single w x t (Value.down _ (g.trans m) d) f
    exact Value.down _ g k
  intro w g y b
  cases fixed w y b
  exact ⟨Value.down _ g r,fun _ h => ⟨s,rfl,Option.some.inj h ▸ le_rfl⟩⟩

def Pick (u : Fiber e) (i : I) (r : Row c) : Prop :=
  ∃ s, u.History s ∧ i ≤ s.top ∧ s.rows i = r

variable {i j : I} {r w : Row c}

theorem Pick.down (h : u.Pick i r) (l : v ≤ u) : v.Pick i r := by
  obtain ⟨s,k,d,f⟩ := h
  exact ⟨s,k.down l,d,f⟩

theorem Pick.same (h : u.Pick i r) (k : u.Pick i w) : r = w := by
  obtain ⟨s,hs,x,rfl⟩ := h
  obtain ⟨t,ht,y,rfl⟩ := k
  exact hs.agree ht i x y

theorem Pick.node (h : u.Pick i r) : Node a b r.node := by
  obtain ⟨s,hs,x,rfl⟩ := h
  exact s.good i x

theorem Pick.ahead (h : u.Pick i r) (k : u.Pick j w) (l : i < j) :
    Compact.Ahead a b r.node w.node := by
  obtain ⟨t,ht,y,rfl⟩ := k
  cases h.same ⟨t,ht,l.le.trans y,rfl⟩
  exact t.strict j y i l

theorem Pick.cont (h : u.Pick i r) (l : Limit i) (x : c.ToType) (m : x ∈ r.node) :
    ∃ j < i, ∃ w, u.Pick j w ∧ x ∈ w.node := by
  obtain ⟨s,hs,y,rfl⟩ := h
  obtain ⟨j,g,b⟩ := s.cont i y l x m
  exact ⟨j,g,s.rows j,⟨s,hs,g.le.trans y,rfl⟩,b⟩

theorem cover (u : Fiber e) (x : c.ToType) :
    ∃ v ≤ u, ∃ i r, v.Pick i r ∧ x ∈ r.node := by
  obtain ⟨v,l,s,h,k⟩ := u.extend (countable_singleton x)
  exact ⟨v,l,s.top,s.rows s.top,⟨s,h,le_rfl,rfl⟩,k (mem_singleton _)⟩


/-- Totality of the prefix including this step implies density of every
index. A bounded sequence over countably many ground rows cannot cover c. -/
theorem tall (h : Total (Fiber e)) (u : Fiber e) (i : I) :
    ∃ v ≤ u, ∃ r, v.Pick i r := by
  by_contra no
  have : Countable (Iio i) := (Branches.initial_countable i).to_subtype
  let H (j : Iio i) := {p : Fiber e | (∃ r, p.Pick j.val r) ∨
    ∀ v ≤ p, ¬∃ r, v.Pick j.val r}
  have dense (j) : Dense (H j) := by
    intro p
    by_cases m : ∃ v ≤ p, ∃ r, v.Pick j.val r
    · obtain ⟨v,g,b⟩ := m
      exact ⟨v,g,Or.inl b⟩
    exact ⟨p,le_rfl,Or.inr (fun v l t => m ⟨v,l,t⟩)⟩
  obtain ⟨q,l,d⟩ := together h H dense u
  let Y (j : Iio i) := {x | ∃ r, q.Pick j.val r ∧ x ∈ r.node}
  have cy (j : Iio i) : (Y j).Countable := by
    by_cases g : ∃ r, q.Pick j.val r
    · obtain ⟨r,k⟩ := g
      apply k.node.small.mono
      rintro _ ⟨w,e,m⟩
      rwa [k.same e]
    exact (show Y j = ∅ from Set.eq_empty_of_forall_notMem
      (fun _ e => g ⟨e.choose,e.choose_spec.1⟩)) ▸ countable_empty
  obtain ⟨x,bx⟩ := Game.count_bound T.cuts.sizes.largeC (countable_iUnion cy)
  obtain ⟨v,k,j,r,⟨s,hs,n,rfl⟩,m⟩ := q.cover x
  have lt : j < i := lt_of_not_ge fun a => no ⟨v,k.trans l,_,s,hs,a.trans n,rfl⟩
  obtain ⟨y,g,f⟩ := d ⟨j,lt⟩
  have pick : v.Pick j (s.rows j) := ⟨s,hs,n,rfl⟩
  rcases g with ⟨w,g⟩|g
  · have t := g.down f
    exact lt_irrefl _ (bx x (mem_iUnion.mpr ⟨⟨j,lt⟩,w,t,(pick.same (t.down k)) ▸ m⟩))
  exact g _ (k.trans f) ⟨_,pick⟩

def rowChoice (h : Total (Fiber e)) (i : I) : PsiBool.Choice (Fiber e) (Row c) :=
  ⟨fun p => p.Pick i,fun l h => h.down l,fun h k => h.same k,fun p => tall h p i⟩

end Fiber
end
end PaperII.CHFirst
