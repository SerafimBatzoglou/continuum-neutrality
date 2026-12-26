import PaperII.HighPathGrowth

/-!
# Union and cap of a named master sequence

Different branches of the previous forcing can produce different
suprema of the successive lengths. Work densely at a single least
missing index. The size of the trace bounds all such indices.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame
open Neutral.Compact Ordinal
variable {P ι : Type} [Preorder P] {a b c : O} {K : Cuts a b c}
    {F : Field P c.ToType} {X Y : Set c.ToType} {p q : P} {ν : I}
    {s : Cuts.State a b c} {u : ℕ → Bool} {N : ℕ}

namespace Strand
open Neutral.Long
variable {d : Demand P K}
    {i j δ : I} {Z : Set c.ToType} {t r : P}

variable {A B : Rel P c} {x y : Path d}

variable {n m : ℕ}

structure Walk (U : ℕ → Path d) (p : P) (Y : Set c.ToType) : Prop where
  growth : ∀ n, ∃ z, ∀ t ≤ p, ∃ r ≤ t, Growth (U n) (U (n+1)) r z Y n
  covers : ∀ z ∈ Y, ∃ n, ∀ t ≤ p, ∃ r ≤ t, Growth (U n) (U (n+1)) r z Y n

def gather (U : ℕ → Path d) (p : P) : Rel P c :=
  fun t i X => t ≤ p ∧ ∃ n, (U n).node t i X

namespace Walk
variable {U : ℕ → Path d} (w : Walk U p Y)
include w

theorem step (n : ℕ) : Ext (U (n+1)).node (U n).node p := by
  obtain ⟨_,g⟩ := w.growth n
  intro t h i X x
  apply (U _).regular
  intro q k
  obtain ⟨r,u,v⟩ := g _ (k.trans h)
  exact ⟨_,u,v.more _ le_rfl _ _ ((U n).laws.down (u.trans k) x)⟩

theorem down (v : n ≤ m) : Ext (U m).node (U n).node p := by
  induction v with
  | refl => exact fun _ _ _ _ => id
  | step l h => exact (w.step _).chain h

omit w in
theorem inside (U : ℕ → Path d) (p : P) (n) : Ext (gather U p) (U n).node p :=
  fun _ h _ _ x => ⟨h,n,x⟩

theorem core : Core d (gather U p) := by
  have sp : Spine K (gather U p) := by
    constructor
    · rintro _ _ _ _ k ⟨v,n,z⟩
      exact ⟨k.trans v,n,(U _).laws.down k z⟩
    · rintro _ _ _ _ ⟨k,n,x⟩ ⟨_,m,y⟩
      exact (U (max n m)).laws.one (w.down (le_max_left n m) _ k _ _ x)
        (w.down (le_max_right n m) _ k _ _ y)
    · rintro _ _ _ ⟨_,n,x⟩
      exact (U n).laws.shape x
    · rintro _ _ _ _ _ ⟨k,n,x⟩ ⟨_,m,y⟩
      exact (U (max n m)).laws.strict (w.down (le_max_left n m) _ k _ _ x)
        (w.down (le_max_right n m) _ k _ _ y)
    rintro _ _ _ ⟨k,n,x⟩ j l
    obtain ⟨q,v,X,z⟩ := (U n).laws.fill x _ l
    exact ⟨q,v,X,v.trans k,n,z⟩
  refine ⟨sp,?_,?_⟩
  · rintro _ _ _ ⟨k,n,x⟩ l z t
    obtain ⟨q,v,i,e,X,b,u⟩ := (U n).laws.cont x l z t
    exact ⟨q,v,i,e,X,⟨v.trans k,n,b⟩,u⟩
  rintro _ _ _ ⟨k,n,x⟩ l m
  exact sp.inherit (U n).laws ((inside U p n).lower k) x l m

theorem ahead (h : gather U p t i X) : Ahead a b X Y := by
  obtain ⟨k,n,e⟩ := h
  obtain ⟨z,g⟩ := w.growth n
  obtain ⟨q,v,b⟩ := g t k
  exact b.ahead ((U n).laws.down v e)

theorem bound (v : Shape Y) : Gap (gather U p) p (Check.index (otp Y ω₁)) := by
  intro q _ X h
  have l := w.core.index_le h
  rw [Check.index_val v.initial.1] at l
  exact (w.ahead h).height.not_ge l

theorem writes (k : Gap (U n).node t i) (h : gather U p t i X) : (d.test Y n X).atCond t := by
  obtain ⟨v,m,e⟩ := h
  apply Value.regular
  intro q g
  obtain ⟨j,⟨r,a,z⟩,l⟩ := wellFounded_lt.has_min
    {j : ℕ | ∃ r ≤ q, (U (j+1)).node r i X}
    ⟨m,q,le_rfl,w.step m q (g.trans v) i X ((U m).laws.down g e)⟩
  have nj : n ≤ j := by
    by_contra! b
    exact k r (a.trans g) X (w.down b r (a.trans (g.trans v)) _ _ z)
  obtain ⟨_,f⟩ := w.growth j
  obtain ⟨s,u,o⟩ := f r (a.trans (g.trans v))
  have jgap : Gap (U j).node r i := by
    intro r' h Z e'
    have z' := (U (j+1)).laws.down h z
    have eq := (U (j+1)).laws.one (w.step j r' (h.trans (a.trans (g.trans v))) _ _ e') z'
    subst Z
    cases j with
    | zero =>
      exact k r' (h.trans (a.trans g)) X
        (w.down (Nat.zero_le n) _ (h.trans (a.trans (g.trans v))) _ _ e')
    | succ j => exact l j ⟨r',h.trans a,e'⟩ (Nat.lt_succ_self j)
  exact ⟨s,u.trans a,d.more Y n j nj _ _ (o.writes s le_rfl i X
    ((U (j+1)).laws.down u z) (jgap.lower u))⟩

theorem cap_exists (v : Shape Y) (u : t ≤ p) :
    ∃ r ≤ t, ∃ δ, Cap d (gather U p) r δ Y := by
  obtain ⟨δ,⟨r,k,g⟩,m⟩ := wellFounded_lt.has_min
    {i : I | ∃ r ≤ t, Gap (gather U p) r i}
    ⟨_,t,le_rfl,(w.bound v).lower u⟩
  have before {s i X} (l : s ≤ r) (z : gather U p s i X) : i < δ :=
    (g.lower l).lt w.core.toSpine z
  refine ⟨r,k,δ,w.core,v,fun _ l _ _ => before l,fun _ _ _ _ => w.ahead,?_,?_,?_⟩
  · intro s l i h
    by_contra! b
    exact m i ⟨s,l.trans k,b⟩ h
  · intro _ s l z h
    obtain ⟨n,e⟩ := w.covers z h
    obtain ⟨q,b,c⟩ := e s (l.trans (k.trans u))
    obtain ⟨j,Z,f,_,z',_⟩ := c.last
    have node : gather U p q j Z :=
      ⟨b.trans (l.trans (k.trans u)),n+1,f.atIndex⟩
    exact ⟨q,b,j,before (b.trans l) node,Z,node,z'⟩
  intro _ s l n
  obtain ⟨_,e⟩ := w.growth n
  obtain ⟨q,b,c⟩ := e s (l.trans (k.trans u))
  obtain ⟨i,Z,f,_⟩ := c.last
  have node : gather U p q i Z :=
    ⟨b.trans (l.trans (k.trans u)),n+1,f.atIndex⟩
  refine ⟨q,b,i,before (b.trans l) node,?_⟩
  intro a o j _ h X x
  exact d.more Y n (n+1) (Nat.le_succ _) _ _ (w.writes ((f.gap h).lower o) x)

theorem fuse (v : Shape Y) : ∃ y : Path d, ∀ n, Ext y.node (U n).node p := by
  let R (t : P) (y : Path d) := ∀ n, Ext y.node (U n).node t
  have dense (t : P) (l : t ≤ p) : ∃ q ≤ t, ∃ y, R q y := by
    obtain ⟨q,k,δ,h⟩ := w.cap_exists v l
    obtain ⟨y,e,_⟩ := cap h
    exact ⟨q,k,y,fun n => e.chain ((inside U p n).lower (k.trans l))⟩
  obtain ⟨y,h⟩ := (block d).choose_dense p R (fun _ _ _ _ k _ l g n =>
    l.2.chain ((g n).lower k)) dense
  refine ⟨y,?_⟩
  intro n t l i X x
  apply y.regular
  intro q k
  obtain ⟨r,a,b⟩ := h _ (k.trans l)
  exact ⟨r,a,b n _ le_rfl _ _ ((U n).laws.down (a.trans k) x)⟩

end Walk

end Strand
end NamedGame

end
end PaperII.HighPath
