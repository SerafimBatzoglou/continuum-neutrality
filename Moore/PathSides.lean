import Moore.PathTemplate

/-!
# The stored tree along a tagged path

The representation satisfies the tree axioms and the original order
is recovered on its domain. Normality follows from the projection
of a higher layer. Two immediate successors follow from prolificity.
-/

namespace Moore.PathFamily.System
open Branches Set Mixed
open scoped Classical
noncomputable section

variable (S : System) (p : Path) (n : ℕ) (d : Bool)
local instance : Nonempty Level := ⟨nat 0⟩

abbrev carrier := S.template.along (S.index p) n d

def read (u : S.carrier p n d) := inv S.E.item u.val

theorem real (u : S.carrier p n d) : u.val ∈ range S.E.item := by
  obtain ⟨x,_,e⟩ := (S.along p n d).le u.property
  exact ⟨x,e⟩

theorem legitimate (u : S.carrier p n d) :
    S.read p n d u ∈ S.L.vertices (tagged p (n,d)) := by
  obtain ⟨x,h,e⟩ := (S.along p n d).le u.property
  rw [read,← e,inv_apply]
  exact h

theorem represented {x} (h : x ∈ S.L.vertices (tagged p (n,d))) :
    ∃ u : S.carrier p n d, S.read p n d u = x :=
  ⟨⟨_,(S.along p n d).ge ⟨x,h,rfl⟩⟩,inv_apply _ _⟩

theorem closed (u : S.carrier p n d) (i : Level) (le : i ≤ (S.read p n d u).1) :
    S.E.item (part (S.read p n d u) i le) ∈ S.carrier p n d :=
  (S.along p n d).ge ⟨_,Layers.down (S.legitimate p n d u) le,rfl⟩

def side : S.template.AlongTree (S.index p) n d where
  tree := relabel S.E.item (S.real p n d) (S.closed p n d)
  runs := by
    intro x y
    constructor
    · intro h
      obtain ⟨i,hy⟩ := y.property
      exact Or.inr ⟨i,hy,h⟩
    rintro (rfl|⟨_,_,h⟩)
    · exact Initial.refl _
    exact h

theorem relation (u v : S.carrier p n d) :
    (S.side p n d).tree.rel u v ↔ Initial (S.read p n d u) (S.read p n d v) := Iff.rfl

theorem height (u : S.carrier p n d) :
    (S.side p n d).tree.ht u = (S.read p n d u).1 := rfl

theorem roots : Nonempty (S.carrier p n d) := by
  obtain ⟨x,hx⟩ := S.L.root (tagged p (n,d))
  exact (S.represented p n d (Layers.vertex hx)).nonempty

theorem extend (u : S.carrier p n d) {i : Level} (le : (S.side p n d).tree.ht u ≤ i) :
    ∃ v, (S.side p n d).tree.rel u v ∧ (S.side p n d).tree.ht v = i := by
  obtain ⟨x,hx,r,h⟩ := Layers.up (S.legitimate p n d u) le
  obtain ⟨v,e⟩ := S.represented p n d hx
  refine ⟨v,?_⟩
  rw [S.relation,S.height,e]
  exact ⟨r,h⟩

theorem normal (u : S.carrier p n d) (i : Level) :
    ∃ v, (S.side p n d).tree.rel u v ∧ i ≤ (S.side p n d).tree.ht v := by
  obtain ⟨v,h,e⟩ := S.extend p n d u (le_max_left _ i)
  exact ⟨v,h,(le_max_right _ _).trans_eq e.symm⟩

theorem immediate {X : Type} {T : Tree X} {x y : X} (l : T.rel x y) (e : Next (T.ht x) (T.ht y)) :
    Immediate T x y := by
  refine ⟨l,fun eq => e.1.ne (congrArg T.ht eq),?_⟩
  intro z xz zy
  obtain eq|lt := (T.mono xz).eq_or_lt
  · exact Or.inl (T.unique xz (T.refl _) eq)
  exact Or.inr (T.unique zy (T.refl _) ((T.mono zy).antisymm (e.2 _ lt)))

theorem split : Split (S.side p n d).tree := by
  apply split_of_two
  intro x
  obtain ⟨i,hi,y,hy,z,hz,xy,xz,ey,ez,ne⟩ := Layers.two (S.legitimate p n d x)
  obtain ⟨v,hv⟩ := S.represented p n d hy
  obtain ⟨w,hw⟩ := S.represented p n d hz
  refine ⟨v,w,immediate ?_ ?_,immediate ?_ ?_,?_⟩
  · rw [S.relation,hv]; exact xy
  · rw [S.height,S.height,hv,ey]; exact hi
  · rw [S.relation,hw]; exact xz
  · rw [S.height,S.height,hw,ez]; exact hi
  exact fun eq => ne (hv.symm.trans ((congrArg (S.read p n d) eq).trans hw))

theorem countable_level (i : Level) :
    {u | (S.side p n d).tree.ht u = i}.Countable := by
  have inj : Function.Injective (S.read p n d) := by
    intro u v eq
    have same := congrArg S.E.item eq
    rw [read,read,apply_inv (S.real p n d u),apply_inv (S.real p n d v)] at same
    exact Subtype.ext same
  refine ((S.L.small (seg (tagged p (n,d)) i)).preimage inj).mono ?_
  intro u hu
  have eq : (S.read p n d u).1 = i := hu
  change S.read p n d u ∈ S.L.level (seg (tagged p (n,d)) i)
  rw [← eq]
  exact S.legitimate p n d u

end
end Moore.PathFamily.System
