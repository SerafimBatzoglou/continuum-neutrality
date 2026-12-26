import PaperII.HighPathRectangle

/-!
# Simultaneous refinement of closed coordinates

On each cone the supporting indices of an antichain are locally
countable. Therefore one label can incorporate all assignments
guarded by their corresponding prefix conditions.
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

section Merge
open Drop hiding Label
variable {J : Type}

theorem countable_support (tr : Neutral.Local.Traces P) [Countable J] (f : J → Label P I X) (p : P) :
    Supported (fun _ => p) f := by
  let D (n) := {q | ∃ s : Set I, s.Countable ∧ Drop.Covers (f n).bit q s}
  have ds (n q) : ∃ r ≤ q, r ∈ D n := (f n).small q
  have key (n q) : ∃ s : Set I, s.Countable ∧ (q ∈ D n → Drop.Covers (f n).bit q s) := by
    by_cases h : q ∈ D n
    · obtain ⟨s,c,v⟩ := h
      exact ⟨s,c,fun _ => v⟩
    exact ⟨∅,countable_empty,fun z => (h z).elim⟩
  choose s c h using key
  intro t
  obtain ⟨q,l,U,b,w⟩ := tr J inferInstance D ds t
  refine ⟨q,l,⋃ n, ⋃ d ∈ U, s n d,countable_iUnion fun n => b.biUnion (fun d _ => c n d),?_⟩
  intro n r k _ i x e
  obtain ⟨d,o,g,v,j,y⟩ := w n r k
  exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨d,o,h n d g v y i x (Value.down _ j e)⟩⟩


def Sparse (u : J → P) :=
  ∀ p, ∃ q ≤ p, ∃ s : Set J, s.Countable ∧ ∀ j, Compatible q (u j) → j ∈ s

theorem supported (tr : Neutral.Local.Traces P) {u : J → P} (s : Sparse u)
    (f : J → Label P I X) : Supported u f := by
  intro p
  obtain ⟨q,k,w,c,h⟩ := s p
  have : Countable w := c.to_subtype
  obtain ⟨r,l,S,d,e⟩ := countable_support tr (fun j : w => f j.val) q q
  refine ⟨r,l.trans k,S,d,?_⟩
  intro j t b a i x m
  exact e ⟨j,h j ⟨t,b.trans l,a⟩⟩ t b (b.trans l) i x m

theorem include_first {u : J → P} (s : Sparse u) (p : P) :
    Sparse (fun j : Option J => j.elim p u) := by
  intro q
  obtain ⟨r,l,w,c,e⟩ := s q
  refine ⟨r,l,insert none (some '' w),(c.image _).insert _,?_⟩
  rintro (_|j) h
  · exact .inl rfl
  exact .inr (mem_image_of_mem _ (e j h))

theorem merge (tr : Neutral.Local.Traces P) {u : J → P} (p : P) (s : Sparse u)
    (f : J → Label P I X) (c : Consistent u f) (h : ∀ j, Below (u j) (f j) a) :
    ∃ b, Below p b a ∧ ∀ j, Below (u j) b (f j) := by
  let w (j : Option J) := j.elim p u
  let d (j : Option J) := j.elim a f
  have m : Consistent w d := by
    rintro (_|i) (_|j) r l k t x y e v
    · exact a.single r t x y e v
    · exact (f j).single r t x y (h j r k t x e) v
    · exact (f i).single r t x y e (h i r l t y v)
    exact c i j r l k t x y e v
  have z := supported tr (include_first s p) d
  exact ⟨_,merge_extends m z none,fun j => merge_extends m z (some j)⟩
end Merge

theorem sparse {J : Type} (g : Gate P R) (r : J → R)
    (k : ∀ i j, Compatible (r i) (r j) → i = j) : Sparse (g.base ∘ r) := by
  have pa : (range r).Pairwise Incompatible := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e a
    exact e (congrArg r (k i j a))
  have inj : Function.Injective r := by
    intro i j e
    exact k _ _ ⟨_,le_rfl,e.le⟩
  intro p
  obtain ⟨q,l,S,c,w⟩ := g.thin _ pa p
  exact ⟨q,l,_,c.preimage inj,fun j h => w _ (mem_range_self _) h⟩

structure Test (P R I X : Type) [Preorder P] where
  idx : R
  y : Label P I X
  z : Label P I X
  ht : Level

variable {d : Test P R I X} {B : Set (Test P R I X)}

def Fits (g : Gate P R) (a : Label P I X) (r : R) (d : Test P R I X) :=
  d.idx ≤ r ∧ Drop.Below (g.base d.idx) d.y a ∧ Drop.Below (g.base d.idx) d.z a

def Coexists (g : Gate P R) (d e : Test P R I X) :=
  ∀ p ≤ g.base d.idx, p ≤ g.base e.idx → ∀ i x y,
    ((d.y.bit i x).atCond p → (e.y.bit i y).atCond p → x = y) ∧
    ((d.z.bit i x).atCond p → (e.z.bit i y).atCond p → x = y)

theorem Coexists.flip {e : Test P R I X} (u : g.Coexists d e) : g.Coexists e d :=
  fun p k l i x y => ⟨fun a b => ((u p l k i y x).1 b a).symm,
    fun a b => ((u p l k i y x).2 b a).symm⟩

theorem Coexists.refl (g : Gate P R) (d : Test P R I X) : g.Coexists d d :=
  fun p _ _ i x y => ⟨d.y.single p i x y,d.z.single p i x y⟩

def Covers (g : Gate P R) (a b : Label P I X) (d : Test P R I X) :=
  Drop.Below (g.base d.idx) a d.y ∧ Drop.Below (g.base d.idx) b d.z

theorem converge (t : Neutral.Local.Traces P) (k : ∀ d ∈ B, g.Fits a r d)
    (e : ∀ d ∈ B, ∀ u ∈ B, g.Coexists d u)
    (l : ∀ d ∈ B, ∀ u ∈ B, Compatible d.idx u.idx → d = u) :
    ∃ b c, Drop.Below (g.base r) b a ∧ Drop.Below (g.base r) c a ∧
      ∀ d ∈ B, g.Covers b c d := by
  have s := sparse g (fun d : B => d.val.idx) fun i j u =>
    Subtype.ext (l _ i.property _ j.property u)
  obtain ⟨b,v,w⟩ := merge t (g.base r) s (fun d => d.val.y)
    (fun i j p u v h x y => (e _ i.property _ j.property p u v h x y).1)
    (fun d => (k _ d.property).2.1)
  obtain ⟨c,h,j⟩ := merge t (g.base r) s (fun d => d.val.z)
    (fun i j p u v h x y => (e _ i.property _ j.property p u v h x y).2)
    (fun d => (k _ d.property).2.2)
  exact ⟨b,c,v,h,fun d g => ⟨w ⟨d,g⟩,j ⟨d,g⟩⟩⟩

end Gate

end Rectangle

end
end PaperII.HighPath
