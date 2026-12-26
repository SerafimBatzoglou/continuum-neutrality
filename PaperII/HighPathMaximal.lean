import PaperII.HighPathGuarded

/-!
# Uniform splitting of rectangular names

Build a maximal antichain of disjoint witnesses with consistent
collapse assignments. Merge those assignments and use local
countability to bound every relevant splitting height.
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

def Separates (D : Decision (R × Label P I X)) (v : Test P R I X) :=
  ∃ x y : Node, D (v.idx,v.y) x ∧ D (v.idx,v.z) y ∧ x.1 = v.ht ∧ y.1 = v.ht ∧ x ≠ y

structure Fine (g : Gate P R) (a : Label P I X) (r : R)
    (D : Decision (R × Label P I X)) (B : Set (Test P R I X)) : Prop where
  fits : ∀ d ∈ B, g.Fits a r d
  split : ∀ d ∈ B, Separates D d
  agree : ∀ d ∈ B, ∀ e ∈ B, g.Coexists d e
  anti : ∀ d ∈ B, ∀ e ∈ B, Compatible d.idx e.idx → d = e

theorem maximal (g : Gate P R) (a : Label P I X) (r : R)
    (D : Decision (R × Label P I X)) :
    ∃ B, Maximal (g.Fine a r D) B := by
  apply zorn_subset {B | g.Fine a r D B}
  intro F k h
  refine ⟨⋃₀ F,⟨?_,?_,?_,?_⟩,fun _ => subset_sUnion_of_mem⟩
  · rintro d ⟨B,l,m⟩
    exact (k l).fits _ m
  · rintro d ⟨B,l,m⟩
    exact (k l).split _ m
  · rintro d ⟨B,l,m⟩ e ⟨C,n,o⟩
    rcases h.total l n with w|w
    · exact (k n).agree _ (w m) _ o
    exact (k l).agree _ m _ (w o)
  rintro d ⟨B,l,m⟩ e ⟨C,n,o⟩
  rcases h.total l n with w|w
  · exact (k n).anti _ (w m) _ o
  exact (k l).anti _ m _ (w o)

variable {B : Set (Test P R I X)} {d : Test P R I X}

theorem Fine.insert (f : g.Fine a r D B)
    (k : g.Fits a r d) (h : Separates D d)
    (w : ∀ e ∈ B, g.Coexists d e)
    (m : ∀ e ∈ B, Incompatible d.idx e.idx) :
    g.Fine a r D (insert d B) := by
  constructor
  · rintro e (rfl|s)
    · exact k
    exact f.fits _ s
  · rintro e (rfl|s)
    · exact h
    exact f.split _ s
  · rintro e (rfl|s) u (rfl|t)
    · exact Coexists.refl _ _
    · exact w _ t
    · exact (w _ s).flip
    exact f.agree _ s _ t
  rintro e (rfl|s) u (rfl|t) x
  · rfl
  · exact (m _ t x).elim
  · obtain ⟨z,n,b⟩ := x
    exact (m _ s ⟨z,b,n⟩).elim
  exact f.anti _ s _ t x

theorem Follows.predense (h : g.Follows T u D) (n : ¬g.Old T u D)
    (m : Maximal (g.Fine a r D) B)
    (tr : Neutral.Local.Traces P) (i : (g.order I X).le (r,a) u) :
    ∃ y z, Drop.Below (g.base r) y a ∧ Drop.Below (g.base r) z a ∧
      (∀ d ∈ B, g.Covers y z d) ∧ ∀ s ≤ r, ∃ d ∈ B, Compatible s d.idx := by
  let _ := g.order I X
  have m' := m.prop
  obtain ⟨y,z,b,c,k⟩ := converge tr m'.fits m'.agree m'.anti
  refine ⟨y,z,b,c,k,?_⟩
  intro s l
  by_contra! no
  have pair : (s,y) ≤ (r,a) ∧ (s,z) ≤ (r,a) :=
    ⟨⟨l,fun _ d => b _ (d.trans (g.mono l))⟩,⟨l,fun _ d => c _ (d.trans (g.mono l))⟩⟩
  obtain ⟨t,j,y',z',x,w,e,f,p,q,hx,ne⟩ :=
    h.split n s y z (pair.1.trans i) (pair.2.trans i)
  let d : Test P R I X := ⟨t,y',z',x.1⟩
  have ok : g.Fits a r d := ⟨j.trans l,(e.trans pair.1).2,(f.trans pair.2).2⟩
  have sep : Separates D d := ⟨x,w,p,q,rfl,hx.symm,ne⟩
  have ac (v) (u : v ∈ B) : Incompatible d.idx v.idx := by
    rintro ⟨z,m,b⟩
    exact no _ u ⟨z,m.trans j,b⟩
  have co (v) (u : v ∈ B) : g.Coexists d v := by
    intro p b c a x y
    refine ⟨fun e' g' => y'.single p _ _ _ e' (e.2 p b _ _ ((k _ u).1 p c _ _ g')),
      fun e' g' => z'.single p _ _ _ e' (f.2 p b _ _ ((k _ u).2 p c _ _ g'))⟩
  have d' : d ∈ B := m.le_of_ge (m'.insert ok sep co ac) (subset_insert _ _) (mem_insert _ _)
  exact ac _ d' ⟨_,le_rfl,le_rfl⟩

theorem Fine.bound (f : g.Fine a r D B) (p : P) :
    ∃ q ≤ p, ∃ j, ∀ d ∈ B, Compatible q (g.base d.idx) → d.ht < j := by
  obtain ⟨q,l,w,c,h⟩ := sparse g (fun d : B => d.val.idx)
    (fun i j u => Subtype.ext (f.anti _ i.property _ j.property u)) p
  obtain ⟨i,m⟩ := Reading.bound (c.image (fun d => d.val.ht))
  exact ⟨q,l,i,fun d k u => m _ (mem_image_of_mem _ (h ⟨d,k⟩ u))⟩

theorem totalize (t : Neutral.Local.Traces P) {q : P} (k : Drop.Below p a b) :
    ∃ c, Drop.Below q c b ∧ Drop.Below p c a := by
  have s : Sparse (fun _ : Unit => p) :=
    fun t => ⟨t,le_rfl,univ,countable_univ,fun _ _ => trivial⟩
  exact (merge (a := b) t q s (fun _ => a)
    (fun _ _ t _ _ => a.single t) (fun _ => k)).imp fun _ z => ⟨z.1,z.2 ()⟩

end Gate

end Rectangle

end
end PaperII.HighPath
