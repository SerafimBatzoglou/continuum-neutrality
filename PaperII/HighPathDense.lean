import PaperII.HighPathGate

/-!
# Dense comparison of the two orders for listing
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {A : Block P X} {p q : P} {u v : P × X} {a b : X} {κ : K}
  {r s : Cond P Y}

variable {R : Type} [Preorder R] {I : Type}

theorem limited_pull (π : Projection R P) {e : Event P Y} (h : Limited e) :
    Limited (pull π e) := by
  let _ := cut_nonempty Y
  apply h.mono
  rintro u ⟨n,r,w⟩
  refine ⟨n,π.proj r,read_iff.mpr ?_⟩
  apply (reflect π ((located_read (e n)).map fun x => x = u) r).mp
  exact w

def above (π : Projection R P) (a : R) (r : Cond P Y) (h : π.proj a = r.stem) :
    Cond R Y where
  stem := a
  event := pull π r.event
  small := limited_pull π r.small
  pos := by
    filter_upwards [eval_pull π r.event a,(HighRandom.projection π a).eventually
      (r.pos.filter_mono (generic_mono h.le))] with G e v
    exact e.symm ▸ v

theorem above_le (π : Projection R P) {a b : R} (h : π.proj a = r.stem)
    (k : π.proj b = s.stem) :
    above π a r h ≤ above π b s k ↔ a ≤ b ∧ r ≤ s := by
  have e := reflect π ((track r.event).le (track s.event)) a
  rw [h] at e
  constructor
  · intro l
    have d : a ≤ b := l.1
    refine ⟨d,?_,e.mp ?_⟩
    · rw [← h,← k]
      exact π.mono d
    filter_upwards [eval_pull π r.event a,eval_pull π s.event a,Cond.event_le l] with G i j u
    exact i ▸ j ▸ u
  rintro ⟨l,d⟩
  refine ⟨l,?_⟩
  filter_upwards [eval_pull π r.event a,eval_pull π s.event a,e.mpr d.2] with G i j u
  exact i.symm ▸ j.symm ▸ u

abbrev box (I X : Type) (u : Cond P Y × Drop.Label P I X) :=
  let A := Drop.block P I X
  let _ := A.order
  above A.projection (u.1.stem,u.2) u.1 rfl

def dense (I X : Type) (t : Traces P) (c : Tagging Y) :
    let _ := (Drop.block P I X).order
    let _ := (gate t c).order I X
    Rectangle.Dense (Cond P Y × Drop.Label P I X) (Cond (P × Drop.Label P I X) Y) := by
  let A := Drop.block P I X
  let _ := A.order
  let _ := (gate t c).order I X
  intro _ _
  refine ⟨box I X,?_,?_⟩
  · intro u v
    refine (above_le A.projection (a := (u.1.stem,u.2)) (r := u.1)
      (b := (v.1.stem,v.2)) (s := v.1) rfl rfl).trans ?_
    exact ⟨fun l => ⟨l.2,l.1.2⟩,fun l => ⟨⟨l.1.1,l.2⟩,l.1⟩⟩
  rintro ⟨⟨p,a⟩,e,h,d⟩
  obtain ⟨b,f,l,w,i⟩ := closed A (Drop.closed t) e h p a
  have pos : ∀ᶠ G in generic p, eval f G ≠ ⊥ := by
    apply (reflect A.projection (track f).pos (p,b)).mp
    filter_upwards [i,d.filter_mono (generic_mono l)] with G g j
    exact g ▸ j
  refine ⟨(⟨p,f,w,pos⟩,b),l,?_⟩
  filter_upwards [i,eval_pull A.projection f (p,b)] with G e d
  exact d.le.trans e.ge

end Rain

end
end PaperII.HighPath
