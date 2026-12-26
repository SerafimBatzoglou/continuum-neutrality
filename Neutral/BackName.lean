import Neutral.NarrowBook
import Neutral.LongFrame
/-! Compress a scheduled input tuple to a sufficiently late prefix,
then recover the original tuple on lifting the answer. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set SmallName Internal
open scoped Flypitch bSet Classical
noncomputable section
variable {θ : K} {P R : Type}

variable {L : Book θ} {a : Logic.Claim} {W : Run L}

theorem back {g : P → R} {f : R → P} (t : SmallName.Tree θ P)
    (e : ∀ z ∈ graph t, f (g z.2) = z.2) :
    SmallName.map f (SmallName.map g t.name) = t.name := by
  induction t with
  | node s u t ih =>
    rw [Tree.name,SmallName.map,SmallName.map]
    congr 1
    · funext i
      exact e ([i.val],u i) (by simp [graph,read,i.property])
    funext i
    apply ih i
    rintro ⟨l,p⟩ h
    change read _ l = _ at h
    cases l with
    | nil => simp [read] at h
    | cons j l =>
      apply e (i.val :: j :: l,p)
      simp only [graph,mem_ofPred_eq,read,dite_eq_left i.property,List.cons_ne_nil,ite_false]
      exact h

def front (x : Question θ a (Whole L)) (i : Stage θ) :=
  SmallName.map (fun p : Whole L => p.cut i) ∘ tuple x

def blank (L : Book θ) (i : Stage θ) : Past L i := Plan.blank L _
def up {i : Stage θ} (p : Past L i) : Next L i := (p,none)

theorem restored (v : W.Valid) {i : Stage θ} (p : Past L i) :
    let _ := W i; let _ := W.last; (Run.stepCut v i).send (up p) = p.send := by
  dsimp only
  apply Plan.ext
  funext k
  change (if k < i then p.val k else if h : k = i then h.symm ▸ (none : Letter L i)
    else none) = p.val k
  by_cases l : k < i
  · exact ite_eq_left l
  rw [ite_eq_right l,p.off l]
  split
  · subst k
    rfl
  rfl

theorem compose {Q : Type} (g : Q → R) (f : P → Q) (s : P → R)
    (e : ∀ p, g (f p) = s p) (t : SmallName θ P) :
    SmallName.map g (SmallName.map f t) = SmallName.map s t := by
  induction t with
  | node I h a x ih =>
    rw [SmallName.map,SmallName.map,SmallName.map]
    congr 1
    · exact funext fun j => e _
    exact funext ih

theorem answered (v : W.Valid) (big : ℵ₁ < θ) {i : Stage θ}
    (x : Question θ a (Whole L)) (d : available i (scope x))
    (m : @Answer θ _ (W i) big a (up (blank L i)) (SmallName.map up ∘ front x i)) :
    @Answer θ _ W.last big a (Plan.blank L Set.univ) (tuple x) := by
  let _ := W.last
  let _ := W i
  let π := Run.stepCut v i
  have y := carry big π.toExtension _ _ m
  have e : SmallName.map π.send ∘ SmallName.map up ∘ front x i = tuple x := by
    funext k
    refine (compose _ up _ (restored v) (front x i k)).trans ?_
    apply back
    exact fun z h => z.2.sameCut (d _ (mem_iUnion.mpr ⟨k,mem_image_of_mem _ h⟩))
  rw [e] at y
  have eq : π.send (up (blank L i)) = Plan.blank L Set.univ := restored v _
  rwa [eq] at y

end
end Neutral.Long
