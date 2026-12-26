import Neutral.CHRec
/-! At the scheduled B stage we recover the original tuple exactly.
A witness for the bounded matrix survives the rest of the iteration. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section

theorem combine {P Q R : Type} (g : Q → R) (f : P → Q) (s : P → R)
    (e : ∀ p, g (f p) = s p) (t : Name P) :
    SmallName.map g (SmallName.map f t) = SmallName.map s t := by
  induction t with
  | node I h a x ih =>
    rw [SmallName.map,SmallName.map,SmallName.map]
    congr 1
    · exact funext fun j => e _
    exact funext ih

variable {b : Logic.Claim} {T : Tests} {W : Run}

theorem none_eq (v : W.Valid) {i} (p : Past i) :
    let _ := W i; let _ := W.last; (Run.stepCut v i).send (addNone p) = p.send := by
  dsimp only
  apply Plan.ext
  funext k
  change (if k < i then p.val k else if k = i then none else none) = p.val k
  by_cases a : k < i
  · exact ite_eq_left a
  simp [a,p.off a]

theorem Works.bit (y : Works b T W) (h : (2 : Cardinal.{0}) ^ ℵ₁ = two)
    (x : Req b Whole) :
    @Answer Whole W.last b (Plan.blank univ) (SmallName.Tree.name ∘ x) := by
  obtain ⟨i,p,l⟩ := later h (b := b) (.inl x) _ (union_le x)
  let _ := W.last
  let _ := W i
  let π := Run.stepCut y.valid i
  have a := (y i).2.1 x p
  have g := carry π.toExtension _ _ a
  have e : SmallName.map π.send ∘ SmallName.map addNone ∘ earlierName i x =
      SmallName.Tree.name ∘ x := by
    rw [← recovers x l]
    exact funext fun j => combine _ _ _ (none_eq y.valid) _
  rw [e] at g
  have eq : π.send (addNone (beginAt i)) = Plan.blank univ := none_eq y.valid _
  rwa [eq] at g

theorem Works.literalB (y : Works b T W) (h : (2 : Cardinal.{0}) ^ ℵ₁ = two)
    (o : @CHDom.Frame Whole W.last two) :
    @Boolean.Forces Whole W.last _ b := by
  let _ := W.last
  exact claim o fun x => ⟨_,Run.high y.valid,y.bit h x⟩

end
end Neutral.CH
