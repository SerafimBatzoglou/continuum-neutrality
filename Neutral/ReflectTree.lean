import Neutral.Embedded
/-! Reflection of tree validity, including the predecessor test. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber Moore.PhiTree Moore.Branches
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {T : Input (Condition μ)} {L : Listing (Condition μ)}

abbrev placed {P : Type} [Preorder P] (S : Input P) (x : Node) := S (.inl x)
abbrev edgeVal {P : Type} [Preorder P] (S : Input P) (x y : Node) := S (.inr (x,y))

abbrev lowerSet (i : Level) := {x : Node // x.1 = i}

def Laws {P : Type} [Preorder P] (S : Input P) :=
  (∀ x, placed S x ≤ edgeVal S x x) ∧
  (∀ x y, edgeVal S x y ≤ placed S x ⊓ placed S y) ∧
  (∀ x y, edgeVal S x y ≤ Value.const P (x.1 ≤ y.1)) ∧
  (∀ x y z, edgeVal S x y ⊓ edgeVal S y z ≤ edgeVal S x z) ∧
  (∀ x y z, x.1 = y.1 → edgeVal S x z ⊓ edgeVal S y z ≤ Value.const P (x = y)) ∧
    ∀ x i, i ≤ x.1 → placed S x ≤ ⨆ y : lowerSet i, edgeVal S y.val x

theorem laws {P : Type} [Preorder P] (S : Input P) : Laws S ↔ TreeLaw S := by
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    refine ⟨fun {p x} => a x p,fun {p x y} => b x y p,fun {p x y} => c x y p,
      fun {p x y z} u v => d x y z p ⟨u,v⟩,fun {p x y z} u v h => e x y z h p ⟨u,v⟩,?_⟩
    intro p x h i l
    obtain ⟨q,k,y,t⟩ := (Value.some_at ..).mp (f x i l p h) p le_rfl
    exact ⟨q,k,y.val,y.property,t⟩
  intro h
  refine ⟨fun _ _ => h.refl,fun _ _ _ => h.dom,fun _ _ _ => h.mono,
    fun _ _ _ _ m => h.trans m.1 m.2,fun _ _ _ k _ m => h.unique m.1 m.2 k,?_⟩
  intro x i l p a
  apply (Value.some_at ..).mpr
  intro q k
  obtain ⟨r,t,y,e,u⟩ := h.pred ((placed S x).down k a) i l
  exact ⟨r,t,⟨y,e⟩,u⟩

namespace Embeds
variable (F : Embeds μ ν)
abbrev table (S : Input (Condition μ)) : Input (Condition ν) := F.send ∘ S

omit [IsProbabilityMeasure ν] in
theorem tree (T : Input (Condition μ)) : TreeLaw (F.table T) ↔ TreeLaw T := by
  rw [← laws,← laws]
  simp only [Laws,table,placed,edgeVal,Function.comp_apply,← F.inf,← F.truth,← F.join,F.order]

end Embeds
end
end Neutral.Random
