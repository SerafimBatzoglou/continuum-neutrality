import Neutral.ReflectTree
/-! Regularize positive decisions for list entries. Their validity
survives a Boolean embedding without retaining exhaustion. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber Moore.PhiTree Moore.Branches
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {T : Input (Condition μ)} {L : Listing (Condition μ)}

section
variable {P : Type} [Preorder P] {S : Input P} {W : Listing P}

abbrev Rows (P : Type) [Preorder P] := Level → Node → Value P
def closeList (W : Listing P) : Rows P := fun i x => Value.close fun p => W i p x
def decisions (U : Rows P) : Listing P := fun i p x => (U i x).atCond p

def Good (S : Input P) (U : Rows P) :=
  (∀ i x, U i x ≤ placed S x) ∧
  (∀ i x y, x.1 ≤ y.1 → U i x ⊓ U i y ≤ edgeVal S x y) ∧
    ∀ i x j, U i x ≤ ⨆ y : lowerSet j, U i y.val

theorem good (h : Entries S W) : Good S (closeList W) := by
  refine ⟨?_,?_,?_⟩
  · intro i x p m
    apply (placed S x).regular
    intro q k
    obtain ⟨r,l,t⟩ := m q k
    exact ⟨r,l,(h.entry i r x t).live le_rfl t⟩
  · intro i x y a p m
    apply (edgeVal S x y).regular
    intro q k
    obtain ⟨r,l,t⟩ := m.1 q k
    obtain ⟨s,b,u⟩ := m.2 r (l.trans k)
    exact ⟨s,b.trans l,(h.entry i r x t).chain b (h.down b t) u a⟩
  intro i x j p m
  apply (Value.some_at ..).mpr
  intro q k
  obtain ⟨r,l,t⟩ := m q k
  obtain ⟨s,b,y,e,u⟩ := (h.entry i r x t).dense r le_rfl j
  exact ⟨s,b.trans l,⟨y,e⟩,fun z a => ⟨z,le_rfl,h.down a u⟩⟩

theorem Good.valid {U : Rows P} (h : Good S U) : Entries S (decisions U) := by
  refine ⟨fun i p x m => ⟨fun {_ _ y} _ l => (U i y).down l,?_,
    fun {_ y} _ => h.1 i y _,fun {_ y z} _ u v l => h.2.1 i y z l _ ⟨u,v⟩⟩⟩
  intro q l j
  obtain ⟨r,k,y,t⟩ := (Value.some_at ..).mp (h.2.2 i x j p m) q l
  exact ⟨r,k,y.val,y.property,t⟩

theorem recover (U : Rows P) : closeList (decisions U) = U := by
  funext i x
  exact Value.ext fun _ => ⟨(U i x).regular,fun h q l => ⟨q,le_rfl,(U i x).down l h⟩⟩
end

namespace Embeds
variable (F : Embeds μ ν)

def copy (L : Listing (Condition μ)) : Listing (Condition ν) :=
  decisions (fun i x => F.send (closeList L i x))

omit [IsProbabilityMeasure ν] in
theorem entries (h : Entries T L) : Entries (F.table T) (F.copy L) := by
  apply Good.valid
  simpa only [Good,table,placed,edgeVal,Function.comp_apply,← F.inf,← F.join,F.order]
    using good h
end Embeds
end
end Neutral.Random
