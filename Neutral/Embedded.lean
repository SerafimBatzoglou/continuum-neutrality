import Neutral.Specialize
import Neutral.EntriesOut
/-! Persistence only needs an injective measure-preserving map
respecting intersections, complements and countable joins. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber Moore.PhiTree Moore.Branches
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

structure Embeds (μ : Measure Ω) (ν : Measure Ξ) where
  send : B μ → B ν
  order : ∀ v w, send v ≤ send w ↔ v ≤ w
  inf : ∀ v w, send (v ⊓ w) = send v ⊓ send w
  compl : ∀ v, send vᶜ = (send v)ᶜ
  sups : ∀ {I : Type} [Countable I] (V : I → B μ), send (⨆ i, V i) = ⨆ i, send (V i)
  mass : ∀ {v E F}, Represents v E → Represents (send v) F → μ.real E = ν.real F

theorem countable_join {I : Type} (V : I → B μ) :
    ∃ S : Set I, S.Countable ∧ (⨆ i, V i) = ⨆ i : S, V i.val := by
  obtain ⟨D,s,c,m⟩ := Condition.dense_family {p | ∃ i, (V i).atCond p}
  choose f hf using fun p : D => s p.property
  have := c.to_subtype
  refine ⟨range f,countable_range _,le_antisymm (iSup_le ?_)
    (iSup_le fun i => le_iSup V i.val)⟩
  intro i p h
  apply (Value.some_at ..).mpr
  intro q l
  obtain ⟨r,k,t,u,v⟩ := Condition.meet_family c q (m _ ⟨i,(V _).down l h⟩)
  exact ⟨t,u,⟨_,mem_range_self (⟨r,k⟩ : D)⟩,(V _).down v (hf ⟨r,k⟩)⟩

namespace Embeds
variable (F : Embeds μ ν)

omit [IsProbabilityMeasure ν] in
theorem join {I : Type} (V : I → B μ) :
    F.send (⨆ i, V i) = ⨆ i, F.send (V i) := by
  apply le_antisymm
  · obtain ⟨S,c,e⟩ := countable_join V
    have := c.to_subtype
    rw [e,F.sups]
    exact iSup_le fun i => le_iSup (fun i => F.send (V i)) i.val
  exact iSup_le fun i => (F.order ..).mpr (le_iSup V i)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem bottom : F.send ⊥ = ⊥ := by
  have t := F.sups (fun _ : Empty => ⊥)
  simpa using t

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem truth (φ : Prop) :
    F.send (Value.const (Condition μ) φ) = Value.const (Condition ν) φ := by
  by_cases e : φ
  · rw [eq_true e]
    change F.send ⊤ = ⊤
    simpa [F.bottom] using F.compl ⊥
  rw [eq_false e]
  exact F.bottom

end Embeds
end
end Neutral.Random
