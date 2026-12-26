import Neutral.CopyCost
import Neutral.Booked
/-! A certificate that may be copied to later algebras. The
uncountable-chain assumption is discharged in the collapse model.
No preservation of that assumption is used after that point. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber Moore.PhiTree Moore.Branches
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {T : Input (Condition μ)} {L : Listing (Condition μ)}

def numberNodes : Node ↪ Level :=
  Classical.choice ((Cardinal.le_def _ _).mp (nodes_small.trans level_card.ge))

def Affordable (h : TreeLaw T) :=
  ∃ L, Entries T L ∧ ∃ lab f, Cheap (cost (residual h L)) lab f

def Budgeted (μ : Measure Ω) [IsProbabilityMeasure μ] :=
  ∀ T : Input (Condition μ), ∀ h : TreeLaw T, Affordable h

theorem round (h : TreeLaw T) (e : Complete T L) :
    let R := residual h L
    Continuum.CCC (Trial R numberNodes) ∧
    (∀ p : Trial R numberNodes, ∀ x n, ∃ q ≤ p, q ∈ Trial.has x n) ∧
    (∀ G : Set (Trial R numberNodes), Trial.Meets G → Affordable h) := by
  refine ⟨Trial.ccc (e.residual_small h (Condition.ccc _)) _,Trial.extend,?_⟩
  exact fun _ m => ⟨L,e.entries,numberNodes,Trial.total m⟩

theorem Embeds.affordable (F : Embeds μ ν) (h : TreeLaw T) (m : Affordable h) :
    Affordable ((F.tree T).mpr h) := by
  obtain ⟨L,e,lab,f,k⟩ := m
  refine ⟨_,F.entries e,lab,f,?_⟩
  rw [F.same_cost h e]
  exact k

theorem certified (k : Budgeted μ) : WeakTree.Certified (Condition μ) := by
  intro S h
  obtain ⟨W,e,_,_,g⟩ := k S h
  exact ⟨W,_,e,colors g⟩

theorem phi_of_budgeted [Nonempty (Condition μ)] (k : Budgeted μ) :
    Fol.boolean_realize_sentence (_root_.V (B μ))
      (Moore.PhiTree.Boolean.closed Moore.Syntax.phi) = ⊤ :=
  WeakTree.literal (Condition.ccc _) (certified k)

end
end Neutral.Random
