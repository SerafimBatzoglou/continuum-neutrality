import Neutral.MeasureOrder
import Moore.PhiTree
/-! A positive lower bound along an ultrafilter can be localized below
one condition. A finite part of a maximal antichain replaces the use
of weak-star compactness in the note. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_approx [Countable I] (f : I → Set Ω) (a : ℝ)
    (h : a < μ.real (⋃ i, f i)) : ∃ s : Finset I, a < μ.real (⋃ i ∈ s, f i) := by
  let F (s : Finset I) := ⋃ i ∈ s, f i
  have eq : (⋃ s, F s) = ⋃ i, f i := by
    apply Subset.antisymm
    · exact iUnion_subset fun s => iUnion₂_subset fun i _ => subset_iUnion _ _
    exact iUnion_subset fun i => subset_iUnion_of_subset ({i} : Finset I)
      (subset_iUnion₂ (s := fun j (_ : j ∈ ({i} : Finset I)) => f j) i (by simp))
  have m : Monotone F := fun _ _ l => iUnion₂_subset fun i e _ y => mem_iUnion₂.mpr ⟨i,l e,y⟩
  have t := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop m)
  rw [eq] at t
  exact ((tendsto_order.mp t).1 _ h).exists

namespace Condition

omit [IsProbabilityMeasure μ] in
theorem zero {p q : Condition μ} (n : ¬ Compatible p q) : μ (p.val ∩ q.val) = 0 := by
  by_contra b
  exact n ⟨⟨_,p.meas.inter q.meas,b⟩,inter_subset_left,inter_subset_right⟩

theorem real_pos (p : Condition μ) : 0 < μ.real p.val :=
  ENNReal.toReal_pos p.pos (measure_ne_top _ _)

theorem almost_cover (S : Set (Condition μ)) (d : ∀ p, ∃ q ≤ p, q ∈ S)
    (a : ℝ) (k : 0 < a) :
    ∃ s : Finset (Condition μ), (↑s : Set _) ⊆ S ∧
      μ.real (⋃ p ∈ s, p.val)ᶜ < a ∧ ∑ p ∈ s, μ.real p.val ≤ 1 := by
  obtain ⟨t,m,v,g⟩ := Continuum.antichain S
  have c := ccc μ _ v
  have : Countable t := c.to_subtype
  let f (i : t) := i.val.val
  have meas : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion fun i => i.val.meas
  have eq : μ (⋃ i, f i) = 1 := by
    apply (prob_compl_eq_zero_iff meas).mp
    by_contra h
    let p : Condition μ := ⟨_,meas.compl,h⟩
    obtain ⟨q,l,e⟩ := d p
    obtain ⟨r,b,w,u,z⟩ := g _ e
    exact w.no_null (Eventually.of_forall fun x y =>
      (show w.val ⊆ (⋃ i, f i)ᶜ from u.trans l) y
        (mem_iUnion.mpr ⟨⟨r,b⟩,(show w.val ⊆ r.val from z) y⟩))
  have lt : 1 - a < μ.real (⋃ i, f i) := by rw [measureReal_def,eq,ENNReal.toReal_one]; linarith
  obtain ⟨w,e⟩ := finite_approx f _ lt
  let s := w.image Subtype.val
  have sub : (↑s : Set _) ⊆ t := by
    intro p m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact i.property
  have r : (⋃ p ∈ s, p.val) = ⋃ i ∈ w, f i := by simp [s,f]
  refine ⟨s,sub.trans m,?_,?_⟩
  · have ms : MeasurableSet (⋃ p ∈ s, p.val) :=
      MeasurableSet.biUnion s.countable_toSet fun p _ => p.meas
    rw [measureReal_compl ms,probReal_univ,r]
    linarith
  have aed : (↑s : Set _).Pairwise (Function.onFun (AEDisjoint μ) val) :=
    fun _ i _ j ne => zero (v (sub i) (sub j) ne)
  rw [← measureReal_biUnion_finset₀ aed (fun p _ => p.meas.nullMeasurableSet)]
  exact measureReal_le_one

end Condition

def RichPiece (U : Ultrafilter I) (E : I → Set Ω) (a : ℝ) (p : Condition μ) :=
  ∀ q ≤ p, ∀ᶠ i in (U : Filter I), a * μ.real q.val ≤ μ.real (q.val ∩ E i)

theorem rich_piece (U : Ultrafilter I) (E : I → Set Ω) (a : ℝ) (k : 0 < a)
    (big : ∀ᶠ i in (U : Filter I), a ≤ μ.real (E i)) :
    ∃ p : Condition μ, RichPiece U E (a/2) p := by
  let S := {p : Condition μ | ∀ᶠ i in (U : Filter I),
    μ.real (p.val ∩ E i) < a/2 * μ.real p.val}
  by_contra! h
  have d (p : Condition μ) : ∃ q ≤ p, q ∈ S := by
    have bad := h p
    unfold RichPiece at bad
    push Not at bad
    obtain ⟨q,k,t⟩ := bad
    exact ⟨q,k,t⟩
  obtain ⟨s,m,v,w⟩ := Condition.almost_cover S d _ (half_pos k)
  have le : ∀ᶠ i in (U : Filter I), ∀ p ∈ s, μ.real (p.val ∩ E i) < a/2 * μ.real p.val :=
    (eventually_all_finset _).mpr fun p h => m h
  obtain ⟨i,u,e⟩ := (big.and le).exists
  have sub : E i ⊆ (⋃ p ∈ s, p.val)ᶜ ∪ ⋃ p ∈ s, p.val ∩ E i := by
    intro x b
    by_cases y : x ∈ ⋃ p ∈ s, p.val
    · obtain ⟨p,l,r⟩ := mem_iUnion₂.mp y
      exact .inr (mem_iUnion₂.mpr ⟨p,l,r,b⟩)
    exact .inl y
  have b : μ.real (⋃ p ∈ s, p.val ∩ E i) ≤ a/2 := by
    apply (measureReal_biUnion_finset_le s (fun p => p.val ∩ E i)).trans
    apply (Finset.sum_le_sum (fun p h => (e p h).le)).trans
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (half_pos k).le w
  have y := ((u.trans (measureReal_mono sub)).trans (measureReal_union_le _ _))
  linarith

end
end Neutral.Random
