import Neutral.LocalEvents
/-! Total measurable representatives of arbitrary countable-valued
Boolean names. All changes on exceptional sets are made measurably. -/
namespace Neutral.Random
open Continuum MeasureTheory Set Filter
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {J : Type} [Countable J] [Nonempty J]

structure Split (μ : Measure Ω) (J : Type) where
  v : J → B μ
  all : (⨆ j, v j) = ⊤
  disjoint : ∀ i j, i ≠ j → v i ⊓ v j = ⊥

theorem Split.sample (S : Split μ J) :
    ∃ f : Ω → J, ∀ j, Represents (S.v j) {x | f x = j} := by
  choose E hE using fun j => realize (S.v j)
  have cov := (Represents.some hE).full.mp S.all
  have thin (i j : J) : ∀ᵐ x ∂μ, x ∈ E i → x ∈ E j → i = j := by
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ _ => e
    have t := (((hE i).inf (hE j)).le (Represents.bot μ)).mp (S.disjoint i j e).le
    exact t.mono fun _ v a b => (v ⟨a,b⟩).elim
  let A := {x | ∀ i j, x ∈ E i → x ∈ E j → i = j} ∩ ⋃ i, E i
  have mA : MeasurableSet A := by
    apply MeasurableSet.inter _ (MeasurableSet.iUnion fun i => (hE i).1)
    rw [show {x | ∀ i j, x ∈ E i → x ∈ E j → i = j} =
        ⋂ i, ⋂ j, (E i ∩ E j)ᶜ ∪ { _x | i = j } by
      ext x; simp only [mem_iInter,mem_ofPred_eq,mem_union,mem_compl_iff,mem_inter_iff]
      exact forall_congr' fun i => forall_congr' fun j => by tauto]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      ((hE i).1.inter (hE j).1).compl.union (by by_cases u : i = j <;> simp [u])
  have a : ∀ᵐ x ∂μ, x ∈ A :=
    (ae_all_iff.mpr (fun i => ae_all_iff.mpr (thin i))).and cov
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let f (x : Ω) := if u : x ∈ A then (mem_iUnion.mp u.2).choose else j₀
  have eq (x) (u : x ∈ A) (j) : x ∈ E j ↔ f x = j := by
    rw [show f x = _ from dite_eq_left u]
    have w := (mem_iUnion.mp u.2).choose_spec
    exact ⟨fun t => u.1 _ _ w t,fun e => e ▸ w⟩
  refine ⟨f,fun j => (hE j).change (a.mono fun x u => eq x u j) ?_⟩
  have e : {x | f x = j} = (A ∩ E j) ∪ (Aᶜ ∩ {_x | j₀ = j}) := by
    ext x
    by_cases u : x ∈ A
    · simp [u,eq x u]
    · simp [u,f]
  rw [e]
  exact (mA.inter (hE j).1).union (mA.compl.inter (by by_cases t : j₀ = j <;> simp [t]))

theorem sample_bits (v : ℕ → B μ) :
    ∃ f : Ω → Moore.Word, ∀ n, Represents (v n) {x | f x n = true} := by
  choose E h using fun i => realize (v i)
  exact ⟨fun x n => decide (x ∈ E n),fun n => by simpa using h n⟩
end
end Neutral.Random
