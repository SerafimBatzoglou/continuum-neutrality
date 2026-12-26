import Neutral.Trials
/-! The slack covers the contributions from the new petal.
The label order prevents any such contribution at the root. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Type} {T : NamedTree (Condition μ) X}
  {p q : Condition μ} {x y z : X}
open Moore.Branches
variable {lab : X ↪ Level}

namespace Trial
variable {a : ℝ} {v : Entry X} {p q : Trial T lab}

theorem room (k : 0 < a) (b : p.Slack a) (e : p.s.card = q.s.card)
    (h : Fits T lab a q.s p.s) (m : v ∈ p.s) :
    ∑ u ∈ p.s ∪ q.s, charge T lab v u < budget v.2.1 := by
  have s : (p.s ∪ q.s) \ p.s ⊆ q.s := by
    intro u l
    obtain ⟨w,d⟩ := Finset.mem_sdiff.mp l
    exact (Finset.mem_union.mp w).resolve_left d
  have z : ∑ u ∈ (p.s ∪ q.s) \ p.s, charge T lab v u ≤ p.s.card * a := by
    apply (Finset.sum_le_card_nsmul _ _ a ?_).trans
    · rw [nsmul_eq_mul,e]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card s)) k.le
    intro u d
    unfold charge
    split
    · rename_i c
      exact ((h _ (s d) (Finset.mem_sdiff.mp d).2 v m).2.resolve_left c.2.not_gt).le
    exact k.le
  rw [← Finset.sum_sdiff (Finset.subset_union_left (s₁ := p.s) (s₂ := q.s))]
  exact (add_le_add_left z _).trans_lt (b v m)

theorem joint (k : 0 < a) (b : p.Slack a) (c : q.Slack a)
    (e : p.s.card = q.s.card) (h : Fits T lab a p.s q.s) (g : Fits T lab a q.s p.s) :
    Compatible p q := by
  refine ⟨⟨p.s ∪ q.s,?_,?_⟩,Finset.subset_union_left,Finset.subset_union_right⟩
  · intro u t v w l r
    rcases Finset.mem_union.mp t with t|t <;> rcases Finset.mem_union.mp w with w|w
    · exact p.unique _ t _ w l r
    · by_cases s : u ∈ q.s
      · exact q.unique _ s _ w l r
      exact ((h _ t s v w).1 l).elim
    · by_cases s : u ∈ p.s
      · exact p.unique _ s _ w l r
      exact ((g _ t s v w).1 l).elim
    exact q.unique _ t _ w l r
  intro v t
  rcases Finset.mem_union.mp t with t|t
  · exact room k b e g t
  rw [Finset.union_comm]
  exact room k c e.symm h t

theorem ccc (h : T.SmallChains) (lab : X ↪ Level) : Continuum.CCC (Trial T lab) := by
  intro S anti
  choose n f using fun i : S => i.val.slack
  let d (i : S) := (i.val.s.card,n i)
  rw [← countable_coe_iff]
  apply Countable.of_preimage_singleton (f := d)
  rintro ⟨m,k⟩
  let A := d ⁻¹' {(m,k)}
  by_contra b
  have : Uncountable A := subtype_uncountable b
  let p (i : A) := i.val.val
  have size (i : A) : (p i).s.card = m := congrArg Prod.fst (show d i.val = _ from i.property)
  have sl (i : A) : (p i).Slack (budget k) := by
    have e : n i.val = k := congrArg Prod.snd (show d i.val = _ from i.property)
    rw [← e]
    exact f i.val
  obtain ⟨i,j,l,t,u⟩ := compatible_pair h lab (fun i => (p i).s) size (budget_pos k)
  exact anti i.val.property j.val.property (fun e => l (Subtype.ext (Subtype.ext e)))
    (joint (budget_pos _) (sl i) (sl j) ((size i).trans (size j).symm) t u)
end Trial
end
end Neutral.Random
