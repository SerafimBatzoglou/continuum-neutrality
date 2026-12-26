import Neutral.TailClosed
/-! The first coordinate of the full-support tail is a projection.
All later comparisons can reuse the original names. -/
namespace Neutral.Adjust
open Moore Continuum Cardinal Set Preparation
open Moore.Iteration (Surjects)
open Value (some_at)
open scoped Classical
noncomputable section
variable {κ ρ θ : K} {X : Type}

namespace Full
variable {J : Type} [LinearOrder J] [WellFoundedLT J] [OrderBot J] {A : J → Type}
variable (t : Full A)

def noneBefore : Prefix A ⊥ := fun _ h => (not_lt_of_ge bot_le h).elim

abbrev first := t.atStage ⊥ noneBefore

omit [WellFoundedLT J] in
theorem first_eq (p : ∀ j, A j) : t.atStage ⊥ (front p ⊥) = t.first := by
  have e : front p ⊥ = noneBefore := by
    funext i h
    exact (not_lt_of_ge bot_le h).elim
  rw [e]

def projection : @Projection (∀ j, A j) (A ⊥) t.order t.first := by
  let _ := t.order
  let _ := t.first
  exact {
    proj p := p ⊥
    mono := by
      intro p q h
      have a := h ⊥
      rwa [first_eq] at a
    lift := by
      intro p q h
      let u := Function.update p ⊥ q
      have e : u ⊥ = q := Function.update_self ..
      refine ⟨u,?_,e.le⟩
      intro i
      by_cases k : i = ⊥
      · subst i
        rw [first_eq,e]
        exact h
      rw [show u i = p i from Function.update_of_ne k ..]
      exact (t.atStage i _).le_refl _ }

end Full
end
end Neutral.Adjust
