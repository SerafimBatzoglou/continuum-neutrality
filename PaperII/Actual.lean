import PaperII.Fixed
import Continuum.UniverseSet

/-! # Matching the ordinary interpretation to the bounded relativization

The same relative formula occurs inside the closed Boolean statement.
The two environment slots are the set H(ω₂) and the ordinal ω₁.
-/
open scoped Flypitch bSet
namespace PaperII
open Cardinal Ordinal Continuum Language FiniteHeight Moore Moore.Syntax Neutral.Logic
open Moore.PhiTree.Boolean (relative layout)
open Continuum.FiniteHeight.Unified (universeSet universeSet_mem)
noncomputable section

def environment (i : Fin 2) : ZFSet.{0} :=
  if i = 0 then universeSet 1 else (ω₁ : Ordinal.{0}).toZFSet

theorem domain_iff (x : ZFSet.{0}) :
    x ∈ environment 0 ↔ Height.At (ℵ_ 2) x := by
  change x ∈ universeSet 1 ↔ _
  rw [universeSet_mem]
  simp [base]

theorem actualH (a : Claim) :
    (relative a.sentence).eval belongs environment ↔ Holds a.sentence := by
  have bound (x : ZFSet.{0}) : x ∈ environment 0 ↔ In 1 x := by
    rw [domain_iff,universe_eq]
  have abs (u : Option a.U → H) (e : a.E → H) :
      a.sentence.matrix.eval mem (env u e) ↔
      a.sentence.matrix.eval belongs
        (Sum.elim (Sum.elim environment (Subtype.val ∘ u)) (Subtype.val ∘ e) ∘ layout) := by
    have eq : Subtype.val ∘ env u e =
        Sum.elim (Sum.elim environment (Subtype.val ∘ u)) (Subtype.val ∘ e) ∘ layout := by
      funext i
      rcases i with (i|i|i) <;> rfl
    exact (Matrix.absolute (FiniteHeight.closed 1) _ _).trans (by rw [eq])
  simp only [relative,Matrix.eval_neg,Matrix.block_eval,Matrix.eval_rename]
  rw [not_exists]
  constructor
  · intro g x
    obtain ⟨y,hy,ok⟩ := not_not.mp (not_and.mp (g (Subtype.val ∘ x))
      (fun i => (bound _).mpr (x i).property))
    let b := fun j => (⟨y j,(bound _).mp (hy j)⟩ : H)
    exact ⟨b,(abs x b).mpr ok⟩
  · intro g x hx
    let u := fun i => (⟨x i,(bound _).mp (hx.1 i)⟩ : H)
    obtain ⟨y,ok⟩ := g u
    exact hx.2 ⟨Subtype.val ∘ y,fun j => (bound _).mpr (y j).property,(abs u y).mp ok⟩

def TrueAtH (a : Claim) := (relative a.sentence).eval belongs environment

theorem atH :
    (PhiTree.PFA → TrueAtH P ∧ TrueAtH Q) ∧
    (TrueAtH P → TrueAtH Q → Cardinal.continuum.{0} = ℵ_ 2) := by
  simp only [TrueAtH,actualH]
  exact fixed

theorem model (R : Type) [Preorder R] [Nonempty R] :
    (⊥ : Value R) < ⊤ ∧ Fol.all_forced_in ⊤ (_root_.V (Value R)) ZFC :=
  ⟨bot_lt_top, SmallName.models R⟩

end
end PaperII
