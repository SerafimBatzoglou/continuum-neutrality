import PaperII.HighRandomCharge
import Neutral.DCode
import Neutral.Prediction

/-! # Earlier Boolean events

All prefix parameters and all tests of limit rows are available. The
stream is available only at indices in the specified initial segment.
-/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
open Moore Moore.Reading Moore.PsiBool DBool
variable {D : Data (Cond P X)} {v w : Value (Cond P X)} {J : Type}
    {α β : Set I} {i j : I} (t : Local.Traces P)

inductive Prior (D : Data (Cond P X)) (α : Set I) : Value (Cond P X) → Prop
  | param (u : Value P) : Prior D α (BooleanTest.pull Cond.proj u)
  | seq {i : I} (h : i ∈ α) (k : ℕ) : Prior D α (cell D 6 (lv i) k)
  | row {i : I} (l : AtLimit i) (k : ℕ) (j : I) : Prior D α (entry D (lv i) k (lv j))
  | compl {v : Value (Cond P X)} (h : Prior D α v) : Prior D α vᶜ
  | some {J : Type} [Countable J] {f : J → Value (Cond P X)}
      (h : ∀ i, Prior D α (f i)) : Prior D α (⨆ i, f i)

namespace Prior

theorem mono (h : Prior D α v) (l : α ⊆ β) : Prior D β v := by
  induction h with
  | param u => exact param u
  | seq e k => exact seq (l e) k
  | row z k j => exact row z k j
  | compl _ h => exact compl h
  | some _ h => exact some h

theorem full (h : Prior D α v) : Prior D univ v := h.mono (subset_univ _)

theorem support (h : Prior D α v) : ∃ i : I, ∀ j > i, Prior D (Iio j) v := by
  induction h with
  | param u => exact ⟨Syntax.firstLimit,fun _ _ => param u⟩
  | @seq i _ k => exact ⟨i,fun _ l => seq l k⟩
  | row z k j => exact ⟨Syntax.firstLimit,fun _ _ => row z k j⟩
  | compl _ h =>
    obtain ⟨i,e⟩ := h
    exact ⟨i,fun _ l => compl (e _ l)⟩
  | some _ h =>
    choose i b using h
    obtain ⟨y,u⟩ := Reading.bound (countable_range i)
    exact ⟨y,fun _ l => some (fun j => b j _ ((u _ ⟨j,rfl⟩).trans l))⟩

theorem all [Countable J] {f : J → Value (Cond P X)}
    (h : ∀ j, Prior D α (f j)) : Prior D α (⨅ j, f j) := by
  simpa only [compl_iSup,compl_compl] using (some (fun j => (h j).compl)).compl

theorem sup (h : Prior D α v) (k : Prior D α w) : Prior D α (v ⊔ w) := by
  simpa only [iSup_bool_eq,↓reduceIte,Bool.false_eq_true] using
    (some (D := D) (α := α) (f := fun b : Bool => if b then v else w)
      (fun b => by cases b <;> simp [h,k]))

theorem inf (h : Prior D α v) (k : Prior D α w) : Prior D α (v ⊓ w) := by
  simpa only [compl_sup,compl_compl] using (h.compl.sup k.compl).compl

theorem bot : Prior D α ⊥ := by
  exact param ⊥

theorem top : Prior D α ⊤ := by
  exact param ⊤

theorem control {S : ℕ → Value (Cond P X)} (h : ∀ n, Prior D α (S n)) (m n : ℕ) :
    Prior D α (block S m n) := by
  induction n with
  | zero => exact h m
  | succ n e => rw [block];exact e.sup (h _)

theorem lasting {S : ℕ → Value (Cond P X)} (h : ∀ n, Prior D α (S n)) :
    Prior D α (HighRandom.lasting S) :=
  all (fun m => some (control h m))

end Prior

end
end PaperII.HighRandom
