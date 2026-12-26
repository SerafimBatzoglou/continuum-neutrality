import Neutral.Petals
/-! A simultaneous finite condition for the decreasing error budgets.
A fresh color adds any requested node at any trial. -/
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

def budget (k : ℕ) : ℝ := 1 / (k+1 : ℝ)
theorem budget_pos (k) : 0 < budget k := by unfold budget; positivity

def charge (T : NamedTree (Condition μ) X) (lab : X ↪ Level) (y x : Entry X) : ℝ :=
  if x.2 = y.2 ∧ lab x.1 < lab y.1 then cost T x.1 y.1 else 0

theorem charge_nonneg (y x) : 0 ≤ charge T lab y x := by
  unfold charge
  split
  · exact cost_nonneg ..
  exact le_rfl

structure Trial (T : NamedTree (Condition μ) X) (lab : X ↪ Level) where
  s : Finset (Entry X)
  unique : ∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 → u.2.1 = v.2.1 → u.2.2 = v.2.2
  ok : ∀ v ∈ s, ∑ u ∈ s, charge T lab v u < budget v.2.1

namespace Trial
instance : Preorder (Trial T lab) := Preorder.lift (fun p => OrderDual.toDual p.s)
instance : Nonempty (Trial T lab) := ⟨⟨∅,by simp,by simp⟩⟩

def has (x : X) (n : ℕ) := {p : Trial T lab | ∃ k, (x,n,k) ∈ p.s}

theorem extend (p : Trial T lab) (x : X) (n : ℕ) :
    ∃ q ≤ p, q ∈ has x n := by
  by_cases h : p ∈ has x n
  · exact ⟨p,le_rfl,h⟩
  obtain ⟨k,e⟩ := (p.s.finite_toSet.image (fun u => u.2.2)).exists_notMem
  let a : Entry X := (x,n,k)
  have diff (v) (l : v ∈ p.s) : v.2 ≠ a.2 :=
    fun d => e ⟨v,l,congrArg Prod.snd d⟩
  have out : a ∉ p.s := fun l => diff _ l rfl
  refine ⟨⟨insert a p.s,?_,?_⟩,Finset.subset_insert _ _,k,Finset.mem_insert_self ..⟩
  · intro u m v t i j
    rcases Finset.mem_insert.mp m with rfl|b <;> rcases Finset.mem_insert.mp t with rfl|c
    · rfl
    · exact (h ⟨v.2.2,by change (a.1,a.2.1,v.2.2) ∈ p.s; rw [i,j]; exact c⟩).elim
    · exact (h ⟨u.2.2,by change (a.1,a.2.1,u.2.2) ∈ p.s; rw [← i,← j]; exact b⟩).elim
    exact p.unique _ b _ c i j
  intro v m
  rw [Finset.sum_insert out]
  rcases Finset.mem_insert.mp m with rfl|b
  · have z : ∑ u ∈ p.s, charge T lab a u = 0 :=
      Finset.sum_eq_zero fun u v => ite_eq_right fun t => diff _ v t.1
    rw [z,show charge T lab a a = 0 by simp [charge],zero_add]
    exact budget_pos _
  have z : charge T lab v a = 0 := ite_eq_right fun t => diff v b t.1.symm
  rw [z,zero_add]
  exact p.ok _ b

def Slack (p : Trial T lab) (a : ℝ) :=
  ∀ v ∈ p.s, p.s.card * a + ∑ u ∈ p.s, charge T lab v u < budget v.2.1

theorem slack (p : Trial T lab) : ∃ n, p.Slack (budget n) := by
  by_cases h : p.s.Nonempty
  · let d (v : Entry X) := budget v.2.1 - ∑ u ∈ p.s, charge T lab v u
    obtain ⟨v,t,m⟩ := p.s.exists_min_image d h
    have pos : 0 < (p.s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h
    obtain ⟨n,l⟩ := exists_nat_one_div_lt (div_pos (show 0 < d v from sub_pos.mpr (p.ok _ t)) pos)
    refine ⟨n,fun y u => ?_⟩
    rw [mul_comm]
    exact lt_sub_iff_add_lt.mp (((lt_div_iff₀ pos).mp l).trans_le (m y u))
  exact ⟨0,fun _ m => (h ⟨_,m⟩).elim⟩

end Trial
end
end Neutral.Random
