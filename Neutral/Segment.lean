import Neutral.Protect
import Neutral.Calibrate
/-! Converting one upper bound per position into the required
countable power, in the universe after the adjustments. -/
namespace Neutral.Adjust
open Moore Continuum Cardinal Set Preparation
open Moore.Iteration (Surjects)
open Value (some_at)
open scoped Classical
noncomputable section
variable {κ ρ θ : K} {X : Type}

open Target
def Covered (θ : K) (β : O) :=
  ∀ i < β, (2 : K) ^ label θ i ≤ label θ (i+1)

theorem segment (h : θ.IsInaccessible) {β : O} (s : Covered θ β) :
    Segment θ (label θ β) := by
  intro d a b
  obtain ⟨γ,rfl⟩ := mem_range_aleph_iff.mpr (h.aleph0_lt.le.trans a)
  have l : θ.ord ≤ γ := aleph_le_aleph.mp (h.aleph_ord.le.trans a)
  let i := γ - θ.ord
  have e : θ.ord + i = γ := Ordinal.add_sub_cancel_of_le l
  have k : i < β := by
    by_contra! m
    exact b.not_ge (aleph_le_aleph.mpr ((add_le_add_right m _).trans_eq e))
  have g := s i k
  rw [label_succ,label,e] at g
  exact g.antisymm (Order.succ_le_of_lt (cantor _))

def Good (β : O) := β = 0 ∨ (∃ γ, β = γ + 1) ∨ Order.IsSuccLimit β ∧ ℵ₀ < β.cof

theorem adjusted (h : θ.IsInaccessible) (η : O) (d : Admissible η) :
    η = 1 ∨ ∃ β, 2 + β = η ∧ Good β ∧ Final θ.ord η = label θ β ∧
      (Covered θ β → label θ β ^ ℵ₀ = label θ β) := by
  rcases d.1.eq_or_lt with e|l
  · exact .inl e.symm
  have y : 2 ≤ η := by simpa only [Order.succ_eq_add_one,one_add_one_eq_two] using Order.succ_le_of_lt l
  obtain ⟨β,rfl,z⟩ := eta_cases y d.2
  exact .inr ⟨β,rfl,z,shift _ _,fun u => label_power h β (segment h u) z⟩

end
end Neutral.Adjust
