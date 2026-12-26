import Neutral.TailFirst
/-! Each nonempty tail realizes the desired power at its own
first position. No chain condition is used in this preparation. -/
namespace Neutral.Adjust
open Moore Continuum Cardinal Set Preparation
open Moore.Iteration (Surjects)
open Value (some_at)
open scoped Classical
noncomputable section
variable {κ ρ θ : K} {X : Type}


variable {P : Type} [Preorder P]

theorem initial [Nonempty P] (z : Old P ρ) (ξ : O) (l : ξ ≤ ρ.ord) :
    Target.Initial P ξ ↔ ξ.card.ord = ξ := by
  refine ⟨Target.old,fun e => ?_⟩
  have a : ξ.card ≤ ρ := ord_le_ord.mp (e.le.trans l)
  have u : Target.Initial P ξ.card.ord := kept z a
  rwa [e] at u

theorem same [Nonempty P] (z : Old P ρ) (α : O) (l : ℵ_ α ≤ ρ) :
    ∀ ξ ≤ (ℵ_ α : K).ord, (ℵ₀ : K).ord ≤ ξ →
      (Target.Initial P ξ ↔ ∃ i ≤ α, (ℵ_ i : K).ord = ξ) := by
  intro ξ k b
  rw [initial z ξ (k.trans (ord_le_ord.mpr l))]
  constructor
  · intro e
    obtain ⟨i,t⟩ := mem_range_aleph_iff.mpr (ord_le_ord.mp (b.trans_eq e.symm))
    exact ⟨i,aleph_le_aleph.mp (t.le.trans (ord_le_ord.mp (e.le.trans k))),by rwa [t]⟩
  rintro ⟨_,_,rfl⟩
  rw [card_ord]

structure Effect (P : Type) [Preorder P] (κ : K) : Prop extends Step P κ where
  indices : ∀ α : O, ℵ_ α ≤ next κ → ∀ ξ ≤ (ℵ_ α : K).ord, (ℵ₀ : K).ord ≤ ξ →
    (Target.Initial P ξ ↔ ∃ i ≤ α, (ℵ_ i : K).ord = ξ)

theorem tail {J : Type} [LinearOrder J] [WellFoundedLT J] [OrderBot J] {A : J → Type}
    [∀ i, Nonempty (A i)] (t : Full A) (k : ℵ₀ ≤ κ) (cl : t.Local (next κ))
    (π : @Projection (A ⊥) (Stage κ) t.first inferInstance) :
    @Effect (∀ j, A j) t.order κ := by
  let _ := t.order
  let _ := t.first
  have h := height k
  have c := Full.closed cl
  have z := old h c
  have u := decides h c
  have surj : Surjects (∀ j, A j) (Index (next κ)) (Set (Index κ)) :=
    Long.carry_surj t.projection (Long.carry_surj π (MapTo.onto h))
  exact ⟨⟨c,z,u,fun _ => kept z,enumerates (Order.lt_succ _) u surj⟩,same z⟩

end
end Neutral.Adjust
