import Neutral.OldLabels
/-! What remains fixed at the bottom of the optional preparation. -/
namespace Neutral.Adjust
open Moore Continuum Cardinal Set Preparation
open Moore.Iteration (Surjects)
open Value (some_at)
open scoped Classical
noncomputable section
variable {κ ρ θ : K} {X : Type}

variable {P : Type} [Preorder P]

def GroundSubsets (P : Type) [Preorder P] (X : Type) :=
  ∀ f : X → Value P, ∀ p, ∃ q ≤ p, ∃ S : Set X, ∀ i, ∀ r ≤ q, (f i).atCond r ↔ i ∈ S

structure Protect (P : Type) [Preorder P] (θ : K) : Prop where
  short : Old P (next θ)
  keep : ∀ κ ≤ θ, Preserved P κ
  set : GroundSubsets P (Index θ)
  family : ∀ κ < θ, GroundSubsets P (Set (Index κ))
  graphs : ∀ κ < θ, GroundSubsets P (Index κ × Set (Index κ))

theorem protect (h : θ.IsInaccessible) (s : Step P θ) : Protect P θ := by
  have r : Long.Weak.Room θ := ⟨(Iteration.Ground.Prepared.of_inaccessible h).large,h.isStrongPrelimit⟩
  have l : θ < next θ := Order.lt_succ _
  refine ⟨s.short,fun _ k => s.keep _ (k.trans l.le),
    s.subset _ ((mk_ord_toType θ).trans_lt l),?_,?_⟩
  · intro κ v
    exact s.subset _ ((r.sets ((mk_ord_toType κ).trans_lt v)).trans l)
  intro κ v
  have b := (mk_ord_toType κ).trans_lt v
  exact s.subset _ ((r.prod b (r.sets b)).trans l)

theorem first {J : Type} [LinearOrder J] [WellFoundedLT J] [OrderBot J] {A : J → Type}
    [∀ i, Nonempty (A i)] (h : θ.IsInaccessible) (t : Full A) (cl : t.Local (next θ))
    (π : @Projection (A ⊥) (Stage θ) t.first inferInstance) :
    @Protect (∀ j, A j) t.order θ :=
  let _ := t.order
  protect h (tail t h.aleph0_lt.le cl π).toStep

end
end Neutral.Adjust
