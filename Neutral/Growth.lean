import Neutral.Fits
/-! Any forcing smaller than the stage capacity preserves that
cardinal and has fewer than that many names for subsets of each
smaller ground set. -/
namespace Neutral.Long.Weak
open Moore Continuum Cardinal Set Jobs
open Moore.Iteration (Surjects positive readSet)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}


variable {ρ : K} {P : Type} [Preorder P]

theorem small_chain (l : #P < ρ) : ChainCondition ρ P := by
  intro f
  have b : ¬Function.Injective f := by
    intro h
    exact l.not_ge ((mk_ord_toType ρ).symm.le.trans (mk_le_of_injective h))
  unfold Function.Injective at b
  push Not at b
  obtain ⟨i,j,e,n⟩ := b
  exact ⟨i,j,n,_,le_rfl,e.le⟩

structure Stays (P : Type) [Preorder P] (ρ : K) : Prop where
  above : ∀ κ, ρ ≤ κ → Preparation.Preserved P κ
  few : ∀ X : Type, #X < ρ → #(X → Value P) < ρ

theorem Room.stays (r : Room ρ) (s : #P < ρ) : Stays P ρ := by
  let a := max ℵ₀ #P
  have h : ℵ₀ ≤ a := le_max_left _ _
  have k : a < ρ := max_lt r.lower s
  have cc : ChainCondition (Order.succ a) P :=
    small_chain ((le_max_right _ _).trans_lt (Order.lt_succ _))
  refine ⟨fun _ l => Iteration.preserved_above (isRegular_succ h) (h.trans_lt (Order.lt_succ _))
    cc ((Order.succ_le_of_lt k).trans l),?_⟩
  intro X x
  apply r.arrow x
  apply lt_of_le_of_lt _ (r.sets s)
  apply mk_le_of_injective (f := fun v : Value P => {p | v.atCond p})
  intro u v e
  exact Value.ext fun p => Set.ext_iff.mp e p

structure FitsOrder (P : Type) [Preorder P] (ρ : K) : Prop where
  small : #P < ρ
  proper : PhiTree.Proper P
  keeps : Stays P ρ

theorem Room.fits (r : Room ρ) (s : #P < ρ) (p : PhiTree.Proper P) : FitsOrder P ρ :=
  ⟨s,p,r.stays s⟩

end
end Neutral.Long.Weak
