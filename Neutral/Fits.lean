import Neutral.Windows
import Neutral.Component
/-! Bounds for all four orders inside a strong limit. -/
namespace Neutral.Long.Weak
open Moore Continuum Cardinal Set Jobs
open Moore.Iteration (Surjects positive readSet)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

open Branches Random PhiTree
namespace Room
variable {ρ : K} (r : Room ρ)
include r

theorem start : #Start < ρ := by
  have s : #(Index (ℵ_ 2)) < ρ := by
    rw [mk_ord_toType,← one_add_one_eq_two,← succ_aleph]; exact r.next r.high
  have b : #(Option Bool) < ρ := mk_le_aleph0.trans_lt r.lower
  apply lt_of_le_of_lt _ (r.arrow (r.prod s (mk_nat.trans_lt r.lower)) b)
  exact mk_le_of_injective (f := fun p : Start => p.val) (by rintro ⟨x,h⟩ ⟨y,k⟩ e; cases e; rfl)

theorem collapse {X : Type} (s : #X < ρ) : #(Split.Collapse X) < ρ := by
  apply lt_of_le_of_lt _ (r.sets (r.prod (level_card.trans_lt r.high) s))
  exact mk_le_of_injective (f := fun p : Split.Collapse X => p.s)
    (by rintro ⟨x,_,_⟩ ⟨y,_,_⟩ e; cases e; rfl)

theorem condition {J : Type} (s : #J ≤ ℵ₁) : #(Condition (cube J)) < ρ := by
  apply lt_of_le_of_lt _ (r.sets (r.arrow (s.trans_lt r.high)
    (mk_le_aleph0.trans_lt r.lower : #Bool < ρ)))
  exact mk_le_of_injective (f := fun p : Condition (cube J) => p.val)
    (by rintro ⟨x,_,_⟩ ⟨y,_,_⟩ e; cases e; rfl)

theorem route {P : Type} [Preorder P] (s : #P < ρ) (T : PhiTree.Input P) :
    #(Split.Route T) < ρ := by
  have m : #Prop < ρ := mk_le_aleph0.trans_lt r.lower
  apply lt_of_le_of_lt _ (r.prod s (r.arrow s (r.arrow (nodes_small.trans_lt r.high) m)))
  exact mk_le_of_injective (f := fun p : Split.Route T => (p.base,p.W))
    (by rintro ⟨x,y,_⟩ ⟨u,v,_⟩ e; cases e; rfl)

theorem listing {J A : Type} (s : #J ≤ ℵ₁) (a : #A < ρ)
    (T : PhiTree.Input (Condition (cube J))) : #(Split.Stage T A) < ρ :=
  r.collapse (r.opt (r.plus (r.route (r.condition s) T) a))

theorem trial {J : Type} {T : PhiTree.Input (Condition (cube J))}
    (h : TreeLaw T) (L : Listing (Condition (cube J))) :
    #(Trial (residual h L) numberNodes) < ρ := by
  have n := mk_nat.trans_lt r.lower
  have e := r.sets (r.prod (nodes_small.trans_lt r.high) (r.prod n n))
  apply lt_of_le_of_lt _ e
  apply mk_le_of_injective (f := fun p : Trial (residual h L) numberNodes => (p.s : Set _))
  rintro ⟨x,_,_⟩ ⟨y,_,_⟩ e
  cases Finset.coe_injective e
  rfl

theorem compact {a b c : Game.O} (k : Game.Cuts a b c) (l : c.card < ρ)
    (R : Compact.Request) : #(Compact.Condition R k) < ρ := by
  have m := level_card.trans_lt r.high
  apply lt_of_le_of_lt _ (r.prod m (r.arrow m (r.sets ((mk_toType _).trans_lt l))))
  exact mk_le_of_injective (f := fun p : Compact.Condition R k => (p.top,p.F))
    (by rintro ⟨x,y,_,_,_,_⟩ ⟨u,v,_,_,_,_⟩ e; cases e; rfl)
open Ordinal
theorem cuts : ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧ c.card < ρ ∧ Game.Cuts a b c := by
  let u := Order.succ (ℵ₁ : Cardinal.{0})
  let v := Order.succ u
  let w := Order.succ v
  have hi : ℵ₁ < u := Order.lt_succ _
  have hj : u < v := Order.lt_succ _
  have hk : v < w := Order.lt_succ _
  have i : ω₁ < u.ord := by rw [← ord_aleph]; exact ord_lt_ord.mpr hi
  have j := ord_lt_ord.mpr hj
  have k := ord_lt_ord.mpr hk
  refine ⟨u.ord,v.ord,w.ord,i,j,k,by rw [card_ord]; exact r.next (r.next (r.next r.high)),i.trans (j.trans k),(j.trans k).le,k.le,?_,?_,?_⟩
  · rw [cof_toType,(isRegular_succ aleph0_lt_aleph_one.le).cof_ord]
    exact hi
  · rw [mk_toType,card_ord,cof_toType,
      (isRegular_succ (aleph0_lt_aleph_one.trans hi).le).cof_ord]
    exact hj
  · rw [mk_toType,card_ord,cof_toType,
      (isRegular_succ (aleph0_lt_aleph_one.trans (hi.trans hj)).le).cof_ord]
    exact hk

end Room
end
end Neutral.Long.Weak
