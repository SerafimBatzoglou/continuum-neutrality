import PaperII.CHSecondTest
import PaperII.CHSecondCollapse
import PaperII.CHSecondUniform
import PaperII.CHSecondCommon
import PaperII.CHSecondAnswer
import PaperII.CHSecondTowerStep
/-! # All three concrete letters on a single label book -/
namespace PaperII.Small
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open CHSecond
open scoped Classical
noncomputable section
variable {θ : Long.K} {P E : Type} [Preorder P]

open Ordinal

theorem room (i : Stage θ) :
    2 ^ (max #(Weak.P i) 𝔠) ≤ #(Weak.labels θ i) := by
  obtain ⟨r,_,l⟩ := Weak.enough i
  rw [Weak.labels,Weak.code,mk_ord_toType]
  exact power_le_power_left two_ne_zero (max_le l.le (r.closed r.lower).le)

theorem short (h : θ.IsInaccessible) (i : Stage θ) : #(Weak.Q i) < θ := by
  have p := (Weak.enough i).2.2.trans (Weak.width h i)
  have l := option_small h (Weak.bounded_labels h i)
  rw [Weak.Q,Long.Next,mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact mul_lt_of_lt h.aleph0_lt.le p l

theorem steps (h : θ.IsInaccessible) (big : ℵ₁ < θ) :
    Steps big (test (Weak.labels θ)) where
  collapse := by
    intro i O t
    let _ := O
    obtain ⟨r,a,b⟩ := Weak.enough i
    let X := i.toOrd.val.ToType
    have u : #X < Weak.cap i := by rw [mk_toType,← past_card]; exact a
    have v : #(Set (Weak.P i × Split.Collapse X)) ≤ #(Weak.labels θ i) := by
      rw [Weak.labels,Weak.code,mk_ord_toType]
      exact le_trans (r.sets (r.prod b (ClosedStep.size r u))).le (cantor _).le
    obtain ⟨c⟩ := Mix.code (ClosedStep.collapse (Weak.P i) X) v
    obtain ⟨m,g,d⟩ := ClosedStep.solution t c
    exact ⟨c.order,⟨c.law,m,g,_,_,c,rfl⟩,fun p => d ⟨Ordinal.ToType.mk ⟨0,p⟩⟩⟩
  diagram := by
    intro i O t top u r _
    let _ := O
    let R := Filter.request (θ := θ) (P := Weak.P i) u
    obtain ⟨c⟩ := (R.task t).code (room i)
    have m := Filter.Request.common_step c
    have g := Stages.tower_step t c
    have k := (Weak.enough i).2.2.trans (Weak.width h i)
    exact ⟨c.order,⟨c.law,m,g,_,_,c,rfl⟩,Filter.step (u := u) big top k r t c (short h i)⟩
  lists := by
    intro i O t N
    let _ := O
    obtain ⟨c⟩ := (Uniform.task N t).code (room i)
    have m := Lists.common N c
    have g := Stages.tower_step t c
    exact ⟨c.order,⟨c.law,m,g,_,_,c,rfl⟩,uniform_step N t c⟩

theorem low (h : θ.IsInaccessible) (pr : Preservation (test (Weak.labels θ))) : Low θ Q :=
  second h (Weak.bounded_labels h) pr (steps h (Iteration.Ground.Prepared.of_inaccessible h).large)

end
end PaperII.Small
