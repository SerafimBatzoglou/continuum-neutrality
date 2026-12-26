import Neutral.AllPages
/-! Choosing stage capacities without an inaccessible below θ.
Preserving a strong limit by forcing of smaller size does not
require the strong limit to be regular. -/
namespace Neutral.Long.Weak
open Moore Continuum Cardinal Set Jobs
open Moore.Iteration (Surjects positive readSet)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}


structure Room (ρ : K) : Prop where
  high : ℵ₁ < ρ
  closed : ρ.IsStrongPrelimit

def rise (a : K) : ℕ → K
  | 0 => a
  | n+1 => 2 ^ rise a n

def space (a : K) := ⨆ n, rise a n

theorem fits (a : K) : a < space a ∧ (space a).IsStrongPrelimit := by
  have m (n : ℕ) : rise a n ≤ space a := le_ciSup bddAbove_of_small n
  refine ⟨(cantor a).trans_le (m 1),?_⟩
  intro b k
  obtain ⟨n,l⟩ := exists_lt_of_lt_ciSup k
  have z : 2 ^ b ≤ rise a (n+1) := power_le_power_left (by norm_num : (2 : K) ≠ 0) l.le
  exact z.trans_lt ((cantor (rise a (n+1))).trans_le (m (n+2)))

theorem space_lt (h : θ.IsInaccessible) {a : K} (l : a < θ) : space a < θ := by
  apply iSup_lt_of_lt_cof_ord (mk_nat.trans_lt (h.aleph0_lt.trans_le h.le_cof_ord))
  intro n
  induction n with
  | zero => exact l
  | succ n ih => exact h.isStrongPrelimit ih

abbrev code (ρ : K) := Index (2 ^ ρ)
def base (i : Stage θ) (f : ∀ j : Stage θ, j < i → K) :=
  max (max ℵ₁ #(Iio i)) (2 ^ #(Σ j : Iio i, Option (code (f j.val j.property))))

def cap : Stage θ → K :=
  (wellFounded_lt (α := Stage θ)).fix (C := fun _ => K) fun i f => space (base i f)

theorem expand (i : Stage θ) : cap i = space (base i fun j _ => cap j) :=
  WellFounded.fix_eq _ _ _

def labels (θ : K) : Book θ := fun i => code (cap i)

theorem width (h : θ.IsInaccessible) (i : Stage θ) : cap i < θ := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [expand]
    apply space_lt h
    apply max_lt (max_lt (Iteration.Ground.Prepared.of_inaccessible h).large (past_small i))
    apply h.isStrongPrelimit
    rw [mk_sigma]
    apply sum_lt_of_isRegular h.isRegular (past_small i)
    intro j
    apply option_small h
    rw [code,mk_ord_toType]
    exact h.isStrongPrelimit (ih _ j.property)

theorem bounded_labels (h : θ.IsInaccessible) : Bounded (labels θ) := by
  intro i
  rw [labels,code,mk_ord_toType]
  exact h.isStrongPrelimit (width h i)

theorem enough (i : Stage θ) :
    Room (cap i) ∧ #(Iio i) < cap i ∧ #(Past (labels θ) i) < cap i := by
  rw [expand i]
  obtain ⟨k,v⟩ := fits (base i fun j _ => cap j)
  obtain ⟨a,b⟩ := max_lt_iff.mp k
  refine ⟨⟨(max_lt_iff.mp a).1,v⟩,(max_lt_iff.mp a).2,?_⟩
  apply (mk_le_of_injective (graph_inj i)).trans_lt
  rw [mk_set]
  exact b

namespace Room
variable {ρ : K} (r : Room ρ)
include r

theorem lower : ℵ₀ < ρ := aleph0_lt_aleph_one.trans r.high
theorem next {α : K} (l : α < ρ) : Order.succ α < ρ :=
  (Order.succ_le_of_lt (cantor α)).trans_lt (r.closed l)

theorem prod {X Y : Type} (h : #X < ρ) (k : #Y < ρ) : #(X × Y) < ρ := by
  rw [mk_prod,lift_id,lift_id]
  exact mul_lt_of_lt r.lower.le h k

theorem sets {X : Type} (h : #X < ρ) : #(Set X) < ρ := by
  rw [mk_set]; exact r.closed h

theorem arrow {X Y : Type} (h : #X < ρ) (k : #Y < ρ) : #(X → Y) < ρ := by
  let f (u : X → Y) : Set (X × Y) := {p | u p.1 = p.2}
  apply lt_of_le_of_lt _ (r.sets (r.prod h k))
  refine mk_le_of_injective (f := f) ?_
  intro u v e
  funext x
  have m : (x,v x) ∈ f v := rfl
  rwa [← e] at m

theorem plus {X Y : Type} (h : #X < ρ) (k : #Y < ρ) : #(X ⊕ Y) < ρ := by
  rw [mk_sum,lift_id,lift_id]
  exact add_lt_of_lt r.lower.le h k

theorem opt {X : Type} (h : #X < ρ) : #(Option X) < ρ := by
  rw [mk_option]
  exact add_lt_of_lt r.lower.le h (one_lt_aleph0.trans r.lower)

theorem letters {X : Type} (h : #X < ρ) : #(Set (X × Index ρ)) ≤ #(code ρ) := by
  rw [mk_set,mk_prod,lift_id,lift_id,code,mk_ord_toType,mk_ord_toType]
  exact power_le_power_left (by norm_num) (mul_le_of_le r.lower.le h.le le_rfl)
end Room

end
end Neutral.Long.Weak
