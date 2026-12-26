import PaperII.PositionCone

/-! # Computing the successive cardinalities of the representatives -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

/-- A full interval of cardinalities. Representatives are ground
ordinals, which need not themselves stay initial. The forced size of
each is strictly greater than all preceding sizes on every cone.
The last clause rules out omitted cardinalities, including at limits. -/
structure Interval (P : Type) [Preorder P] (θ κ : K) (β : O) (F : O → K) : Prop where
  start : F 0 = θ
  endPoint : ∀ p : P, EqualSize p κ (F β)
  strict : ∀ i j, i < j → j ≤ β → ∀ p : P, ¬ Covers p (Index (F i)) (Index (F j))
  complete : ∀ μ, θ ≤ μ → μ ≤ κ → ∀ p : P,
    ∃ q ≤ p, ∃ i ≤ β, EqualSize q μ (F i)

/-- An interval together with the power-set calculation at each
of the adjusted positions. -/
structure Scale (P : Type) [Preorder P] (θ κ : K) (β : O) (F : O → K) : Prop
    extends Interval P θ κ β F where
  powers : ∀ i < β, Preparation.Enumerates P (F i) (F (i+1))

namespace Plan
variable {β : O} (L : Plan θ β.ToType)

def level (i : O) : K :=
  if h : i < β then L.base (Ordinal.ToType.mk ⟨i,h⟩) else L.finish

@[simp] theorem end_level : L.level β = L.finish :=
  dite_eq_right (lt_irrefl β)

theorem level_of {i : O} (h : i < β) :
    L.level i = L.base (Ordinal.ToType.mk ⟨i,h⟩) := dite_eq_left h

theorem level_to (i : β.ToType) : L.level i.toOrd.val = L.base i := by
  rw [L.level_of i.toOrd.property,show Ordinal.ToType.mk i.toOrd = i from
    Ordinal.ToType.mk.apply_symm_apply _]

theorem start_level (pos : 0 < β) : L.level 0 = θ := by
  rw [L.level_of pos,L.formula]
  apply max_eq_left
  apply ciSup_le'
  intro j
  have e := Ordinal.ToType.mk.symm.strictMono j.property
  rw [OrderIso.symm_apply_apply] at e
  exact (not_lt_of_ge bot_le (show j.val.toOrd.val < (0 : O) from e)).elim

theorem top_after {i : O} (h : i < β) {j : O} (l : i < j) :
    L.goal (Ordinal.ToType.mk ⟨i,h⟩) ≤ L.level j := by
  by_cases d : j < β
  · rw [L.level_of d]
    exact L.earlier (Ordinal.ToType.mk.strictMono (show
      (⟨i,h⟩ : Iio β) < ⟨j,d⟩ from l))
  rw [level,dite_eq_right d]
  exact L.goal_le _

theorem next_level {i : O} (h : i < β) :
    L.level (i+1) = L.goal (Ordinal.ToType.mk ⟨i,h⟩) := by
  let a : β.ToType := Ordinal.ToType.mk ⟨i,h⟩
  have upper (j : β.ToType) (lt : j.toOrd.val < i+1) : L.goal j ≤ L.goal a := by
    apply L.goal_strict.monotone
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    rw [show Ordinal.ToType.mk.symm a = ⟨i,h⟩ from Ordinal.ToType.mk.symm_apply_apply _]
    change j.toOrd.val ≤ i
    exact Order.lt_succ_iff.mp lt
  refine le_antisymm ?_ (L.top_after h (Order.lt_succ i))
  have l := (L.start a).trans (L.step a).le
  by_cases m : i + 1 < β
  · rw [L.level_of m,L.formula]
    refine max_le l (ciSup_le' fun j => upper j.val ?_)
    have e := Ordinal.ToType.mk.symm.strictMono j.property
    rw [OrderIso.symm_apply_apply] at e
    exact e
  rw [level,dite_eq_right m]
  exact max_le l (ciSup_le' fun j => upper j (lt_of_lt_of_le j.toOrd.property (not_lt.mp m)))

theorem strict_level {i j : O} (d : i < j) (e : j ≤ β) (hi : ℵ₀ ≤ θ)
    (p : L.Whole) : ¬ Covers p (Index (L.level i)) (Index (L.level j)) := by
  have h := d.trans_le e
  rw [L.level_of h]
  exact fun v => L.strict hi _ p (v.trans (old (L.top_after h d)))

theorem lower_level {i j : O} (h : i < j) (l : j ≤ β) :
    L.level i < L.level j := by
  rw [L.level_of (h.trans_le l)]
  exact (L.step _).trans_le (L.top_after (h.trans_le l) h)

theorem complete_level (hi : ℵ₀ ≤ θ) (pos : 0 < β)
    (μ : K) (l : θ ≤ μ) (e : μ ≤ L.finish) (p : L.Whole) :
    ∃ q ≤ p, ∃ i ≤ β, EqualSize q μ (L.level i) := by
  rcases e.eq_or_lt with eq|lt
  · exact ⟨p,le_rfl,β,le_rfl,old (L.end_level.le.trans_eq eq.symm),
      old (eq.le.trans_eq L.end_level.symm)⟩
  let _ : Nonempty β.ToType := ⟨Ordinal.ToType.mk ⟨0,pos⟩⟩
  obtain ⟨a,le,m⟩ := wellFounded_lt.has_min {j | μ < L.goal j} (L.past lt)
  have small : L.base a ≤ μ := by
    rw [L.formula]
    exact max_le l (ciSup_le' fun b => le_of_not_gt (fun t => m b.val t b.property))
  by_cases k : ∃ q ≤ p, Covers q (Index (L.base a)) (Index μ)
  · obtain ⟨q,b,c⟩ := k
    refine ⟨q,b,a.toOrd.val,a.toOrd.property.le,?_⟩
    rw [L.level_to]
    exact ⟨old small,c⟩
  push Not at k
  obtain ⟨f⟩ : Nonempty (Index μ ↪ Index (L.goal a)) := (le_def ..).mp
    ((mk_ord_toType _).le.trans (LT.lt.le le |>.trans_eq (mk_ord_toType _).symm))
  refine ⟨p,le_rfl,a.toOrd.val+1,Order.succ_le_of_lt a.toOrd.property,?_⟩
  rw [L.next_level a.toOrd.property,show Ordinal.ToType.mk a.toOrd = a from
    Ordinal.ToType.mk.apply_symm_apply _]
  exact ⟨L.noGap hi a p f k,old (LT.lt.le le)⟩

theorem scale (hi : ℵ₀ ≤ θ) (pos : 0 < β) {p : L.Whole}
    (l : κ ≤ L.finish) (eq : EqualSize p κ L.finish) :
    Scale (Iic p) θ κ β L.level := by
  refine ⟨⟨L.start_level pos,?_,?_,?_⟩,?_⟩
  · intro q
    rw [equal_iff,L.end_level]
    exact eq.down q.property
  · intro i j a b q g
    exact L.strict_level a b hi q.val (covers_iff.mp g)
  · intro μ d k q
    obtain ⟨s,b,i,h,e⟩ := L.complete_level hi pos μ d (k.trans l) q.val
    exact ⟨⟨s,b.trans q.property⟩,b,i,h,equal_iff.mpr e⟩
  intro i d
  rw [L.next_level d,L.level_of d]
  exact powers_below (L.powers hi _) p

end Plan

end PaperII.Position
end
