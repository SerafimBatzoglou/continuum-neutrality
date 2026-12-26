import Neutral.LargePiece
import Neutral.Scattered
/-! Actual probabilities attached to comparable pairs. We use the sum
of the two directed probabilities as a symmetric upper bound. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Type} {T : NamedTree (Condition μ) X}
  {p q : Condition μ} {x y z : X}

structure Edge (T : NamedTree (Condition μ) X) (p : Condition μ) (x y : X) : Prop where
  low : T.active p x
  high : T.active p y
  le : T.below p x y

omit [IsProbabilityMeasure μ] in
theorem Edge.down (a : Edge T p x y) (l : q ≤ p) : Edge T q x y :=
  ⟨T.active_down l a.low,T.active_down l a.high,T.below_down l a.le⟩

def link (T : NamedTree (Condition μ) X) (x y : X) :=
  Value.close fun p => Edge T p x y

def area (T : NamedTree (Condition μ) X) (x y : X) := (realize (link T x y)).choose
theorem area_rep (T : NamedTree (Condition μ) X) (x y : X) :
    Represents (link T x y) (area T x y) := (realize (link T x y)).choose_spec

theorem Edge.area (a : Edge T p x y) : p.val ≤ᵐ[μ] Random.area T x y :=
  ((area_rep T x y).2 _).mp fun q l => ⟨q,le_rfl,a.down l⟩

theorem edge_on (h : p.val ⊆ area T x y) : ∃ q ≤ p, Edge T q x y :=
  ((area_rep T x y).2 p).mpr (Eventually.of_forall fun _ a => h a) p le_rfl

theorem hit_edge (h : 0 < μ.real (p.val ∩ area T x y)) :
    ∃ q ≤ p, Edge T q x y := by
  have u : μ (p.val ∩ area T x y) ≠ 0 := fun z => h.ne' (by simp [measureReal_def,z])
  let t : Condition μ := ⟨_,p.meas.inter (area_rep T x y).1,u⟩
  obtain ⟨q,l,e⟩ := edge_on (p := t) (T := T) (x := x) (y := y) inter_subset_right
  exact ⟨q,l.trans (show t ≤ p from inter_subset_left),e⟩

def cost (T : NamedTree (Condition μ) X) (x y : X) :=
  μ.real (area T x y) + μ.real (area T y x)

theorem cost_nonneg (T : NamedTree (Condition μ) X) (x y : X) : 0 ≤ cost T x y :=
  add_nonneg measureReal_nonneg measureReal_nonneg

theorem cost_flip (T : NamedTree (Condition μ) X) (x y : X) : cost T x y = cost T y x :=
  add_comm _ _

theorem cost_eq (h : y ∉ T.preds x) : cost T x y = μ.real (area T x y) := by
  have z : μ (area T y x) = 0 := by
    by_contra v
    let r : Condition μ := ⟨_,(area_rep T y x).1,v⟩
    obtain ⟨q,_,d⟩ := edge_on (p := r) (T := T) (x := y) (y := x) Subset.rfl
    exact h ⟨q,d.le⟩
  simp [cost,measureReal_def,z]

theorem apart_zero (a : Scatter.apart T p x y) (z : X) :
    AEDisjoint μ (p.val ∩ area T x z) (p.val ∩ area T y z) := by
  change μ _ = 0
  by_contra b
  let q : Condition μ := ⟨_,(p.meas.inter (area_rep T x z).1).inter
    (p.meas.inter (area_rep T y z).1),b⟩
  have qp : q ≤ p := fun _ e => e.1.1
  obtain ⟨r,k,d⟩ := edge_on (p := q) (T := T) (x := x) (y := z) (fun _ e => e.1.2)
  obtain ⟨s,l,g⟩ := edge_on (p := r) (T := T) (x := y) (y := z)
    (fun _ e => ((show r.val ⊆ q.val from k) e).2.2)
  obtain ⟨t,m,v⟩ := T.linear (d.down l).le g.le
  exact a.2 t (m.trans (l.trans (k.trans qp))) v

theorem apart_sum {s : Finset X} (a : (↑s : Set X).Pairwise (Scatter.apart T p)) (z) :
    ∑ x ∈ s, μ.real (p.val ∩ area T x z) ≤ μ.real p.val := by
  have dis : (↑s : Set X).Pairwise (Function.onFun (AEDisjoint μ)
      (fun x => p.val ∩ area T x z)) := fun _ i _ j n => apart_zero (a i j n) z
  rw [← measureReal_biUnion_finset₀ dis
    (fun x _ => (p.meas.inter (area_rep T x z).1).nullMeasurableSet)]
  exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_left)

end
end Neutral.Random
