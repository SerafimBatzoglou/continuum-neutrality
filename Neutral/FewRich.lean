import Neutral.Cost
/-! For a fixed ultrafilter and sequence of later nodes, only countably
many earlier nodes can have a uniformly positive predecessor probability.
No dual Banach space or pointwise limit of names is needed. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Type} {T : NamedTree (Condition μ) X}
  {p q : Condition μ} {x y z : X}

theorem few_rich (h : T.SmallChains) (U : Ultrafilter I) (z : I → X) {a : ℝ} (k : 0 < a) :
    {x | ∀ᶠ i in (U : Filter I), a ≤ μ.real (area T x (z i))}.Countable := by
  let C (p : Condition μ) x := T.active p x ∧ RichPiece U (fun i => area T x (z i)) (a/2) p
  by_contra bad
  have many : Scatter.Many T C := by
    refine ⟨fun d => d.1,fun l d => ⟨T.active_down l d.1,
      fun q b => d.2 q (b.trans l)⟩,fun c => bad (c.mono ?_)⟩
    intro x v
    obtain ⟨p,e⟩ := rich_piece U (fun i => area T x (z i)) a k v
    obtain ⟨i,m⟩ := (e p le_rfl).exists
    obtain ⟨q,b,d⟩ := hit_edge (T := T) (x := x) (y := z i)
      ((mul_pos (half_pos k) p.real_pos).trans_le m)
    exact ⟨q,d.low,fun s g => e s (g.trans b)⟩
  obtain ⟨n,lt⟩ := exists_nat_gt (1 / (a/2))
  obtain ⟨p,s,c,w,b⟩ := Scatter.many h many n
  have v : ∀ᶠ i in (U : Filter I), ∀ x ∈ s,
      a/2 * μ.real p.val ≤ μ.real (p.val ∩ area T x (z i)) :=
    (eventually_all_finset s).mpr fun x u => (w x u).2 p le_rfl
  obtain ⟨i,m⟩ := v.exists
  have f := (Finset.sum_le_sum m).trans (apart_sum b (z i))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at f
  have g := (le_of_mul_le_mul_right
    (f.trans_eq (one_mul (μ.real p.val)).symm) p.real_pos)
  exact ((div_lt_iff₀ (half_pos k)).mp lt).not_ge
    ((mul_le_mul_of_nonneg_right (by rw [c]; simp : (n : ℝ) ≤ s.card) (half_pos k).le).trans g)

end
end Neutral.Random
