import Neutral.ShrinkCube
import Moore.PhiRealization
import Neutral.Vary
/-! Include the zero-coordinate cube among the requests. It yields
the ordinary tree sentence already in the prepared model. -/
namespace Neutral.Random
open MeasureTheory Moore Moore.Branches Moore.PhiTree Set
noncomputable section

def BothCubes := Budgeted (cube Empty) ∧ Budgeted (cube Level)

theorem trivial_phi (h : Budgeted (cube Empty)) : Phi := by
  intro D S
  let P := Condition (cube Empty)
  let p : P := ⟨Set.univ,MeasurableSet.univ,by simp⟩
  have d : DirectedSet (Set.univ : Set P) := by
    intro q _ r _
    obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero r.pos
    exact ⟨q,mem_univ _,le_rfl,show q.val ⊆ r.val from fun z _ => Subsingleton.elim y z ▸ hy⟩
  obtain ⟨L,A,e,c⟩ := certified h _ (constant_law P S)
  apply realized_certificate d e c _ (realizes_of_bits S (constant_bits ⟨p,mem_univ _⟩ S))
  intro i
  obtain ⟨q,_,v⟩ := (requests_dense e c i).1 p
  exact ⟨q,mem_univ _,v⟩

theorem weak_joint (h : BothCubes) (k : Compact.Solves) (a b : Logic.Claim) :
    Syntax.Holds (Logic.first a).sentence ∧ Syntax.Holds (Logic.second b).sentence :=
  k.joint (trivial_phi h.1) a b

end
end Neutral.Random
