import PaperII.CHSecondTest
import PaperII.CHSecondHull
/-! # Serving a list request by a common lift -/
namespace PaperII.Small
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open CHSecond
open scoped Classical
noncomputable section
variable {θ : Long.K} {P E : Type} [Preorder P]

namespace Lists
open Stages
variable (N : Input P) {t : Total P} {δ : I}

/-- A tower master sees the deciding row only densely. Its table
of possible values is still bounded by the second model. -/
theorem predense (t : Total P) (lim : AtLimit δ) (M : Set P) (mc : M.Countable) :
    (Uniform.task N t).SparseAt δ (fun p => Master p M (Uniform.fixed N δ)) := by
  intro η l
  let B := fun p => ∃ q ∈ M, q ∈ Uniform.fixed N δ ∧ p ≤ q
  obtain ⟨D,w,sp,k,b⟩ := Uniform.sparse N t lim M mc (B := B) (fun _ v => v) η l
  refine ⟨D,w,sp,k,?_⟩
  intro f a p g
  apply Value.regular
  intro r h
  obtain ⟨q,m,d,u,i,j⟩ := g r h
  exact ⟨u,i,b f a _ ⟨q,m,d,j⟩⟩

def rule (c : Mix.Coding (Uniform.task N t).system E) : Iteration.Skolem.Rule (Tag c)
  | [.lvl δ] => ⟨{Tag.request (Uniform.fixed N δ)},countable_singleton _⟩
  | _ => ⟨∅,countable_empty⟩

theorem common [Nonempty P] (c : Mix.Coding (Uniform.task N t).system E) :
    Towers.Common (inferInstance : Preorder P) c.order (Towers.generic inferInstance) := by
  refine ⟨Stages.Good c (rule N c),Gap c (rule N c),often ..,suitable c _,?_⟩
  intro M k G g x z b
  have j := (k.good 0).generic g
  have xm : x ∈ (k.good 0).model.names := by rw [(k.good 0).names]; exact z
  have sp := predense N t (k.good 0).model.limit _ (k.good 1).model.small
  obtain ⟨J,e,u,w⟩ := ModelOf.complete t j xm b sp
  obtain ⟨v,d⟩ := (k.good 0).meets e
  refine ⟨J,v,d,u,?_⟩
  intro r l h
  have i := ((k.good 1).model.level _).mpr (increasing k Nat.zero_lt_one)
  exact w r l ((k.good 1).master (h 0) _
    ((k.good 1).extra [Tag.lvl _] (by simpa using i) (mem_singleton _))
    (N.decide t (k.good 0).model.limit))

end Lists

end
end PaperII.Small
