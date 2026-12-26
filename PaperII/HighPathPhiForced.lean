import PaperII.HighPathCertificate
import PaperII.HighPathDependency

/-!
# Literal Φ at a collapsing order
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Forest
open Moore Moore.Branches Moore.PhiTree
open Neutral.Local (Traces)
variable {p q r : P} {T : Input P} {W : Listing P} {x y z : Node}

open Moore.PhiTree.Boolean
open Continuum.Value (all_at imp_at)
open Cardinal

theorem phi {θ τ : K} [Nonempty P] (o : Iteration.Outcome P θ τ)
    (h : Neutral.WeakTree.Certified P) :
    Neutral.Boolean.Forces P Neutral.Logic.phi := by
  apply (Neutral.Boolean.force_iff o).mpr
  intro u p m
  let v (i : Fin 2) := read (u (some i))
  obtain ⟨W,A,w,c⟩ := h _ (tree (v 0) (v 1))
  let G (i : Fin 2) := if i = 0 then listed W else painted (v 1) A
  let e := fun i => write (G i)
  refine ⟨p,le_rfl,e,fun i => PsiBool.inside_of_packed o.second aleph0_lt_aleph_one.le
    o.second.larger (write_packed (G i)) _,?_⟩
  apply Neutral.Boolean.compile o Syntax.Lists.body u e ((all_at ..).mpr m)
  simp only [Syntax.Lists.body,eval,valid_eq,output_eq,Sum.elim_inl,Sum.elim_inr,e,read_write]
  exact (imp_at ..).mpr (fun q _ => Neutral.WeakTree.output_of_entries w c q)

end Forest

end
end PaperII.HighPath
