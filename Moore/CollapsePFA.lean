import Moore.CollapseStep
import Moore.Answer

/-!
# PFA suffices as the sole combinatorial hypothesis on the first side

The graph given by the filter is functional at every decided row.
Rows that are never reached may be filled with empty entries.
-/
namespace Moore.PhiTree
open Branches Set Cardinal Collapse
open scoped Classical
noncomputable section
variable {X : Type} {T : Tree X}

theorem Collapse.Step.certificate (G : Set (Step T)) (dir : DirectedOn (· ≥ ·) G)
    (meet : ∀ x, ∃ p ∈ G, p ∈ Step.visit x) : Certificate T := by
  have at_i (i : Level) : ∃ v, ∀ p ∈ G, i < p.pre.stop → v = p.pre.row i := by
    by_cases e : ∃ p ∈ G, i < p.pre.stop
    · obtain ⟨p,hp,l⟩ := e
      refine ⟨p.pre.row i,?_⟩
      intro q hq m
      obtain ⟨r,_,a,b⟩ := dir _ hp _ hq
      exact (a.1.2 i l).symm.trans (b.1.2 i m)
    exact ⟨none,fun p hp l => False.elim (e ⟨p,hp,l⟩)⟩
  choose L ok using at_i
  apply Wide.certificate_of_cover L ((fun p => p.paint.val) '' G)
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,a,b⟩ := dir _ hp _ hq
    refine ⟨r.paint.val,⟨?_,r.paint.ok.2⟩,a.2,b.2⟩
    intro z hz i hi B eq
    have v := r.legal _ hz
    exact v.2 _ hi B ((ok i r hr (hi.trans_le v.1)).symm.trans eq)
  intro x hx
  obtain ⟨p,hp,l,paint⟩ := meet x
  refine ⟨_,mem_image_of_mem _ hp,paint ⟨l,?_⟩⟩
  intro i hi B eq
  exact hx _ hi B ((ok i p hp (hi.trans_le l)).trans eq)

theorem PFA.certificate (h : PFA) (sm : #X ≤ ℵ₁) (T : Tree X) : Certificate T := by
  obtain ⟨G,_,d,_,hit⟩ := h (Step T) (Step.proper h.not_CH sm) (Step.start T) X sm
    Step.visit (fun x p _ => Step.dense x p)
  exact Step.certificate G d hit

theorem PFA.phi (h : PFA) : Phi :=
  fun _ => h.certificate (mk_set_le _ |>.trans_eq level_card)

theorem PFA.noWeak (h : PFA) : NoWeakKurepa := fun _ size T =>
  branch_bound (h.certificate size T)

theorem PFA.noSmall (h : PFA) : NoSmallWeakKurepa :=
  h.martin.noSmall h.noWeak

theorem PFA.first (h : PFA) {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (lt : ℵ_ 2 < κ) (pow : κ ^ ℵ₁ = κ) : Answer.First Syntax.phi κ :=
  Answer.first h.martin h.noWeak reg lt pow

end
end Moore.PhiTree
