import PaperII.CHFirstPool

/-! # The common-lift theorem for the first CH coordinate -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e} (m : Marks e)

variable [Nonempty P] {D : Input P} {K : Cuts a b c}
  (e' : Mix.Coding (D.task K).system E)

theorem common (j : Small ↪ Option E) (h : Total P) (sm : #P < Order.cof a.ToType) :
    Towers.Common (inferInstance : Preorder P) e'.order (master j) := by
  obtain ⟨m⟩ := marks_nonempty e'
  let F (S : Set (World e')) := test D a b (m.points S) j
  let knows : Towers.Knows (World e') := fun u S => F '' u ⊆ S
  have suit : Towers.Suitable knows := fun u c => Often.include_set (c.image F)
  have ok := (model_often m h sm).and (rich_often.and
    ((predict_often m D).and (well_often m)))
  refine ⟨_,knows,ok,suit,?_⟩
  intro M chain G g x hx bx
  obtain ⟨A,B,C,V⟩ := chain.good 0
  have k : F (M 0) ∈ M 1 := chain.prior 0 1 1 (by decide) le_rfl
    (mem_image_of_mem _ (mem_image_of_mem M (show 0 ∈ Ico (0 : ℕ) 1 from ⟨le_rfl,by decide⟩)))
  let R (p : P) := ∀ n, master j (M (n+1)) p
  have cap := captures D j (m.points (M 0)) h A.small V (chain.count 1) k
    (R := R) (fun _ u => u 0)
  obtain ⟨H,d,v,z,t⟩ := lift A B C g (u := x) hx bx cap
  exact ⟨H,d,v,z,fun r b l => t r ⟨b,l⟩⟩

end
end PaperII.CHFirst
