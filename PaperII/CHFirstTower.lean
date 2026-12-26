import PaperII.CHFirstLimit

/-! # Semigenericity for countable towers of arbitrary countable order type -/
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
variable {e}
open HighPath.Tag
open Neutral.ListStep
variable {D : Input P} {K : Cuts a b c} {e' : Mix.Coding (D.task K).system E}
    {R : Frame e'} {J : Type} [LinearOrder J] {M : J → Set (World e')} {r : P}
    {A : Set c.ToType} {i j : J} {bnd : WithTop J}


theorem Frame.semiTower [Nonempty P] (R : Frame e') (t : Total P) (sm : #P < Order.cof a.ToType) :
    SemiTower (inferInstance : Preorder P) e'.order R.j R.h := by
  obtain ⟨g,d⟩ := Desk.often R t sm
  refine ⟨Moore.Iteration.Skolem.Closed g,R.Knows,⟨g,fun _ _ h => h⟩,R.suitable,?_⟩
  intro J lin wf cnt bot M chain r met x hx l
  have tower : Tower R M r := by
    refine ⟨fun j => d _ (chain.count j) (chain.good j),chain.mono,?_,?_,?_,t⟩
    · intro i j h
      rw [at_end]
      exact chain.prior i j j h le_rfl
    · intro f m
      apply d _ (countable_iUnion fun n => chain.count (f n))
      intro y hy z hz
      obtain ⟨n,u⟩ := upto chain.mono m (l := y) hy
      exact mem_iUnion.mpr ⟨n,chain.good (f n) y u hz⟩
    intro j b a h
    exact met j b a (fun p => by obtain ⟨q,k,g⟩ := h p; exact ⟨q,g,k⟩)
  have h := tower.reach ⊤ ⊥ (WithTop.coe_lt_top _) ∅ finite_empty
    (fun j _ => (tower.good j).good.clear) x ((tower.good ⊥).good.sub _ hx) l
  obtain ⟨s,a,⟨p,z⟩,k,u,v⟩ := h
  change p = s at u
  subst p
  exact ⟨s,a,z,k,fun j => v _ ⟨j,⟨bot_le,WithTop.coe_lt_top _⟩,rfl⟩⟩

end
end PaperII.CHFirst
