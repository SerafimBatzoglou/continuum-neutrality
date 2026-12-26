import PaperII.CHFirstPlain

/-! # Totality at an individual successor -/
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


theorem total_at {X : Type} {ok : Set X → Prop} (t : Total P) (o : Often ok)
    (i : P → X) (j : Set P → X) (inj : Function.Injective j) (p : P) :
    ∃ M : Set X, M.Countable ∧ ok M ∧
      ∃ q ≤ p, ∀ D, j D ∈ M → Prefix.Dense D → ∃ y ∈ D, i y ∈ M ∧ q ≤ y := by
  obtain ⟨g,w⟩ := o
  let val (s : Finset X) (l : List s) := (g (l.map Subtype.val)).val
  let F (s : Finset X) := ⋃ l, val s l
  have cnt (s : Finset X) : (F s).Countable := countable_iUnion fun _ => (g _).property
  obtain ⟨M,c,_,cl,b⟩ := t _ i j inj ∅ countable_empty F cnt p
  refine ⟨M,c,w _ c ?_,b⟩
  intro l m x k
  have a : (↑l.toFinset : Set X) ⊆ M := fun y h => m _ (List.mem_toFinset.mp h)
  let u : List l.toFinset := l.attach.map fun z => ⟨z.val,List.mem_toFinset.mpr z.property⟩
  have e : u.map Subtype.val = l := by simp [u,Function.comp_def]
  apply cl _ a
  exact mem_iUnion.mpr ⟨u,by simpa only [val,e] using k⟩

theorem total_fiber [Nonempty P] (e' : Mix.Coding (D.task K).system E)
    (t : Total P) (sm : #P < Order.cof a.ToType) : Total (Fiber e') := by
  obtain ⟨m⟩ := marks_nonempty e'
  intro X i j inj A cnt F c u
  let L := Sum.inl (α := X) (β := World e')
  let R := Sum.inr (α := X) (β := World e')
  have o : Often fun M : Set X => ∀ s : Finset X, ↑s ⊆ M → F s ⊆ M := by
    refine ⟨fun l => ⟨_,c l.toFinset⟩,?_⟩
    intro M _ k s b
    simpa using k s.toList fun x h => b (Finset.mem_toList.mp h)
  have o1 := HighPath.pull_rule (f := L) Sum.inl_injective ((Often.include_set cnt).and o)
  have o2 := HighPath.pull_rule (f := R) Sum.inr_injective ((plain_often m t sm).and
    (Often.include_one (HighPath.Tag.next u)))
  have o3 := visit (f := L ∘ j) (Sum.inl_injective.comp inj) fun d =>
    Often.include_one (R (after d))
  have o4 := visit (f := R ∘ HighPath.Tag.next)
    (Sum.inr_injective.comp (fun _ _ h => HighPath.Tag.next.inj h)) fun y =>
    Often.include_one (L (i y))
  obtain ⟨M,k,⟨⟨sub,f⟩,⟨p,hu⟩,a,b⟩,q,l,v⟩ := total_at t (o1.and (o2.and (o3.and o4)))
    (R ∘ HighPath.Tag.past) (R ∘ before)
    (Sum.inr_injective.comp (fun _ _ h => HighPath.Tag.before.inj h)) u.base
  have met : Met (R ⁻¹' M) q := by
    intro d u h
    obtain ⟨y,z,e,g⟩ := v _ u h
    exact ⟨y,e,z,g⟩
  obtain ⟨_,_,z,e,_,h⟩ := p.one t met hu l
  refine ⟨L ⁻¹' M,k.preimage Sum.inl_injective,sub,f,z,e,?_⟩
  intro d u w
  obtain ⟨y,j,y',l⟩ := h d (a d u) w
  exact ⟨y,y',b y j,l⟩

end
end PaperII.CHFirst
