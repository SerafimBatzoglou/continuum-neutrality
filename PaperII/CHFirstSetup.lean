import PaperII.CHFirstTower

/-! # Building a tower frame at each measurable triple -/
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


theorem world_card (e : Mix.Coding T.system E) (h : ℵ₀ ≤ #(Fiber e)) :
    #(World e) = 2 ^ #(Fiber e) := by
  let f : World e → P ⊕ Set P ⊕ Fiber e ⊕ Set (Fiber e)
    | .past p => .inl p
    | .before d => .inr (.inl d)
    | .next x => .inr (.inr (.inl x))
    | .after d => .inr (.inr (.inr d))
  have inj : Function.Injective f := by intro x y k; cases x <;> cases y <;> simp_all [f]
  have low : #P ≤ #(Fiber e) := mk_le_of_injective (f := Fiber.lift e) fun _ _ k => (Prod.mk.inj k).1
  have l := (cantor #(Fiber e)).le
  have n := h.trans l
  apply le_antisymm
  · apply (mk_le_of_injective inj).trans
    simp only [mk_sum,mk_set,Cardinal.lift_id]
    exact add_le_of_le n (low.trans l) (add_le_of_le n
      (power_le_power_left two_ne_zero low) (add_le_of_le n l le_rfl))
  rw [← mk_set]
  exact mk_le_of_injective (f := HighPath.Tag.after) (fun _ _ k => HighPath.Tag.after.inj k)

theorem build [Nonempty P] (e : Mix.Coding T.system E)
    {κ : Long.K} (S : Scale Unit a b c) (hk : κ.ord = a)
    (big : κ.IsInaccessible) (sm : #P < κ)
    (wide : #c.ToType ≤ #E) (j : Small ↪ Option E) (h : Option E × Small ↪ Option E) :
    ∃ R : Frame e, R.j = j ∧ R.h = h := by
  obtain ⟨m⟩ := marks_nonempty e
  have hi : #c.ToType ≤ #(Fiber e) :=
    wide.trans (mk_le_of_injective (f := fun x : E => (Classical.arbitrary P,some x))
      fun _ _ t => Option.some.inj (Prod.mk.inj t).2)
  have size : ℵ₀ ≤ #(Fiber e) := by
    apply le_trans _ hi
    rw [mk_toType]
    exact big.aleph0_lt.le.trans
      ((card_ord κ).symm.le.trans (card_le_card (hk.le.trans S.cuts.a_le)))
  have hu : #(Reader c.ToType (World e)) ≤ #(World e) := by
    rw [world_card e size]
    exact many size ((mk_list_le_max _).trans (max_le size hi)) (world_card e size).le
  obtain ⟨C⟩ := (le_def _ _).mp hu
  have low : #(P ⊕ Set P ⊕ Small) < κ := by
    simp only [mk_sum,mk_set,Cardinal.lift_id]
    exact add_lt_of_lt big.aleph0_lt.le sm
      (add_lt_of_lt big.aleph0_lt.le (big.isStrongPrelimit sm) (small_lt big))
  have eq : #a.ToType = κ := by rw [←hk,mk_ord_toType]
  obtain ⟨f⟩ := (le_def _ _).mp (low.trans_eq eq.symm).le
  have co : Order.cof a.ToType = κ := by rw [←hk,cof_toType,big.isRegular.cof_ord]
  obtain ⟨x,z⟩ := Game.strict_bound (low.trans_eq co.symm) f
  exact ⟨⟨m,S,C,j,h,x.toOrd.val,x.toOrd.property,f.trans
    ⟨Game.up S.cuts.a_le,(up_mono S.cuts.a_le).injective⟩,
    fun y => (up_val S.cuts.a_le _).trans_lt (ToType.mk.symm.strictMono (z y))⟩,rfl,rfl⟩

variable {θ : Long.K} (s : Source θ Measurable)

def levels (t : Long.Triple θ Measurable) (i : Fin 3) :=
  if i = 0 then t.a else if i = 1 then t.b else t.c

include s in
theorem scale (t : Long.Triple θ Measurable) : Nonempty (Scale Unit t.a.ord t.b.ord t.c.ord) := by
  have ex (i) : Measurable (levels t i) := by
    unfold levels
    split_ifs
    · exact t.ma
    · exact t.mb
    exact t.mc
  let m (i) := Classical.choice (ex i)
  refine ⟨⟨stage_cuts s t,levels t,?_,?_,fun i => Classical.choice (normalize (m i)),
    fun i => (mk_le_aleph0_iff.mpr inferInstance).trans_lt (m i).inaccessible.aleph0_lt⟩⟩
  · intro i
    unfold levels coord
    split_ifs <;> rfl
  intro i j l
  unfold levels
  split_ifs <;> first | exact t.ab | exact t.bc | exact t.ab.trans t.bc | omega

theorem semi_at [Nonempty P] (i : Stage θ)
    {D : Input P} {k : Cuts (s.line i).a.ord (s.line i).b.ord (s.line i).c.ord}
    (e : Mix.Coding (D.task k).system (Aside.Labels s i))
    (t : Total P) (sm : #P < (s.line i).a) :
    SemiTower (inferInstance : Preorder P) e.order (mark s i) (paired s i) := by
  obtain ⟨S⟩ := scale s (s.line i)
  have l := s.large _ (s.line i).ma
  have w : #((s.line i).c.ord.ToType) ≤ #(Aside.Labels s i) := by
    change #((s.line i).c.ord.ToType) ≤ #(Index (2 ^ (s.line i).c))
    rw [mk_ord_toType,mk_ord_toType]
    exact (cantor _).le
  obtain ⟨R,j,h⟩ := build e S rfl l sm w (mark s i) (paired s i)
  have r := R.semiTower t (sm.trans_eq
    ((cof_toType _).trans l.isRegular.cof_ord).symm)
  rwa [j,h] at r

end
end PaperII.CHFirst
