import Neutral.PullCube
/-! Any one random tree on a large cube comes from a relabeled
subcube with exactly ω₁ coordinates. -/
namespace Neutral.Random.Pull
open MeasureTheory Set Filter Cardinal Moore.FS Moore.Fiber Moore.PhiTree Moore.Branches
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {I J : Type}

def Local (A : Set (J → Bool)) (s : Set J) :=
  ∀ x y : J → Bool, EqOn x y s → (x ∈ A ↔ y ∈ A)

theorem small_support {A : Set (J → Bool)} (m : MeasurableSet A) :
    ∃ s : Set J, s.Countable ∧ Local A s := by
  let C := {s : Set (J → Bool) | ∃ j : J, ∃ t : Set Bool, MeasurableSet t ∧ Function.eval j ⁻¹' t = s}
  have e : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (J → Bool)) :=
    MeasurableSpace.pi_eq_generateFrom_projections.symm
  refine MeasurableSpace.generateFrom_induction C (fun B _ => ∃ s, s.Countable ∧ Local B s)
    ?_ ?_ ?_ ?_ A (e.symm ▸ m)
  · rintro _ ⟨j,t,_,rfl⟩ _
    refine ⟨{j},countable_singleton _,?_⟩
    intro x y k
    change x j ∈ t ↔ y j ∈ t
    rw [k (mem_singleton _)]
  · exact ⟨∅,countable_empty,fun _ _ _ => Iff.rfl⟩
  · rintro B _ ⟨s,c,k⟩
    exact ⟨s,c,fun x y a => not_congr (k x y a)⟩
  intro B _ h
  choose s c k using h
  refine ⟨⋃ n, s n,countable_iUnion c,?_⟩
  intro x y l
  rw [mem_iUnion,mem_iUnion]
  exact exists_congr fun n => k n x y (l.mono (subset_iUnion _ n))

theorem covers (h : ℵ₁ ≤ #J) (A : I → Set (J → Bool)) (m : ∀ i, MeasurableSet (A i))
    (size : #I ≤ ℵ₁) : ∃ e : Level ↪ J, ∀ i, Local (A i) (range e) := by
  choose s c k using fun i => small_support (m i)
  obtain ⟨f⟩ := (le_def _ _).mp (level_card.le.trans h)
  let S := (⋃ i, s i) ∪ range f
  have card : #S = #Level := by
    apply le_antisymm
    · rw [level_card]
      refine (mk_union_le _ _).trans ((add_le_add ?_ (mk_range_le.trans level_card.le)).trans_eq
        (add_eq_self aleph0_lt_aleph_one.le))
      apply (mk_iUnion_le s).trans
      refine (mul_le_mul' size ?_).trans_eq (mul_eq_self aleph0_lt_aleph_one.le)
      exact ciSup_le' fun i => (mk_le_aleph0_iff.mpr (c i).to_subtype).trans aleph0_lt_aleph_one.le
    exact (mk_congr (Equiv.ofInjective f f.injective)).le.trans (mk_le_mk_of_subset subset_union_right)
  obtain ⟨v⟩ := Cardinal.eq.mp card.symm
  let e : Level ↪ J := v.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨e,fun i x y a => k i x y (a.mono ?_)⟩
  intro j r
  let z : S := ⟨j,.inl (mem_iUnion.mpr ⟨i,r⟩)⟩
  exact ⟨v.symm z,congrArg Subtype.val (v.apply_symm_apply z)⟩

theorem reduce (h : ℵ₁ ≤ #J) (T : Input (Condition (cube J))) :
    ∃ (F : Embeds (cube Level) (cube J)) (S : Input (Condition (cube Level))), F.table S = T := by
  choose A r using fun i => realize (T i)
  obtain ⟨e,l⟩ := covers h A (fun i => (r i).1) fields_small
  let S (i) := event (cube Level) (extend e ⁻¹' A i)
  refine ⟨embedding (preserves e),S,?_⟩
  funext i
  have u := rep (preserves e) (event_rep (cube Level) (measurable e (r i).1))
  apply (u.eq (r i)).mpr
  refine Eventually.of_forall fun x => l i (extend e (project e x)) x ?_
  rintro _ ⟨a,rfl⟩
  simp only [extend,e.injective.extend_apply,project]

theorem budget (h : ℵ₁ ≤ #J) (k : Budgeted (cube Level)) : Budgeted (cube J) := by
  intro T a
  obtain ⟨F,S,rfl⟩ := reduce h T
  exact F.affordable _ (k S ((F.tree S).mp a))

end
end Neutral.Random.Pull
