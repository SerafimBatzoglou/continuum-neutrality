import Moore.SmallMartin

/-!
# A tree of restrictions in the ground model

The negative weak Kurepa hypothesis already bounds the number
of possible limits of a family of at most ℵ₁ sets, when every
bounded initial segment of a limit comes from that family.
No guessing model is needed for the preservation step.
-/

namespace Moore.PhiTree
open Moore.Branches Set Cardinal
noncomputable section

/-- Ground negation of the weak Kurepa hypothesis at ω₁. -/
def NoWeakKurepa : Prop :=
  ∀ (X : Type), #X ≤ ℵ₁ → ∀ T : Tree X, #(Branch T) ≤ ℵ₁

namespace Restrictions
variable {X : Type} (ht : X → Level) (U : Set (Set X))

def cut (i : Level) (s : Set X) : Set X := {x ∈ s | ht x ≤ i}

theorem nested {i j : Level} (h : i ≤ j) (s : Set X) :
    cut ht i (cut ht j s) = cut ht i s := by
  ext x
  exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,m.2.trans h⟩,m.2⟩⟩

def limits : Set (Set X) :=
  {s | ∀ i, ∃ u ∈ U, cut ht i s = cut ht i u}

def segments : Set (Level × Set X) :=
  {t | ∃ u ∈ U, t.2 = cut ht t.1 u}

theorem size (sm : #U ≤ ℵ₁) : #(segments ht U) ≤ ℵ₁ := by
  let f := fun x : Level × U => (x.1,cut ht x.1 x.2.val)
  have sub : segments ht U ⊆ range f := by
    rintro ⟨i,s⟩ ⟨u,m,e⟩
    exact ⟨(i,⟨u,m⟩),Prod.ext rfl e.symm⟩
  exact (mk_le_mk_of_subset sub).trans (mk_range_le.trans
    (Continuum.Iteration.ListName.prod aleph0_lt_aleph_one.le level_card.le sm))

def tree : Tree (segments ht U) where
  ht t := t.val.1
  rel s t := s.val.1 ≤ t.val.1 ∧ s.val.2 = cut ht s.val.1 t.val.2
  refl t := by
    obtain ⟨u,_,e⟩ := t.property
    exact ⟨le_rfl,by rw [e,nested ht le_rfl]⟩
  trans := by
    intro r s t rs st
    exact ⟨rs.1.trans st.1,by rw [rs.2,st.2,nested ht rs.1]⟩
  mono := fun a => a.1
  pred := by
    intro t i hi
    obtain ⟨u,m,e⟩ := t.property
    exact ⟨⟨(i,cut ht i u),u,m,rfl⟩,⟨hi,by dsimp; rw [e,nested ht hi]⟩,rfl⟩
  unique := by
    intro r s t rt st e
    exact Subtype.ext (Prod.ext e (by rw [rt.2,st.2,e]))

def branch (s : limits ht U) : Branch (tree ht U) where
  node i := ⟨(i,cut ht i s.val),s.property i⟩
  height _ := rfl
  chain := fun h => ⟨h,(nested ht h _).symm⟩

theorem distinct : Function.Injective (branch ht U) := by
  intro s t eq
  apply Subtype.ext
  ext x
  have e : cut ht (ht x) s.val = cut ht (ht x) t.val :=
    congrArg (fun B : Branch (tree ht U) => (B.node (ht x)).val.2) eq
  exact ⟨fun m => (show x ∈ cut ht (ht x) t.val from e ▸ ⟨m,le_rfl⟩).1,
    fun m => (show x ∈ cut ht (ht x) s.val from e.symm ▸ ⟨m,le_rfl⟩).1⟩

theorem bound (h : NoWeakKurepa) (sm : #U ≤ ℵ₁) :
    #(limits ht U) ≤ ℵ₁ :=
  (mk_le_of_injective (distinct ht U)).trans (h _ (size ht U sm) (tree ht U))

end Restrictions
end
end Moore.PhiTree

