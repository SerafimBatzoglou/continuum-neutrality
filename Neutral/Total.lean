import Neutral.Recall

/-! A direct prefix argument. Total genericity is used only on
countable models closed under indicated countable-valued functions.
In particular we need a single lower bound for the selected witnesses. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Set Continuum
open scoped Classical
noncomputable section

variable {P J : Type} [Preorder P]

def Dense (D : Set P) : Prop := ∀ p, ∃ q ≤ p, q ∈ D

/-- Existential consequence of total properness for elementary models
containing the displayed data. The dense-set tag is injective so its
membership recovers the dense set itself. There is no list forcing in this statement. -/
def Total (P : Type) [Preorder P] : Prop :=
  ∀ (X : Type) (c : P → X) (d : Set P → X) (_ : Function.Injective d)
    (A : Set X), A.Countable → ∀ F : Finset X → Set X, (∀ s, (F s).Countable) →
    ∀ p : P, ∃ M : Set X, M.Countable ∧ A ⊆ M ∧
      (∀ s : Finset X, (s : Set X) ⊆ M → F s ⊆ M) ∧
      ∃ q ≤ p, ∀ D, d D ∈ M → Dense D → ∃ t ∈ D, c t ∈ M ∧ q ≤ t

abbrev Tag (J P : Type) := J ⊕ P ⊕ Set P
def param (j : J) : Tag J P := .inl j
def cond (p : P) : Tag J P := .inr (.inl p)
def ds (s : Set P) : Tag J P := .inr (.inr s)

/-- Finite-parameter dense requests. Feedback may add countably many
further parameters, including the complete set of ordinals below a bound. -/
theorem batch (t : Total P) (p : P) (A : Set J) (a : A.Countable)
    (D : Finset J → Set P) (d : ∀ u, Dense (D u))
    (more : Finset J → P → Set J) (b : ∀ u r, (more u r).Countable) :
    ∃ q ≤ p, ∃ M : Set J, M.Countable ∧ A ⊆ M ∧
      ∀ u : Finset J, (u : Set J) ⊆ M →
        ∃ r ∈ D u, q ≤ r ∧ more u r ⊆ M := by
  let left (s : Finset (Tag J P)) := (param ⁻¹' (s : Set (Tag J P)))
  let right (s : Finset (Tag J P)) := (cond ⁻¹' (s : Set (Tag J P)))
  have il : Function.Injective (param (J := J) (P := P)) := fun _ _ => Sum.inl.inj
  have ir : Function.Injective (cond (J := J) (P := P)) :=
    fun _ _ e => Sum.inl.inj (Sum.inr.inj e)
  have sm (s) : (left s).Finite := s.finite_toSet.preimage il.injOn
  have sr (s) : (right s).Finite := s.finite_toSet.preimage ir.injOn
  let F (s : Finset (Tag J P)) := insert (ds (D (sm s).toFinset))
    (⋃ r ∈ right s, param '' more (sm s).toFinset r)
  have cnt (s) : (F s).Countable :=
    ((sr s).countable.biUnion (fun r _ => (b _ r).image _)).insert _
  obtain ⟨N,n,h,cl,q,l,g⟩ := t _ cond ds (fun _ _ e => Sum.inr.inj (Sum.inr.inj e)) (param '' A) (a.image _) F cnt p
  refine ⟨q,l,param ⁻¹' N,n.preimage il,fun j m => h (mem_image_of_mem _ m),?_⟩
  intro u sub
  let v := u.image (param (P := P))
  have vin : (v : Set (Tag J P)) ⊆ N := by
    intro x m
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
    exact sub hj
  have e : (sm v).toFinset = u := by ext; simp [left,v,il.eq_iff]
  have mem : ds (D u) ∈ N :=
    cl v vin (by simp only [F,e]; exact mem_insert _ _)
  obtain ⟨r,m,k,qr⟩ := g _ mem (d u)
  refine ⟨r,m,qr,?_⟩
  let w := insert (cond r) v
  have ew : (sm w).toFinset = u := by
    ext x
    simp [w,left,v,param,cond]
  have inw : (w : Set (Tag J P)) ⊆ N := by simpa [w] using insert_subset k vin
  intro j hj
  apply cl w inw
  simp only [F,ew]
  exact Or.inr (mem_biUnion (show r ∈ right w from Finset.mem_insert_self ..)
    (mem_image_of_mem _ hj))

theorem together [Countable J] (t : Total P) (D : J → Set P) (d : ∀ i, Dense (D i))
    (p : P) : ∃ q ≤ p, ∀ i, ∃ r ∈ D i, q ≤ r := by
  obtain ⟨_,_,h,_,q,l,g⟩ := t (Set P) (fun x => {x}) id Function.injective_id (range D) (countable_range _)
    (fun _ => ∅) (fun _ => countable_empty) p
  refine ⟨q,l,?_⟩
  intro i
  obtain ⟨r,m,_,b⟩ := g _ (h (mem_range_self i)) (d i)
  exact ⟨r,m,b⟩

end
end Neutral.ListStep.Prefix
