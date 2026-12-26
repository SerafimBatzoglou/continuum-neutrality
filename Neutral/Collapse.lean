import Neutral.NoNew
import Continuum.ChainPreservation
/-! One closed order lists the old partial branches and collapses
the stage ordinal. We keep the range arbitrary here. -/
namespace Neutral.Split
open Moore Moore.Branches Moore.Fiber Moore.PhiTree Set
open Continuum (CCC Compatible Incompatible)
open scoped Classical
noncomputable section
variable {P D : Type} [Preorder P] [Preorder D]

structure Collapse (X : Type) where
  s : Set (Level × X)
  count : s.Countable
  fn : ∀ {i x y}, (i,x) ∈ s → (i,y) ∈ s → x = y

open Cardinal
namespace Collapse
variable {X : Type}

instance : Preorder (Collapse X) := Preorder.lift (fun p => OrderDual.toDual p.s)
instance : Nonempty (Collapse X) := ⟨⟨∅,countable_empty,by simp⟩⟩

theorem closed : Closed (Collapse X) := by
  intro A _ c h
  refine ⟨⟨⋃ p ∈ A, p.s,c.biUnion (fun p _ => p.count),?_⟩,?_⟩
  · intro i x y u v
    obtain ⟨p,a,m⟩ := mem_iUnion₂.mp u
    obtain ⟨q,b,n⟩ := mem_iUnion₂.mp v
    rcases eq_or_ne p q with rfl|ne
    · exact p.fn m n
    rcases h a b ne with l|k
    · exact p.fn m ((show q.s ⊆ p.s from l) n)
    exact q.fn ((show p.s ⊆ q.s from k) m) n
  intro p t
  exact subset_iUnion₂_of_subset p t Subset.rfl

theorem short : Continuum.ShortClosed ℵ₁ (Collapse X) := by
  intro i f h
  have : Countable (Iio i) := Continuum.mu_initial i
  rcases (range f).eq_empty_or_nonempty with e|n
  · exact ⟨Classical.arbitrary _,fun j => (e ▸ mem_range_self (f := f) j : f j ∈ (∅ : Set _)).elim⟩
  obtain ⟨q,a⟩ := closed _ n (countable_range _) h.isChain_range
  exact ⟨q,fun j => a _ ⟨j,rfl⟩⟩

theorem put (p : Collapse X) (i : Level) (h : i ∉ Prod.fst '' p.s) (x : X) :
    ∃ q ≤ p, (i,x) ∈ q.s := by
  refine ⟨⟨insert (i,x) p.s,p.count.insert _,?_⟩,subset_insert _ _,mem_insert _ _⟩
  rintro j y z (e|m) (g|n)
  · exact congrArg Prod.snd (e.trans g.symm)
  · exact (h ⟨_,n,congrArg Prod.fst e⟩).elim
  · exact (h ⟨_,m,congrArg Prod.fst g⟩).elim
  exact p.fn m n

theorem hit (p : Collapse X) (x : X) : ∃ q ≤ p, ∃ i, (i,x) ∈ q.s := by
  have := level_uncountable
  obtain ⟨i,_,m⟩ := not_subset.mp fun e => not_countable_univ ((p.count.image Prod.fst).mono e)
  obtain ⟨q,l,t⟩ := put p i m x
  exact ⟨q,l,i,t⟩

theorem at_index [Nonempty X] (p : Collapse X) (i : Level) : ∃ q ≤ p, ∃ x, (i,x) ∈ q.s := by
  by_cases k : i ∈ Prod.fst '' p.s
  · obtain ⟨⟨j,x⟩,m,rfl⟩ := k
    exact ⟨p,le_rfl,x,m⟩
  obtain ⟨q,l,m⟩ := put p i k (Classical.arbitrary X)
  exact ⟨q,l,_,m⟩

end Collapse
end
end Neutral.Split
