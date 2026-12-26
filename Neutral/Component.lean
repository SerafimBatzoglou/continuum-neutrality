import Neutral.Receipt
import Moore.SmallMA
import Moore.CollapseProper
namespace Neutral.Jobs
open Moore Continuum Cardinal Set Branches
open Moore.PhiTree (Proper ccc_proper)
open Moore.Iteration (Surjects)
open scoped Classical
noncomputable section

theorem directed_closed (X : Type) : PhiTree.Collapse.Closed (Split.Collapse X) := by
  intro A c _ h
  refine ⟨⟨⋃ p ∈ A, p.s,c.biUnion (fun p _ => p.count),?_⟩,?_⟩
  · intro i x y u v
    obtain ⟨p,a,m⟩ := mem_iUnion₂.mp u
    obtain ⟨q,b,n⟩ := mem_iUnion₂.mp v
    obtain ⟨r,_,l,k⟩ := h p a q b
    exact r.fn ((show p.s ⊆ r.s from l) m) ((show q.s ⊆ r.s from k) n)
  intro p t
  exact subset_iUnion₂_of_subset p t Subset.rfl

theorem closed_proper {P : Type} [Preorder P] (h : PhiTree.Collapse.Closed P) :
    Proper P := by
  apply h.proper id monotone_id (fun _ r l => ⟨r,l,le_rfl⟩)
  intro A anti b
  by_cases x : ∃ a ∈ A, Compatible b a
  · obtain ⟨a,m,r,l,k⟩ := x
    refine ⟨r,l,(countable_singleton (⟨a,m⟩ : A)).mono ?_⟩
    rintro p ⟨q,u,v⟩
    apply Subtype.ext
    by_contra e
    exact anti p.property m e ⟨q,v,u.trans k⟩
  exact ⟨b,le_rfl,countable_empty.mono fun p z => (x ⟨_,p.property,z⟩).elim⟩

theorem drops {A X : Type} [Nonempty A] (f : A ↪ X) :
    Surjects (Split.Collapse X) Level A :=
  Iteration.from_partial (Classical.arbitrary A) (fun i y p => (i,f y) ∈ p.s)
    (fun _ _ _ _ l m => l m) (fun _ _ _ p u v => f.injective (p.fn u v))
    (fun p y => p.hit (f y))

abbrev Start := Cohen.AddReals (Index (ℵ_ 2))

theorem start :
    CCC Start ∧ Proper Start ∧ Iteration.SeparateReals Start (ℵ_ 2) := by
  have h : CCC Start := Thins.ccc (Cohen.thins isRegular_aleph0 Delta.finite_roots)
  exact ⟨h,ccc_proper h,Iteration.cohen_reals (Projection.id _)⟩

open Random Compact
open PhiTree (TreeLaw Listing Complete Node residual)

theorem prepare {A J : Type} (s : #J ≤ ℵ₁) (big : ℵ₁ < Cardinal.continuum.{0})
    {T : PhiTree.Input (Random.Condition (cube J))} (v : TreeLaw T) :
    Proper (Split.Stage T A) ∧ ShortClosed ℵ₁ (Split.Stage T A) ∧
    (Nonempty A → Surjects (Split.Stage T A) Level A) ∧ Split.Exhaust T A := by
  refine ⟨closed_proper (directed_closed _),Split.Collapse.short,?_,Split.cube_exhausted s big v⟩
  intro n
  exact drops ⟨fun x => some (.inr x),fun _ _ e => Sum.inr.inj (Option.some.inj e)⟩

theorem finite_stage {J : Type} {T : PhiTree.Input (Random.Condition (cube J))}
    {L : Listing (Random.Condition (cube J))} (h : TreeLaw T) (e : Complete T L) :
    Proper (Trial (residual h L) numberNodes) ∧
    ∀ p : Trial (residual h L) numberNodes, ∀ x n, ∃ q ≤ p, q ∈ Trial.has x n :=
  ⟨ccc_proper (round h e).1,(round h e).2.1⟩

open Ordinal
theorem compact_stage (R : Compact.Request) :
    ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧ ∃ K : Game.Cuts a b c,
    Proper (Compact.Condition R K) ∧
    (∀ x, ∀ p : Compact.Condition R K, ∃ q ≤ p, x ∈ (Shard.extract q).F q.top) ∧
    Monotone (Shard.extract (R := R) (K := K)) := by
  obtain ⟨a,b,c,m,h,l,k⟩ := cuts
  exact ⟨a,b,c,m,h,l,k,Compact.Frame.proper R k,Shard.hit,Shard.mono⟩

end
end Neutral.Jobs
